//! Persistent admission ledger for the existing leased Build diagnostic
//! operation. Jobs are not Build results, execution authority, or a queue.
use super::{
    check_source_marker, key, retention_plan::{SourceLease, SourceRead},
    source_reconciliation::checked_published_source_header, storage_worker::QueryWorker,
    Result, SourceStore, SNAPSHOT_ROOTS,
};
use serde::{Deserialize, Serialize};
use std::{future::{poll_fn, Future}, sync::{Arc, Weak}, task::Poll};
use surrealkv::{Durability, LSMIterator, Mode, Transaction};
use wosy_protocol::NodeId;

const DIAGNOSTIC_JOBS: u8 = 22;
const DIAGNOSTIC_JOB_EPOCH: u8 = 23;
const EPOCH: [u8; 33] = [DIAGNOSTIC_JOB_EPOCH; 33];

#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Job {
    root: NodeId,
    profile: String,
    compiler: NodeId,
    epoch: u64,
    lease: u64,
    priority: Priority,
    status: Status,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Deserialize, Serialize)]
enum Priority { Requested }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Deserialize, Serialize)]
enum Status { Running }

impl Job {
    fn key(&self) -> Result<[u8; 65]> {
        // Operational flight identity. Canonical diagnostic evidence remains
        // in the existing compiler receipt graph, not in the job row.
        let mut hash = blake3::Hasher::new_derive_key("Wosy leased Build diagnostic job v1");
        serde_json::to_writer(&mut hash, &(&self.profile, self.compiler, self.epoch, self.lease))?;
        let mut index = [0; 65];
        index[..33].copy_from_slice(&key(DIAGNOSTIC_JOBS, self.root));
        index[33..].copy_from_slice(hash.finalize().as_bytes());
        Ok(index)
    }
}

pub struct LeasedDiagnosticJob {
    job: Job,
    // Keep only a borrow-like owner in Rust. Recording the job row does
    // not create a second daemon lease or issue another capability.
    lease: Weak<SourceLease>,
}

impl LeasedDiagnosticJob {
    pub fn source_root(&self) -> NodeId { self.job.root }
    pub fn profile(&self) -> &str { &self.job.profile }
    pub fn owner_epoch(&self) -> u64 { self.job.epoch }
    pub(super) fn belongs_to(&self, lease: &Arc<SourceLease>) -> bool {
        Weak::ptr_eq(&self.lease, &Arc::downgrade(lease))
    }

    pub(super) async fn release(self, worker: &QueryWorker) -> Result<bool> {
        if worker.store.diagnostic_job_epoch.get() != Some(&self.job.epoch) { return Ok(false); }
        loop {
            let job = self.job.clone();
            let plan = worker.diagnostic_job_cleanup(move |store| {
                let mut tx = store.tree.begin()?;
                let index = job.key()?;
                let Some(record) = tx.get_for_update(&index)? else { return Ok(None); };
                let observed: Job = serde_json::from_slice(&record)?;
                if observed != job { return Err("diagnostic job record changed".into()); }
                tx.delete(&index)?;
                Ok(Some(tx))
            }).await?;
            let Some(mut tx) = plan else { return Ok(false); };
            match tx.commit().await {
                Ok(()) => return Ok(true),
                Err(surrealkv::Error::TransactionWriteConflict) => continue,
                Err(error) => return Err(error.into()),
            }
        }
    }
}

fn remove_diagnostic_jobs_if(
    tx: &mut Transaction, root: NodeId, mut remove: impl FnMut(&Job) -> bool,
) -> Result<()> {
    let prefix = key(DIAGNOSTIC_JOBS, root);
    let mut retired = Vec::new();
    {
        let mut scan = tx.range(prefix.as_slice(), [DIAGNOSTIC_JOBS + 1].as_slice())?;
        scan.seek_first()?;
        while scan.valid() {
            let row = scan.key();
            let index = row.user_key();
            if !index.starts_with(&prefix) { break; }
            let value = scan.value_ref()?;
            let job: Job = serde_json::from_slice(value.as_ref())?;
            if job.root != root || job.key()?.as_slice() != index {
                return Err("invalid diagnostic job retirement index".into());
            }
            if remove(&job) { retired.push((index.to_vec(), value.as_ref().to_vec())); }
            scan.next()?;
        }
    }
    for (index, previous) in retired {
        if tx.get_for_update(&index)?.as_deref() == Some(previous.as_slice()) {
            tx.delete(&index)?;
        }
    }
    Ok(())
}

pub(super) fn retire_diagnostic_jobs(tx: &mut Transaction, root: NodeId) -> Result<()> {
    remove_diagnostic_jobs_if(tx, root, |_| true)
}

impl SourceStore {
    #[cfg(test)]
    pub(super) fn diagnostic_job_rows(&self, root: NodeId) -> Result<usize> {
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        let prefix = key(DIAGNOSTIC_JOBS, root);
        let mut scan = tx.range(prefix.as_slice(), [DIAGNOSTIC_JOBS + 1].as_slice())?;
        scan.seek_first()?;
        let mut count = 0;
        while scan.valid() && scan.key().user_key().starts_with(&prefix) {
            let job: Job = serde_json::from_slice(scan.value_ref()?.as_ref())?;
            if job.root != root { return Err("diagnostic job belongs to another root".into()); }
            count += 1;
            scan.next()?;
        }
        Ok(count)
    }

    async fn diagnostic_job_epoch(&self, worker: &QueryWorker) -> Result<u64> {
        let epoch = self.diagnostic_job_epoch.get_or_try_init(|| async {
            loop {
                let (mut tx, revision) = worker.diagnostic_job_phase(|store| store.stage_diagnostic_epoch()).await?;
                match tx.commit().await {
                    Ok(()) => return Ok::<u64, super::Error>(revision),
                    Err(surrealkv::Error::TransactionWriteConflict) => continue,
                    Err(error) => return Err(error.into()),
                }
            }
        }).await?;
        Ok(*epoch)
    }

    fn stage_diagnostic_epoch(&self) -> Result<(Transaction, u64)> {
        let mut tx = self.tree.begin()?;
        tx.set_durability(Durability::Immediate);
        let previous = tx.get_for_update(&EPOCH)?.map(|bytes| {
            bytes.as_slice().try_into().map(u64::from_be_bytes).map_err(|_| "malformed diagnostic job epoch")
        }).transpose()?.unwrap_or(0);
        let current = previous.checked_add(1).ok_or("diagnostic job epochs exhausted")?;
        // Connections and their lease ordinals are process-local. Nothing
        // from an earlier owner has a newly authenticated client lease,
        // so none may be scheduled. Keep the actual result graph intact.
        let mut abandoned = Vec::new();
        {
            let mut scan = tx.range([DIAGNOSTIC_JOBS].as_slice(), [DIAGNOSTIC_JOBS + 1].as_slice())?;
            scan.seek_first()?;
            while scan.valid() {
                let key = scan.key();
                let index = key.user_key();
                if !index.starts_with(&[DIAGNOSTIC_JOBS]) { break; }
                let pending: Job = serde_json::from_slice(scan.value_ref()?.as_ref())?;
                if pending.epoch > previous || pending.key()?.as_slice() != index {
                    return Err("malformed recovered diagnostic job".into());
                }
                abandoned.push(index.to_vec());
                scan.next()?;
            }
        }
        for index in abandoned { tx.delete(&index)?; }
        tx.set(&EPOCH, &current.to_be_bytes())?;
        Ok((tx, current))
    }
}

pub(super) enum DiagnosticJobAdmission {
    Started(LeasedDiagnosticJob),
    Duplicate,
    Expired,
    /// Existing analysis on a platform without a trusted compiler image, or
    /// with an unconfigured profile, keeps its original error/behavior.
    NotRecordable,
}

enum JobPlan {
    Start(Transaction, Job, SourceRead),
    Duplicate,
    Expired,
    NotRecordable,
}

impl QueryWorker {
    pub(super) async fn admit_diagnostic_job(&self, lease: Arc<SourceLease>, profile: String)
        -> Result<DiagnosticJobAdmission> {
        if lease.finish_current(|| ()).is_none() { return Ok(DiagnosticJobAdmission::Expired); }
        let Some(compiler) = self.store.derivation_image() else { return Ok(DiagnosticJobAdmission::NotRecordable); };
        let epoch = self.store.diagnostic_job_epoch(self).await?;
        let grant = lease.grant();
        let ordinal = lease.ordinal();
        loop {
            let profile = profile.clone();
            let plan = self.diagnostic_job_phase(move |store| {
                let Some((source_tx, source)) = store.begin_leased_source(grant, Mode::ReadOnly)?
                    else { return Ok(JobPlan::Expired); };
                let config = checked_published_source_header(&source_tx, grant.root)?;
                if !config.profiles.contains_key(&profile) { return Ok(JobPlan::NotRecordable); }
                drop(source_tx);
                let job = Job { root: grant.root, profile, compiler, epoch, lease: ordinal,
                    priority: Priority::Requested, status: Status::Running };
                let mut tx = store.tree.begin()?;
                let Some(marker) = tx.get_for_update(&key(SNAPSHOT_ROOTS, grant.root))?
                    else { return Ok(JobPlan::Expired); };
                check_source_marker(grant.root, &marker)?;
                if tx.get_for_update(&EPOCH)?.as_deref() != Some(epoch.to_be_bytes().as_slice()) {
                    return Err("diagnostic job belongs to a different store epoch".into());
                }
                remove_diagnostic_jobs_if(&mut tx, grant.root, |old| old.epoch != epoch
                    || !store.diagnostic_job_lease_live(old.root, old.lease))?;
                let index = job.key()?;
                if tx.get_for_update(&index)?.is_some() { return Ok(JobPlan::Duplicate); }
                tx.set(&index, &serde_json::to_vec(&job)?)?;
                Ok(JobPlan::Start(tx, job, source))
            }).await?;
            let (mut tx, job, _source) = match plan {
                JobPlan::Start(tx, job, source) => (tx, job, source),
                JobPlan::Duplicate => return Ok(DiagnosticJobAdmission::Duplicate),
                JobPlan::Expired => return Ok(DiagnosticJobAdmission::Expired),
                JobPlan::NotRecordable => return Ok(DiagnosticJobAdmission::NotRecordable),
            };
            let mut commit = std::pin::pin!(tx.commit());
            let mut started = false;
            let confirmed = poll_fn(|cx| {
                if started { return commit.as_mut().poll(cx).map(Some); }
                if self.check_active().is_err() { return Poll::Ready(None); }
                lease.finish_current(|| {
                    started = true;
                    commit.as_mut().poll(cx).map(Some)
                }).unwrap_or(Poll::Ready(None))
            }).await;
            match confirmed {
                Some(Ok(())) => {
                    let handle = LeasedDiagnosticJob { job, lease: Arc::downgrade(&lease) };
                    if lease.finish_current(|| ()).is_none() || self.check_active().is_err() {
                        handle.release(self).await?;
                        return Ok(DiagnosticJobAdmission::Expired);
                    }
                    return Ok(DiagnosticJobAdmission::Started(handle));
                }
                Some(Err(surrealkv::Error::TransactionWriteConflict)) => continue,
                None => return Ok(DiagnosticJobAdmission::Expired),
                Some(Err(error)) => return Err(error.into()),
            }
        }
    }
}
