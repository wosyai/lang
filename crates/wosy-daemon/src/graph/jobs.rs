use super::{key, load, read_root, Error, GraphRead, GraphStore, Node, NodeId, SnapshotId, NODE};
use serde::{Deserialize, Serialize};
use surrealkv::{Durability, LSMIterator, Mode};
use std::collections::BTreeSet;

pub(super) const JOB: u8 = 7;
const READY: u8 = 10;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct JobId([u8; 32]);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum JobPhase {
    Prepare,
    Build,
    Check,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum JobPriority {
    Speculative,
    Requested,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct JobRequest {
    pub phase: JobPhase,
    /// Version of the exact producer, including rules/schema and target-dependent inputs.
    pub producer: [u8; 32],
    /// Ordered identities of all typed prerequisite nodes. Whole snapshot IDs
    /// are not part of the job identity; unchanged inputs are shareable.
    pub inputs: Vec<NodeId>,
}

impl JobRequest {
    pub fn id(&self) -> Result<JobId, Error> {
        let mut hash = blake3::Hasher::new_derive_key("Wosy daemon graph job v1");
        hash.update(&serde_json::to_vec(self)?);
        Ok(JobId(*hash.finalize().as_bytes()))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct JobClaim {
    pub worker_event: [u8; 32],
    pub expires_unix_millis: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum JobStatus {
    Queued,
    Running(JobClaim),
    Complete(NodeId),
    Cancelled,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub(super) struct Job {
    pub(super) request: JobRequest,
    // Different snapshots may retain the same query. A single vanished
    // snapshot must not cancel work still useful to another retained root.
    pub(super) consumers: Vec<SnapshotId>,
    pub(super) priority: JobPriority,
    pub(super) status: JobStatus,
}

fn job_key(id: JobId) -> Vec<u8> {
    let mut key = vec![JOB];
    key.extend_from_slice(&id.0);
    key
}

pub(super) fn priority_key(priority: JobPriority, job: JobId) -> Vec<u8> {
    let order = match priority { JobPriority::Requested => 0, JobPriority::Speculative => 1 };
    let mut key = vec![READY, order];
    key.extend_from_slice(&job.0);
    key
}

fn write_job(
    tx: &mut surrealkv::Transaction,
    address: Vec<u8>,
    id: JobId,
    previous: Option<JobPriority>,
    job: &Job,
) -> Result<(), Error> {
    if let Some(old) = previous {
        if job.status != JobStatus::Queued || old != job.priority {
            tx.delete(priority_key(old, id))?;
        }
    }
    if job.status == JobStatus::Queued {
        tx.set(priority_key(job.priority, id), Vec::new())?;
    }
    tx.set(address, serde_json::to_vec(job)?)?;
    Ok(())
}

fn retryable(err: &surrealkv::Error) -> bool {
    matches!(err, surrealkv::Error::TransactionWriteConflict | surrealkv::Error::TransactionRetry)
}

impl GraphRead<'_> {
    /// A persisted job result is reachable through this capability only if
    /// this exact snapshot retained demand for the corresponding query.
    pub(crate) fn completed_job_result(&self, id: JobId) -> Result<Option<(JobRequest, Node)>, Error> {
        let Some(bytes) = self.tx.get(job_key(id))? else { return Ok(None); };
        let job: Job = serde_json::from_slice(&bytes)?;
        if job.request.id()? != id { return Err(Error::Invalid("stored job identity mismatch")); }
        if !job.consumers.contains(&SnapshotId(self.root)) { return Ok(None); }
        match job.status {
            JobStatus::Complete(result) => Ok(Some((job.request, load(&self.tx, result)?))),
            _ => Ok(None),
        }
    }
}

impl GraphStore {
    /// Server-side entry: authorized scopes bind consumers before this call.
    pub async fn enqueue(
        &self, snapshot: SnapshotId, request: JobRequest, priority: JobPriority,
    ) -> Result<JobId, Error> {
        let _publication = self.publication.read().await;
        let id = request.id()?;
        let address = job_key(id);
        loop {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            if read_root(&tx, snapshot)?.is_none() { return Err(Error::Missing(snapshot.0)); }
            for &node in &request.inputs {
                if tx.get_for_update(key(NODE, node))?.is_none() { return Err(Error::Missing(node)); }
            }
            let mut job: Job = match tx.get_for_update(&address)? {
                Some(job) => serde_json::from_slice(&job)?,
                None => Job { request: request.clone(), consumers: Vec::new(), priority, status: JobStatus::Queued },
            };
            if job.request != request { return Err(Error::Invalid("job identity collision")); }
            let previous = (job.status == JobStatus::Queued).then_some(job.priority);
            if !job.consumers.contains(&snapshot) { job.consumers.push(snapshot); }
            job.priority = job.priority.max(priority);
            if job.status == JobStatus::Cancelled { job.status = JobStatus::Queued; }
            write_job(&mut tx, address.clone(), id, previous, &job)?;
            match tx.commit().await {
                Ok(()) => return Ok(id),
                Err(err) if retryable(&err) => continue,
                Err(err) => return Err(err.into()),
            }
        }
    }

    /// One bounded scheduler batch, ordered by requested before speculative.
    /// Admission capacity limits this batch, not derivation or proof scope.
    pub fn ready_jobs(&self, available_slots: usize) -> Result<Vec<JobId>, Error> {
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        let mut iter = tx.range(vec![READY], vec![READY + 1])?;
        let mut jobs = Vec::new();
        iter.seek_first()?;
        while iter.valid() && jobs.len() < available_slots {
            let key = iter.key().user_key();
            let id = JobId(key.get(2..).and_then(|value| value.try_into().ok())
                .ok_or(Error::Invalid("invalid ready job entry"))?);
            jobs.push(id);
            iter.next()?;
        }
        Ok(jobs)
    }

    pub fn job_status(&self, id: JobId) -> Result<Option<JobStatus>, Error> {
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        tx.get(job_key(id))?.map(|bytes| serde_json::from_slice::<Job>(&bytes).map(|row| row.status))
            .transpose().map_err(Error::from)
    }

    pub async fn claim_job(&self, id: JobId, claim: JobClaim, now_unix_millis: u64) -> Result<bool, Error> {
        if claim.expires_unix_millis <= now_unix_millis {
            return Err(Error::Invalid("job lease already expired"));
        }
        self.change_job(id, |job, _| {
            if !job.consumers.is_empty() && (job.status == JobStatus::Queued
                || matches!(job.status, JobStatus::Running(old) if old.expires_unix_millis <= now_unix_millis))
            {
                job.status = JobStatus::Running(claim);
                Ok(true)
            } else { Ok(false) }
        }).await
    }

    /// A completed job must name an existing graph node and the current
    /// attempt. A late worker cannot replace another attempt's answer.
    pub async fn finish_job(
        &self, id: JobId, claim: JobClaim, result: NodeId, now_unix_millis: u64,
    ) -> Result<bool, Error> {
        self.change_job(id, |job, tx| {
            if job.status != JobStatus::Running(claim) || claim.expires_unix_millis <= now_unix_millis {
                return Ok(false);
            }
            if tx.get_for_update(key(NODE, result))?.is_none() { return Err(Error::Missing(result)); }
            job.status = JobStatus::Complete(result);
            Ok(true)
        }).await
    }

    pub async fn release_job_consumer(&self, id: JobId, snapshot: SnapshotId) -> Result<bool, Error> {
        self.change_job(id, |job, _| {
            let old = job.consumers.len();
            job.consumers.retain(|consumer| *consumer != snapshot);
            if old == job.consumers.len() { return Ok(false); }
            if job.consumers.is_empty() && !matches!(job.status, JobStatus::Complete(_)) {
                job.status = JobStatus::Cancelled;
            }
            Ok(true)
        }).await
    }

    /// Host startup reconciles attempts from the old process against current
    /// retention. Old worker-event leases never authorize finishing in a new
    /// process, even when their original wall-clock expiry was in the future.
    pub async fn recover_jobs(
        &self, retained_roots: &BTreeSet<SnapshotId>,
    ) -> Result<usize, Error> {
        let mut changed = 0;
        let end = vec![JOB + 1];
        let mut cursor = vec![JOB];
        while cursor < end {
            let ids = {
                let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
                let mut iter = tx.range(cursor, end.clone())?;
                let mut ids = Vec::new();
                iter.seek_first()?;
                while iter.valid() && ids.len() < 256 {
                    let key = iter.key().user_key();
                    ids.push(JobId(key.get(1..).and_then(|value| value.try_into().ok())
                        .ok_or(Error::Invalid("invalid recovered job key"))?));
                    iter.next()?;
                }
                ids
            };
            let Some(&last) = ids.last() else { break; };
            cursor = super::prefix_end(&job_key(last));
            for id in ids {
                if self.change_job(id, |job, tx| {
                    let old = job.consumers.clone();
                    let old_status = job.status;
                    let mut consumers = Vec::new();
                    for &root in &job.consumers {
                        if retained_roots.contains(&root) && read_root(tx, root)?.is_some() {
                            consumers.push(root);
                        }
                    }
                    job.consumers = consumers;
                    job.status = match job.status {
                        JobStatus::Complete(result) if tx.get(key(NODE, result))?.is_some() =>
                            JobStatus::Complete(result),
                        _ if job.consumers.is_empty() => JobStatus::Cancelled,
                        _ => JobStatus::Queued,
                    };
                    Ok(old_status != job.status || old != job.consumers)
                }).await? { changed += 1; }
            }
        }
        Ok(changed)
    }

    async fn change_job(
        &self, id: JobId, change: impl Fn(&mut Job, &mut surrealkv::Transaction) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        let _publication = self.publication.read().await;
        let address = job_key(id);
        loop {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            let Some(bytes) = tx.get_for_update(&address)? else { return Ok(false); };
            let mut job: Job = serde_json::from_slice(&bytes)?;
            if job.request.id()? != id { return Err(Error::Invalid("job index mismatch")); }
            let previous = (job.status == JobStatus::Queued).then_some(job.priority);
            if !change(&mut job, &mut tx)? { return Ok(false); }
            write_job(&mut tx, address.clone(), id, previous, &job)?;
            match tx.commit().await {
                Ok(()) => return Ok(true),
                Err(err) if retryable(&err) => continue,
                Err(err) => return Err(err.into()),
            }
        }
    }
}
