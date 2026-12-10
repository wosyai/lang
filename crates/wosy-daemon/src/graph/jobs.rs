use super::{key, load, read_root, Error, GraphRead, GraphStore, Node, NodeId, SnapshotId, NODE};
use serde::{Deserialize, Serialize};
use surrealkv::{Durability, LSMIterator, Mode};


pub(super) const JOB: u8 = 7;
const READY: u8 = 10;
pub(super) const JOB_CONSUMER: u8 = 16;
const CONSUMER_JOB: u8 = 19;
const NODE_JOB: u8 = 20;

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
    /// Retained projection answers must not migrate to a different
    /// occurrence history just because their executable inputs are equal.
    pub occurrence_context: Option<super::RevisionEvent>,
    pub check_options: Option<wosy_protocol::CheckOptions>,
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
    consumers: u64,
    pub(super) priority: JobPriority,
    pub(super) status: JobStatus,
}

fn job_key(id: JobId) -> Vec<u8> {
    let mut key = vec![JOB];
    key.extend_from_slice(&id.0);
    key
}

fn consumer_prefix(id: JobId) -> Vec<u8> {
    let mut index = vec![JOB_CONSUMER];
    index.extend_from_slice(&id.0);
    index
}
fn consumer_key(id: JobId, root: SnapshotId) -> Vec<u8> {
    let mut index = consumer_prefix(id);
    index.extend_from_slice(&(root.0).0);
    index
}

fn reverse_job_key(tag: u8, resource: NodeId, id: JobId) -> Vec<u8> {
    let mut index = key(tag, resource);
    index.extend_from_slice(&id.0);
    index
}
fn node_ref(tx: &mut surrealkv::Transaction, id: JobId, node: NodeId) -> Result<(), Error> {
    tx.set(reverse_job_key(NODE_JOB, node, id), Vec::new())?;
    Ok(())
}
pub(super) fn remove_node_ref(tx: &mut surrealkv::Transaction, id: JobId, node: NodeId) -> Result<(), Error> {
    tx.delete(reverse_job_key(NODE_JOB, node, id))?;
    Ok(())
}
fn remove_consumer(
    tx: &mut surrealkv::Transaction, id: JobId, root: SnapshotId,
) -> Result<(), Error> {
    tx.delete(consumer_key(id, root))?;
    tx.delete(reverse_job_key(CONSUMER_JOB, root.0, id))?;
    Ok(())
}
pub(super) fn node_needed(tx: &surrealkv::Transaction, node: NodeId) -> Result<bool, Error> {
    let begin = key(NODE_JOB, node);
    let end = super::prefix_end(&begin);
    let mut scan = tx.range(begin, end)?;
    scan.seek_first()?;
    Ok(scan.valid())
}
pub(super) fn root_in_use(
    tx: &surrealkv::Transaction, root: SnapshotId, now: u64,
) -> Result<bool, Error> {
    let begin = key(CONSUMER_JOB, root.0);
    let end = super::prefix_end(&begin);
    let mut scan = tx.range(begin, end)?;
    scan.seek_first()?;
    while scan.valid() {
        let id = JobId(scan.key().user_key().get(33..).and_then(|bytes| bytes.try_into().ok())
            .ok_or(Error::Invalid("invalid reverse consumer index"))?);
        let bytes = tx.get(job_key(id))?.ok_or(Error::Invalid("retained root cites missing job"))?;
        let job: Job = serde_json::from_slice(&bytes)?;
        if matches!(job.status, JobStatus::Running(claim) if claim.expires_unix_millis > now) {
            return Ok(true);
        }
        scan.next()?;
    }
    Ok(false)
}

fn consumer_batch(
    tx: &surrealkv::Transaction, id: JobId, after: Option<SnapshotId>, maximum: usize,
) -> Result<Vec<SnapshotId>, Error> {
    let prefix = consumer_prefix(id);
    let end = super::prefix_end(&prefix);
    let begin = after.map_or(prefix, |root| super::prefix_end(&consumer_key(id, root)));
    if begin >= end { return Ok(Vec::new()); }
    let mut iter = tx.range(begin, end)?;
    let mut roots = Vec::new();
    iter.seek_first()?;
    while iter.valid() && roots.len() < maximum {
        let root = iter.key().user_key().get(33..).and_then(|tail| tail.try_into().ok())
            .ok_or(Error::Invalid("invalid job consumer association"))?;
        roots.push(SnapshotId(NodeId(root)));
        iter.next()?;
    }
    Ok(roots)
}

/// Called by bounded collection batches under the exclusive publication
/// barrier. A dead root is never recreated from its consumer descriptor.
pub(super) fn sweep_consumer(
    tx: &mut surrealkv::Transaction, address: &[u8],
) -> Result<(), Error> {
    let id = JobId(address.get(1..33).and_then(|part| part.try_into().ok())
        .ok_or(Error::Invalid("invalid job consumer key"))?);
    let root = SnapshotId(NodeId(address.get(33..).and_then(|part| part.try_into().ok())
        .ok_or(Error::Invalid("invalid consumer snapshot key"))?));
    if read_root(tx, root)?.is_some() { return Ok(()); }
    let job_address = job_key(id);
    let value = tx.get(&job_address)?.ok_or(Error::Invalid("consumer cites missing job"))?;
    let mut job: Job = serde_json::from_slice(&value)?;
    if job.request.id()? != id { return Err(Error::Invalid("consumer job identity mismatch")); }
    remove_consumer(tx, id, root)?;
    let previous = (job.status == JobStatus::Queued).then_some(job.priority);
    job.consumers = job.consumers.checked_sub(1).ok_or(Error::Invalid("job consumer count underflow"))?;
    if job.consumers == 0 && !matches!(job.status, JobStatus::Complete(_)) {
        job.status = JobStatus::Cancelled;
    }
    write_job(tx, job_address, id, previous, &job)
}

pub(super) fn retire_unused_job(
    tx: &mut surrealkv::Transaction, address: &[u8], now: u64,
) -> Result<(), Error> {
    let value = tx.get(address)?.ok_or(Error::Invalid("indexed job is missing"))?;
    let job: Job = serde_json::from_slice(&value)?;
    let id = job.request.id()?;
    if job_key(id) != address { return Err(Error::Invalid("retired job identity mismatch")); }
    if job.consumers != 0 || matches!(job.status, JobStatus::Running(claim) if claim.expires_unix_millis > now) {
        return Ok(());
    }
    if job.status == JobStatus::Queued { tx.delete(priority_key(job.priority, id))?; }
    for node in job.request.inputs.into_iter().chain(match job.status {
        JobStatus::Complete(node) => Some(node),
        _ => None,
    }) {
        remove_node_ref(tx, id, node)?;
        super::collect::queue_orphan(tx, node)?;
    }
    tx.delete(address.to_vec())?;
    Ok(())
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

#[derive(Clone, Copy)]
pub(crate) struct Completion {
    pub id: JobId,
    pub claim: JobClaim,
    pub inputs_snapshot: SnapshotId,
    pub occurrence_context: super::RevisionEvent,
    pub now: u64,
}

pub(crate) fn finish_projection(
    tx: &mut surrealkv::Transaction, completion: Completion, snapshot: &super::Snapshot,
) -> Result<(), Error> {
    use super::RootKind;
    let address = job_key(completion.id);
    let bytes = tx.get_for_update(&address)?.ok_or(Error::Invalid("projection job was not retained"))?;
    let mut job: Job = serde_json::from_slice(&bytes)?;
    if job.request.id()? != completion.id || job.status != JobStatus::Running(completion.claim)
        || job.request.occurrence_context != Some(completion.occurrence_context)
        || completion.claim.expires_unix_millis <= completion.now
        || tx.get(consumer_key(completion.id, completion.inputs_snapshot))?.is_none()
    {
        return Err(Error::Invalid("projection job attempt expired or was superseded"));
    }
    let Some(prepared_root) = read_root(tx, completion.inputs_snapshot)? else {
        return Err(Error::Invalid("projection inputs snapshot was retired"));
    };
    let selected: super::Snapshot = serde_json::from_slice(prepared_root.data())?;
    let role = match job.request.phase {
        JobPhase::Build => RootKind::Build,
        JobPhase::Check => RootKind::Check,
        JobPhase::Prepare => return Err(Error::Invalid("Prepare job is not a Build or Check projection")),
    };
    let Some(&result) = snapshot.roots.get(&role) else {
        return Err(Error::Invalid("completed job lacks its result projection"));
    };
    if selected.event != snapshot.event
        || selected.roots.iter().filter(|(input, _)| !matches!(input, RootKind::Build | RootKind::Check))
            .any(|(input, node)| snapshot.roots.get(input) != Some(node))
    {
        return Err(Error::Invalid("completed job snapshot differs from selected derivation inputs"));
    }
    let record = load(tx, result)?;
    let links: Vec<_> = record.edges().iter()
        .filter(|edge| edge.kind == super::EdgeKind::DerivedFrom).map(|edge| edge.to).collect();
    let declared: (crate::projection::Producer, serde_json::Value) = serde_json::from_slice(record.data())?;
    let expected = match job.request.phase {
        JobPhase::Build => crate::projection::Producer::Build { version: job.request.producer },
        JobPhase::Check => crate::projection::Producer::Check { version: job.request.producer },
        JobPhase::Prepare => unreachable!(),
    };
    if links != job.request.inputs || declared.0 != expected {
        return Err(Error::Invalid("completed projection result belongs to different producer or inputs"));
    }
    job.status = JobStatus::Complete(result);
    node_ref(tx, completion.id, result)?;
    write_job(tx, address, completion.id, None, &job)
}

impl GraphRead<'_> {
    /// A persisted job result is reachable through this capability only if
    /// this exact snapshot retained demand for the corresponding query.
    pub(crate) fn completed_job_result(&self, id: JobId) -> Result<Option<(JobRequest, Node)>, Error> {
        let Some(bytes) = self.tx.get(job_key(id))? else { return Ok(None); };
        let job: Job = serde_json::from_slice(&bytes)?;
        if job.request.id()? != id { return Err(Error::Invalid("stored job identity mismatch")); }
        if self.tx.get(consumer_key(id, SnapshotId(self.root)))?.is_none() { return Ok(None); }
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
                None => Job { request: request.clone(), consumers: 0, priority, status: JobStatus::Queued },
            };
            if job.request != request { return Err(Error::Invalid("job identity collision")); }
            let previous = (job.status == JobStatus::Queued).then_some(job.priority);
            for &node in &request.inputs { node_ref(&mut tx, id, node)?; }
            let association = consumer_key(id, snapshot);
            if tx.get_for_update(&association)?.is_none() {
                tx.set(association, Vec::new())?;
                tx.set(reverse_job_key(CONSUMER_JOB, snapshot.0, id), Vec::new())?;
                job.consumers = job.consumers.checked_add(1)
                    .ok_or(Error::Invalid("job consumer count overflow"))?;
            }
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
            if job.consumers != 0 && (job.status == JobStatus::Queued
                || matches!(job.status, JobStatus::Running(old) if old.expires_unix_millis <= now_unix_millis))
            {
                job.status = JobStatus::Running(claim);
                Ok(true)
            } else { Ok(false) }
        }).await
    }

    /// Release only this worker's attempt. An error must not strand an
    /// otherwise useful job until lease timeout or cancel another worker.
    pub(crate) async fn abandon_job(&self, id: JobId, claim: JobClaim) -> Result<bool, Error> {
        self.change_job(id, |job, _| {
            if job.status != JobStatus::Running(claim) { return Ok(false); }
            job.status = if job.consumers == 0 { JobStatus::Cancelled } else { JobStatus::Queued };
            Ok(true)
        }).await
    }

    /// A completed job must name an existing graph node and the current
    /// attempt. A late worker cannot replace another attempt's answer.
    pub async fn finish_job(
        &self, id: JobId, claim: JobClaim, result: NodeId, now_unix_millis: u64,
    ) -> Result<bool, Error> {
        self.change_job(id, |job, tx| {
            if matches!(job.request.phase, JobPhase::Build | JobPhase::Check) {
                return Err(Error::Invalid("complete Build or Check with atomic projection publication"));
            }
            if job.status != JobStatus::Running(claim) || claim.expires_unix_millis <= now_unix_millis {
                return Ok(false);
            }
            if tx.get_for_update(key(NODE, result))?.is_none() { return Err(Error::Missing(result)); }
            job.status = JobStatus::Complete(result);
            node_ref(tx, id, result)?;
            Ok(true)
        }).await
    }

    pub async fn release_job_consumer(&self, id: JobId, snapshot: SnapshotId) -> Result<bool, Error> {
        self.change_job(id, |job, tx| {
            let key = consumer_key(id, snapshot);
            if tx.get_for_update(&key)?.is_none() { return Ok(false); }
            remove_consumer(tx, id, snapshot)?;
            job.consumers = job.consumers.checked_sub(1)
                .ok_or(Error::Invalid("job consumer count underflow"))?;
            if job.consumers == 0 && !matches!(job.status, JobStatus::Complete(_)) {
                job.status = JobStatus::Cancelled;
            }
            Ok(true)
        }).await
    }

    /// Host startup reconciles attempts from the old process against current
    /// retention. Old worker-event leases never authorize finishing in a new
    /// process, even when their original wall-clock expiry was in the future.
    pub async fn recover_jobs(&self, now: u64) -> Result<usize, Error> {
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
                let mut consumer_cursor = None;
                let mut touched = false;
                loop {
                    let batch = {
                        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
                        consumer_batch(&tx, id, consumer_cursor, 256)?
                    };
                    let Some(&last) = batch.last() else { break; };
                    for root in batch {
                        let exists = {
                            let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
                            super::retention::root_retained(&tx, root, now)? && read_root(&tx, root)?.is_some()
                        };
                        if !exists { touched |= self.release_job_consumer(id, root).await?; }
                    }
                    consumer_cursor = Some(last);
                }
                touched |= self.change_job(id, |job, tx| {
                    let old_status = job.status;
                    job.status = match job.status {
                        JobStatus::Complete(result) if tx.get(key(NODE, result))?.is_some() =>
                            JobStatus::Complete(result),
                        _ if job.consumers == 0 => JobStatus::Cancelled,
                        _ => JobStatus::Queued,
                    };
                    if let JobStatus::Complete(node) = old_status {
                        if job.status != old_status && !job.request.inputs.contains(&node) {
                            remove_node_ref(tx, id, node)?;
                        }
                    }
                    Ok(old_status != job.status)
                }).await?;
                if touched { changed += 1; }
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
