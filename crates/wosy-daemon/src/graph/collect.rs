//! Root publication, retention changes and active graph readers are excluded
//! for bounded retirement batches. Orphan work is persisted as root and
//! parent references disappear; the live graph is never buffered or marked.
use super::{
    adjacency, key, load, prefix_end, Error, GraphStore, NodeId, SnapshotId,
    IN, INTERN, NODE, OUT, ROOT,
};
use super::jobs::{priority_key, remove_consumer_batch, remove_node_ref, visit_consumers, Job, JobStatus, JOB};
use super::retention::{remove_lease, CasStore, Lease, LEASE, PIN};
use std::collections::BTreeSet;
use surrealkv::{Durability, LSMIterator, Mode, Transaction};

const ORPHAN: u8 = 14;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Collection {
    /// The maintenance budget was insufficient; graph unchanged.
    Deferred,
    Swept { roots_evicted: usize, nodes_reclaimed: usize },
}

impl GraphStore {
    /// Explicit maintenance work. This only reclaims the graph namespace.
    /// CAS requires an upload-lease-aware sweep and is not removed here.
    pub async fn collect_graph(
        &self, now_unix_millis: u64, max_buffered_records: usize,
    ) -> Result<Collection, Error> {
        let _exclusive = self.publication.write().await;
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        let Some(pins) = namespace(&tx, PIN, max_buffered_records)? else { return Ok(Collection::Deferred); };
        let Some(leases) = namespace(&tx, LEASE, max_buffered_records.saturating_sub(pins.len()))?
            else { return Ok(Collection::Deferred); };
        let Some(jobs) = namespace(&tx, JOB, max_buffered_records.saturating_sub(pins.len() + leases.len()))?
            else { return Ok(Collection::Deferred); };
        let allowance = max_buffered_records.saturating_sub(pins.len() + leases.len() + jobs.len());
        let mut roots = BTreeSet::new();
        let mut expired = Vec::new();
        for (_, bytes) in pins { roots.insert(serde_json::from_slice::<SnapshotId>(&bytes)?.0); }
        for (key, bytes) in leases {
            let lease: Lease = serde_json::from_slice(&bytes)?;
            if lease.expires_unix_millis > now_unix_millis { roots.insert(lease.root.0); }
            else { expired.push((key, lease)); }
        }
        let jobs = jobs.into_iter().map(|(key, bytes)| {
            Ok((key, serde_json::from_slice::<Job>(&bytes)?))
        }).collect::<Result<Vec<_>, Error>>()?;
        let live = |job: &Job| matches!(job.status,
            JobStatus::Running(claim) if claim.expires_unix_millis > now_unix_millis);
        for (_, job) in &jobs {
            if live(job) {
                visit_consumers(&tx, job.request.id()?, |root| { roots.insert(root.0); false })?;
            }
        }
        let mut protected_jobs = BTreeSet::new();
        let mut retired_jobs = Vec::new();
        for (key, job) in jobs {
            if live(&job) || visit_consumers(&tx, job.request.id()?, |root| roots.contains(&root.0))? {
                protected_jobs.extend(job.request.inputs);
                if let JobStatus::Complete(node) = job.status { protected_jobs.insert(node); }
            } else {
                retired_jobs.push((key, job));
            }
        }
        let unretained = evictable_roots(&tx, &roots, allowance)?;
        drop(tx);

        for batch in expired.chunks(256) {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            for (index, lease) in batch { remove_lease(&mut tx, index, lease)?; }
            tx.commit().await?;
        }
        for (index, mut job) in retired_jobs {
            let id = job.request.id()?;
            loop {
                let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
                let removed = remove_consumer_batch(&mut tx, id, 256)?;
                if removed == 0 { break; }
                job.remove_consumers(removed)?;
                tx.set(index.clone(), serde_json::to_vec(&job)?)?;
                tx.commit().await?;
            }
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            if job.status == JobStatus::Queued {
                tx.delete(priority_key(job.priority, job.request.id()?))?;
            }
            for node in job.request.inputs {
                remove_node_ref(&mut tx, id, node)?;
                tx.set(key(ORPHAN, node), Vec::new())?;
            }
            if let JobStatus::Complete(node) = job.status {
                remove_node_ref(&mut tx, id, node)?;
                tx.set(key(ORPHAN, node), Vec::new())?;
            }
            tx.delete(index)?;
            tx.commit().await?;
        }
        for batch in unretained.chunks(256) {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            for &root in batch {
                tx.delete(key(ROOT, root))?;
                tx.set(key(ORPHAN, root), Vec::new())?;
            }
            tx.commit().await?;
        }

        let mut remaining = allowance;
        let mut reclaimed = 0;
        while remaining > 0 {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            let candidates = candidate_ids(&tx, remaining.min(256))?;
            if candidates.is_empty() { break; }
            remaining -= candidates.len();
            let mut removable = Vec::new();
            for &id in &candidates {
                if protected_jobs.contains(&id) || tx.get(key(ROOT, id))?.is_some() || has_parent(&tx, id)? {
                    continue;
                }
                if tx.get_for_update(key(NODE, id))?.is_some() {
                    removable.push((id, load(&tx, id)?));
                }
            }
            // Release examined queue entries before enqueuing children of
            // removed nodes. A child appearing in this same batch cannot lose
            // the last-parent notification during the transaction.
            for id in candidates { tx.delete(key(ORPHAN, id))?; }
            reclaimed += removable.len();
            for (id, node) in removable {
                tx.delete(key(NODE, id))?;
                tx.delete(key(INTERN, id))?;
                super::packages::remove(&mut tx, id, &node)?;
                super::artifacts::remove(&mut tx, id, &node)?;
                super::asts::remove(&mut tx, id, &node)?;
                for &blob in &node.blobs { tx.delete(super::blob_reference(blob, id))?; }
                for &edge in node.edges() {
                    tx.delete(adjacency(OUT, id, edge, edge.to))?;
                    tx.delete(adjacency(IN, edge.to, edge, id))?;
                    tx.set(key(ORPHAN, edge.to), Vec::new())?;
                }
            }
            tx.commit().await?;
        }
        Ok(Collection::Swept { roots_evicted: unretained.len(), nodes_reclaimed: reclaimed })
    }
    /// Explicit low-priority maintenance for logical deletions. The LSM
    /// engine controls versions still visible to live snapshot readers.
    pub(crate) fn compact_retired_records(&self) -> Result<(), Error> {
        self.tree.compact_range(None, None, &surrealkv::CompactRangeOptions::default())?;
        Ok(())
    }

    /// A candidate is selected only from its exact canonical CAS filename,
    /// outside any upload lease. Its reverse index is maintained atomically
    /// with graph retention, so this does not scan or load compiler nodes.
    pub async fn collect_cas(&self, cas: &CasStore, max_deletions: usize) -> Result<Option<usize>, Error> {
        cas.check_owner(self)?;
        let _exclusive = self.publication.write().await;
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        let removed = cas.sweep(max_deletions, |id| {
            let begin = super::blob_prefix(id);
            let end = prefix_end(&begin);
            let mut iter = tx.range(begin, end)?;
            iter.seek_first()?;
            Ok(iter.valid())
        })?;
        Ok(Some(removed))
    }

}

fn queue_id(bytes: &[u8]) -> Result<NodeId, Error> {
    Ok(NodeId(bytes.get(1..).and_then(|tail| tail.try_into().ok())
        .ok_or(Error::Invalid("maintenance index is not a graph identity"))?))
}

fn candidate_ids(tx: &Transaction, maximum: usize) -> Result<Vec<NodeId>, Error> {
    let mut iter = tx.range(vec![ORPHAN], vec![ORPHAN + 1])?;
    iter.seek_first()?;
    let mut ids = Vec::new();
    while iter.valid() && ids.len() < maximum {
        ids.push(queue_id(iter.key().user_key())?);
        iter.next()?;
    }
    Ok(ids)
}

fn evictable_roots(tx: &Transaction, retained: &BTreeSet<NodeId>, maximum: usize) -> Result<Vec<NodeId>, Error> {
    let mut iter = tx.range(vec![ROOT], vec![ROOT + 1])?;
    iter.seek_first()?;
    let mut ids = Vec::new();
    while iter.valid() && ids.len() < maximum {
        let id = queue_id(iter.key().user_key())?;
        if !retained.contains(&id) { ids.push(id); }
        iter.next()?;
    }
    Ok(ids)
}

fn has_parent(tx: &Transaction, target: NodeId) -> Result<bool, Error> {
    let start = key(IN, target);
    let end = prefix_end(&start);
    let mut iter = tx.range(start, end)?;
    iter.seek_first()?;
    Ok(iter.valid())
}

fn namespace(tx: &Transaction, tag: u8, capacity: usize) -> Result<Option<Vec<(Vec<u8>, Vec<u8>)>>, Error> {
    let mut iter = tx.range(vec![tag], vec![tag + 1])?;
    let mut rows = Vec::new();
    iter.seek_first()?;
    while iter.valid() {
        if rows.len() == capacity { return Ok(None); }
        rows.push((iter.key().user_key().to_vec(), iter.value()?));
        iter.next()?;
    }
    Ok(Some(rows))
}
