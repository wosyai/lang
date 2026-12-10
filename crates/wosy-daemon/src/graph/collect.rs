//! Root publication, retention changes and active graph readers are excluded
//! for the sweep. Evict root entries before reclaiming dependencies, and
//! reclaim parents before children so a crash cannot leave dangling nodes.
use super::{
    adjacency, key, load, reverse, Error, GraphStore, NodeId, SnapshotId,
    IN, INTERN, NODE, OUT, ROOT,
};
use super::jobs::{priority_key, Job, JobStatus, JOB};
use super::retention::{recorded_authority, CasStore, Lease, LEASE, PIN};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use surrealkv::{Durability, LSMIterator, Mode, Transaction};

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
        let mut budget = max_buffered_records.saturating_sub(pins.len() + leases.len() + jobs.len());
        let mut roots = BTreeSet::new();
        let mut metadata = Vec::new();
        for (_, bytes) in pins { roots.insert(serde_json::from_slice::<SnapshotId>(&bytes)?.0); }
        for (key, bytes) in leases {
            let lease: Lease = serde_json::from_slice(&bytes)?;
            if lease.expires_unix_millis > now_unix_millis { roots.insert(lease.root.0); }
            else {
                metadata.push(recorded_authority(lease.root, &key)?);
                metadata.push(key);
            }
        }
        let mut retained_jobs = Vec::new();
        let jobs = jobs.into_iter().map(|(key, bytes)| {
            Ok((key, serde_json::from_slice::<Job>(&bytes)?))
        }).collect::<Result<Vec<_>, Error>>()?;
        let live = |job: &Job| matches!(job.status,
            JobStatus::Running(claim) if claim.expires_unix_millis > now_unix_millis);
        for (_, job) in &jobs {
            if live(job) { roots.extend(job.consumers.iter().map(|root| root.0)); }
        }
        for (key, job) in jobs {
            if live(&job) || job.consumers.iter().any(|root| roots.contains(&root.0)) {
                retained_jobs.extend(job.request.inputs);
                if let JobStatus::Complete(node) = job.status { retained_jobs.push(node); }
            } else {
                if job.status == JobStatus::Queued {
                    metadata.push(priority_key(job.priority, job.request.id()?));
                }
                metadata.push(key);
            }
        }
        let mut marked = BTreeSet::new();
        let mut pending: Vec<_> = roots.iter().copied().chain(retained_jobs).collect();
        while let Some(id) = pending.pop() {
            if marked.insert(id) {
                if budget == 0 { return Ok(Collection::Deferred); }
                budget -= 1;
                pending.extend(load(&tx, id)?.edges().iter().map(|edge| edge.to));
            }
        }
        let Some(all_roots) = namespace(&tx, ROOT, budget)? else { return Ok(Collection::Deferred); };
        let root_keys = all_roots.into_iter().filter_map(|(key, id)| {
            let id: [u8; 32] = match id.try_into() { Ok(id) => id, Err(_) => return Some(Err(Error::Invalid("bad root index"))) };
            (!roots.contains(&NodeId(id))).then_some(Ok(key))
        }).collect::<Result<Vec<_>, Error>>()?;
        budget = budget.saturating_sub(root_keys.len());
        let mut unreachable = BTreeMap::new();
        let mut iter = tx.range(vec![NODE], vec![NODE + 1])?;
        iter.seek_first()?;
        while iter.valid() {
            let key = iter.key().user_key();
            let id = NodeId(key.get(1..).and_then(|bytes| bytes.try_into().ok())
                .ok_or(Error::Invalid("bad node index"))?);
            if !marked.contains(&id) {
                if budget == 0 { return Ok(Collection::Deferred); }
                budget -= 1;
                unreachable.insert(id, reverse(&tx, id)?.len());
            }
            iter.next()?;
        }
        drop(iter);
        let mut ready: VecDeque<_> = unreachable.iter().filter_map(|(&id, &n)| (n == 0).then_some(id)).collect();
        let mut order = Vec::new();
        while let Some(id) = ready.pop_front() {
            for edge in load(&tx, id)?.edges() {
                if let Some(count) = unreachable.get_mut(&edge.to) {
                    *count = count.checked_sub(1).ok_or(Error::Invalid("invalid reverse adjacency"))?;
                    if *count == 0 { ready.push_back(edge.to); }
                }
            }
            order.push(id);
        }
        if order.len() != unreachable.len() { return Err(Error::Invalid("unreachable graph is not closed for reclamation")); }
        drop(tx);

        for keys in root_keys.chunks(256).chain(metadata.chunks(256)) {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            for key in keys { tx.delete(key)?; }
            tx.commit().await?;
        }
        for ids in order.chunks(256) {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            for &id in ids {
                let node = load(&tx, id)?;
                tx.delete(key(NODE, id))?;
                tx.delete(key(INTERN, id))?;
                super::packages::remove(&mut tx, id, &node)?;
                super::artifacts::remove(&mut tx, id, &node)?;
                super::asts::remove(&mut tx, id, &node)?;
                for &edge in node.edges() {
                    tx.delete(adjacency(OUT, id, edge, edge.to))?;
                    tx.delete(adjacency(IN, edge.to, edge, id))?;
                }
            }
            tx.commit().await?;
        }
        Ok(Collection::Swept { roots_evicted: root_keys.len(), nodes_reclaimed: order.len() })
    }
    /// Call after graph collection. All still present graph nodes with blob
    /// edges and all uploads retain their bytes. Unknown directory entries
    /// and incomplete uploads are not candidates.
    pub async fn collect_cas(
        &self, cas: &CasStore, max_blob_marks: usize,
    ) -> Result<Option<usize>, Error> {
        let _exclusive = self.publication.write().await;
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        let mut it = tx.range(vec![NODE], vec![NODE + 1])?;
        let mut reachable = BTreeSet::new();
        it.seek_first()?;
        while it.valid() {
            let bytes = it.value()?;
            let id = NodeId(it.key().user_key().get(1..).and_then(|bytes| bytes.try_into().ok())
                .ok_or(Error::Invalid("bad node index during CAS marking"))?);
            if super::wire::hash(&bytes) != id { return Err(Error::Invalid("CAS mark encountered corrupt graph value")); }
            reachable.extend(super::wire::decode(&bytes)?.blobs);
            if reachable.len() > max_blob_marks { return Ok(None); }
            it.next()?;
        }
        Ok(Some(cas.sweep(&reachable)?))
    }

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
