//! Root publication, retention changes and active graph readers are excluded
//! for bounded retirement batches. Orphan work is persisted as root and
//! parent references disappear; the live graph is never buffered or marked.
use super::{
    adjacency, key, load, prefix_end, Error, GraphStore, NodeId, SnapshotId,
    IN, INTERN, NODE, OUT, ROOT,
};
use super::jobs::{node_needed, retire_unused_job, root_in_use, sweep_consumer, JOB, JOB_CONSUMER};
use super::retention::{expire_lease_batch, root_retained, CasStore};
use surrealkv::{Durability, LSMIterator, Mode, Transaction};

const ORPHAN: u8 = 14;
const SWEEP_CURSOR: u8 = 21;

pub(super) fn queue_orphan(tx: &mut Transaction, node: NodeId) -> Result<(), Error> {
    tx.set(key(ORPHAN, node), Vec::new())?;
    Ok(())
}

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
        let capacity = max_buffered_records.min(256);
        if capacity == 0 { return Ok(Collection::Deferred); }
        let _exclusive = self.publication.write().await;

        // Never buffer the entire set of active jobs or retention records.
        // Each small transaction has its own durable progress; interrupted
        // maintenance can resume without treating the live graph as garbage.
        {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            if expire_lease_batch(&mut tx, now_unix_millis, capacity)? != 0 { tx.commit().await?; }
        }
        let roots_evicted = {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            let mut count = 0;
            for row in sweep_page(&mut tx, ROOT, capacity)? {
                let root = SnapshotId(queue_id(&row)?);
                if root_retained(&tx, root, now_unix_millis)? || root_in_use(&tx, root, now_unix_millis)? {
                    continue;
                }
                tx.delete(row)?;
                queue_orphan(&mut tx, root.0)?;
                count += 1;
            }
            tx.commit().await?;
            count
        };
        {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            for row in sweep_page(&mut tx, JOB_CONSUMER, capacity)? { sweep_consumer(&mut tx, &row)?; }
            tx.commit().await?;
        }
        {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            for row in sweep_page(&mut tx, JOB, capacity)? {
                retire_unused_job(&mut tx, &row, now_unix_millis)?;
            }
            tx.commit().await?;
        }

        let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
        let candidates = candidate_ids(&tx, capacity)?;
        let mut reclaimed = 0;
        // Clear all examined queue entries first. A reclaimed parent's child
        // may be in the same batch and must not lose the last-parent notice.
        for &id in &candidates { tx.delete(key(ORPHAN, id))?; }
        for id in candidates {
            if node_needed(&tx, id)? || tx.get(key(ROOT, id))?.is_some() || has_parent(&tx, id)?
                || tx.get_for_update(key(NODE, id))?.is_none()
            {
                continue;
            }
            let node = load(&tx, id)?;
            tx.delete(key(NODE, id))?;
            tx.delete(key(INTERN, id))?;
            super::packages::remove(&mut tx, id, &node)?;
            super::artifacts::remove(&mut tx, id, &node)?;
            super::asts::remove(&mut tx, id, &node)?;
            for &blob in &node.blobs { tx.delete(super::blob_reference(blob, id))?; }
            for &edge in node.edges() {
                tx.delete(adjacency(OUT, id, edge, edge.to))?;
                tx.delete(adjacency(IN, edge.to, edge, id))?;
                queue_orphan(&mut tx, edge.to)?;
            }
            reclaimed += 1;
        }
        tx.commit().await?;
        Ok(Collection::Swept { roots_evicted, nodes_reclaimed: reclaimed })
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

fn has_parent(tx: &Transaction, target: NodeId) -> Result<bool, Error> {
    let start = key(IN, target);
    let end = prefix_end(&start);
    let mut iter = tx.range(start, end)?;
    iter.seek_first()?;
    Ok(iter.valid())
}

/// Continue by key across sweeps, even when the scanned page contains only
/// retained records. A stable early pin cannot starve a later expired root.
fn sweep_page(tx: &mut Transaction, tag: u8, maximum: usize) -> Result<Vec<Vec<u8>>, Error> {
    let cursor_key = vec![SWEEP_CURSOR, tag];
    let begin = match tx.get(&cursor_key)? {
        None => vec![tag],
        Some(last) if last.first() == Some(&tag) => prefix_end(&last),
        _ => return Err(Error::Invalid("maintenance cursor namespace mismatch")),
    };
    let end = vec![tag + 1];
    let (rows, exhausted) = if begin < end {
        let mut iter = tx.range(begin, end)?;
        let mut rows = Vec::new();
        iter.seek_first()?;
        while iter.valid() && rows.len() < maximum {
            rows.push(iter.key().user_key().to_vec());
            iter.next()?;
        }
        (rows, !iter.valid())
    } else {
        (Vec::new(), true)
    };
    if exhausted { tx.delete(cursor_key)?; }
    else if let Some(last) = rows.last() { tx.set(cursor_key, last.clone())?; }
    Ok(rows)
}
