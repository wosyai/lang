//! Reverse traversal for the internal scheduler. No client request accepts
//! these global graph identities.
use super::{key, reverse, Error, GraphStore, NodeId, NODE};
use std::collections::{BTreeSet, VecDeque};
use surrealkv::{Mode, Transaction};

pub struct Affected<'graph> {
    _access: tokio::sync::RwLockReadGuard<'graph, ()>,
    tx: Transaction,
    pending: VecDeque<NodeId>,
    seen: BTreeSet<NodeId>,
}

impl GraphStore {
    /// Take the starting nodes from accepted producer deltas, not hash
    /// addresses supplied over the transport. Results are only scheduler work.
    pub async fn affected(
        &self, changed: impl IntoIterator<Item = NodeId>,
    ) -> Result<Affected<'_>, Error> {
        let access = self.publication.read().await;
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        let mut pending = VecDeque::new();
        let mut seen = BTreeSet::new();
        for input in changed {
            if tx.get(key(NODE, input))?.is_none() { return Err(Error::Missing(input)); }
            if seen.insert(input) { pending.push_back(input); }
        }
        Ok(Affected { _access: access, tx, pending, seen })
    }
}

impl Affected<'_> {
    /// Return at most one work item. The scheduler can yield between storage
    /// batches without losing edges or interpreting a partial walk as proof.
    pub fn next_node(&mut self) -> Result<Option<NodeId>, Error> {
        let Some(&head) = self.pending.front() else { return Ok(None); };
        let parents = reverse(&self.tx, head)?;
        self.pending.pop_front();
        for (parent, _) in parents {
            if self.seen.insert(parent) { self.pending.push_back(parent); }
        }
        Ok(Some(head))
    }
}
