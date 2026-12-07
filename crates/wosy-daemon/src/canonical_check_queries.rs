//! Immutable results of evaluator-owned typed Check queries. This layer does
//! not generate semantic inputs, decode proofs or publish Check diagnostics.
use crate::{key, read_verified_node_with, Kind, Node, NodeId, Result, SourceStorageWorker, SourceStore};
use crate::storage_worker::QueryPhases;
use std::sync::Arc;
use surrealkv::{Durability, Mode, Transaction};

const CHECK_QUERY_BY_INPUT: u8 = 28;
const HEADER: usize = 64;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalCheckQuery {
    /// Compiler/evaluator image and compatible target/profile/config policy.
    /// Excludes the source revision and unrelated selections.
    pub epoch: NodeId,
    /// Evaluator-generated typed query identity including body, concrete
    /// provider, entry assumptions, specialization and non-query inputs.
    pub input: NodeId,
    /// Evaluated/restored direct dependencies, in evaluator-defined order.
    /// These identify results, not file/module names or mutable key slots.
    pub dependencies: Vec<NodeId>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct CanonicalCheckQueryResult {
    pub node: NodeId,
    pub proof: Vec<u8>,
}

impl CanonicalCheckQuery {
    fn index(&self) -> [u8; 33] {
        let mut hash = blake3::Hasher::new_derive_key("WOSY canonical typed Check query input v1");
        hash.update(&self.epoch.0).update(&self.input.0);
        for dep in &self.dependencies {
            hash.update(&dep.0);
        }
        key(CHECK_QUERY_BY_INPUT, NodeId(*hash.finalize().as_bytes()))
    }

    fn node(&self, proof: &[u8]) -> Node {
        let mut data = Vec::with_capacity(HEADER + proof.len());
        data.extend_from_slice(&self.epoch.0);
        data.extend_from_slice(&self.input.0);
        data.extend_from_slice(proof);
        Node { kind: Kind::SemanticCheckQuery, data, children: self.dependencies.clone() }
    }

    fn dependencies_exist(&self, tx: &Transaction) -> Result<()> {
        for &id in &self.dependencies {
            let node = read_verified_node_with(tx, id, |_| Ok(()))?;
            if node.kind != Kind::SemanticCheckQuery || !node.data.starts_with(&self.epoch.0) {
                return Err("Check query dependency is not an immutable result in this evaluator scope".into());
            }
        }
        Ok(())
    }

    fn lookup(&self, tx: &Transaction) -> Result<Option<CanonicalCheckQueryResult>> {
        let Some(value) = tx.get(&self.index())? else { return Ok(None); };
        let id = NodeId(value.as_slice().try_into().map_err(|_| "invalid Check query input index")?);
        let node = read_verified_node_with(tx, id, |_| Ok(()))?;
        if node.kind != Kind::SemanticCheckQuery || node.data.len() <= HEADER
            || node.data[..32] != self.epoch.0 || node.data[32..HEADER] != self.input.0
            || node.children != self.dependencies
        {
            return Err("Check query index differs from its immutable result".into());
        }
        self.dependencies_exist(tx)?;
        Ok(Some(CanonicalCheckQueryResult { node: id, proof: node.data[HEADER..].to_vec() }))
    }
}

impl SourceStore {
    pub fn canonical_check_query(&self, query: &CanonicalCheckQuery) -> Result<Option<CanonicalCheckQueryResult>> {
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        query.lookup(&tx)
    }

    /// Recomputable query results use eventual durability; they are not pins.
    /// A different proof for identical inputs cannot overwrite an existing
    /// result. Publication of a command snapshot is a separate operation.
    pub async fn publish_canonical_check_query(&self, query: &CanonicalCheckQuery, proof: &[u8]) -> Result<NodeId> {
        publish(QueryPhases::direct(self), query.clone(), proof.to_vec()).await
    }
}

impl SourceStorageWorker {
    /// Copy neither the store nor a proof payload back onto the protocol
    /// worker while the immutable record is being fetched and validated.
    pub async fn load_canonical_check_query(
        &self, query: CanonicalCheckQuery,
    ) -> Result<Option<CanonicalCheckQueryResult>> {
        let slot = self.try_slot()?;
        self.spawn_reserved(slot, move |store| store.canonical_check_query(&query)).await?
    }

    /// Stage validation, index updates and both edge directions off the
    /// protocol worker. The existing asynchronous SurrealKV commit owns
    /// its transaction and keeps the same storage permit until completion.
    pub async fn save_canonical_check_query(
        &self, query: CanonicalCheckQuery, proof: Vec<u8>,
    ) -> Result<NodeId> {
        let slot = self.try_slot()?;
        self.spawn_reserved_query(slot, None, move |worker| async move {
            publish(QueryPhases::new(&worker.store, Some(&worker), None), query, proof).await
        }).await?
    }
}

enum Publication {
    Existing(NodeId),
    Staged(NodeId, Transaction),
}

async fn publish(
    phases: QueryPhases<'_>, query: CanonicalCheckQuery, proof: Vec<u8>,
) -> Result<NodeId> {
    if proof.is_empty() {
        return Err("empty canonical Check query proof".into());
    }
    let query = Arc::new(query);
    let proof = Arc::new(proof);
    loop {
        let (query, proof) = (Arc::clone(&query), Arc::clone(&proof));
        let staged = phases.run(move |store| {
            let index = query.index();
            let node = query.node(&proof);
            let id = Node::id(&node.encode());
            let mut tx = store.tree.begin()?;
            tx.set_durability(Durability::Eventual);
            if tx.get_for_update(&index)?.is_some() {
                let old = query.lookup(&tx)?.ok_or("missing indexed Check query result")?;
                return if old.node == id {
                    Ok(Publication::Existing(id))
                } else {
                    Err("two distinct Check query results for identical evaluator inputs".into())
                };
            }
            query.dependencies_exist(&tx)?;
            super::semantic_snapshot::intern(&mut tx, id, &node)?;
            tx.set(&index, &id.0)?;
            Ok(Publication::Staged(id, tx))
        }).await?;
        match staged {
            Publication::Existing(id) => return Ok(id),
            Publication::Staged(id, mut tx) => match tx.commit().await {
                Ok(()) => return Ok(id),
                Err(surrealkv::Error::TransactionWriteConflict) => {}
                Err(error) => return Err(error.into()),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[tokio::test]
    async fn immutable_query_results_share_only_equal_typed_support() -> Result<()> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!("wosy-check-query-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        struct Clean(std::path::PathBuf);
        impl Drop for Clean {
            fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
        }
        let _clean = Clean(root.clone());
        let query = |input, dependencies| CanonicalCheckQuery {
            epoch: NodeId([1; 32]), input: NodeId([input; 32]), dependencies,
        };
        let a = query(2, vec![]);
        let b = query(3, vec![]);
        let c = query(4, vec![]);
        let store = SourceStore::open(&root, 32 * 1024 * 1024)?;
        let (a1, a2) = tokio::join!(
            store.publish_canonical_check_query(&a, b"a"),
            store.publish_canonical_check_query(&a, b"a"),
        );
        let a_id = a1?;
        assert_eq!(a_id, a2?, "concurrent identical publications must intern once");
        let b_id = store.publish_canonical_check_query(&b, b"b").await?;
        let c_id = store.publish_canonical_check_query(&c, b"c").await?;
        let d = query(5, vec![a_id, b_id]);
        let d_id = store.publish_canonical_check_query(&d, b"d").await?;
        assert!(store.publish_canonical_check_query(&d, b"different").await.is_err());
        let conflict = query(8, vec![a_id, d_id]);
        let (left, right) = tokio::join!(
            store.publish_canonical_check_query(&conflict, b"left"),
            store.publish_canonical_check_query(&conflict, b"right"),
        );
        let (node, proof) = match (left, right) {
            (Ok(node), Err(_)) => (node, b"left".as_slice()),
            (Err(_), Ok(node)) => (node, b"right".as_slice()),
            outcomes => panic!("expected exactly one accepted publication: {outcomes:?}"),
        };
        let committed = store.canonical_check_query(&conflict)?.unwrap();
        assert_eq!(committed.node, node);
        assert_eq!(committed.proof, proof);
        assert!(store.publish_canonical_check_query(&query(6, vec![NodeId([9; 32])]), b"orphan").await.is_err());
        store.close().await?;

        let store = SourceStore::open(&root, 32 * 1024 * 1024)?;
        let changed_a = query(7, vec![]);
        assert!(store.canonical_check_query(&changed_a)?.is_none());
        let changed_a_id = store.publish_canonical_check_query(&changed_a, b"new A").await?;
        let changed_d = query(5, vec![changed_a_id, b_id]);
        assert!(store.canonical_check_query(&changed_d)?.is_none());
        assert_eq!(store.canonical_check_query(&b)?.unwrap().node, b_id);
        assert_eq!(store.canonical_check_query(&c)?.unwrap().node, c_id);
        assert_eq!(store.canonical_check_query(&d)?.unwrap().node, d_id);
        assert_eq!(store.canonical_check_query(&a)?.unwrap().proof, b"a");
        store.close().await
    }
}
