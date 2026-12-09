//! Build and Check publication paths from the same Prepare identity. The
//! actual producer supplies typed results, never a client transport message.
use crate::graph::{
    Edge, EdgeKind, Error, GraphStore, LeaseGrant, Node, NodeId, NodeKind, RootKind, Snapshot,
    SnapshotId,
};
use serde::Serialize;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub enum Producer {
    Build { version: [u8; 32] },
    Check { version: [u8; 32] },
}

pub struct ProjectionPublication {
    snapshot: Snapshot,
    nodes: Vec<Node>,
}

impl ProjectionPublication {
    /// Snapshot is selected by the daemon, not submitted from the wire.
    /// If unchanged, the sibling phase remains reachable but is not an
    /// input to this derivation. Different comptime results invalidate it.
    pub fn new<T: Serialize>(
        mut snapshot: Snapshot,
        producer: Producer,
        comptime: NodeId,
        result: &T,
        evidence_roots: impl IntoIterator<Item = NodeId>,
        mut additions: Vec<Node>,
    ) -> Result<Self, Error> {
        let prepare = snapshot.roots.get(&RootKind::Preparation).copied()
            .ok_or(Error::Invalid("projection lacks real Prepare root"))?;
        let previous_comptime = snapshot.roots.insert(RootKind::Comptime, comptime);
        if previous_comptime != Some(comptime) {
            snapshot.roots.remove(&RootKind::Build);
            snapshot.roots.remove(&RootKind::Check);
        }
        let (role, kind) = match producer {
            Producer::Build { .. } => (RootKind::Build, NodeKind::Build),
            Producer::Check { .. } => (RootKind::Check, NodeKind::Check),
        };
        let mut edges = vec![
            Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: prepare },
            Edge { kind: EdgeKind::DerivedFrom, slot: 1, to: comptime },
        ];
        for (slot, to) in evidence_roots.into_iter().enumerate() {
            edges.push(Edge {
                kind: EdgeKind::Contains,
                to,
                slot: u32::try_from(slot).map_err(|_| Error::Invalid("too many projection evidence nodes"))?,
            });
        }
        let projection = Node::new(kind, serde_json::to_vec(&(producer, result))?, edges)?;
        snapshot.roots.insert(role, projection.id()?);
        additions.push(projection);
        Ok(Self { snapshot, nodes: additions })
    }

    pub async fn commit(self, store: &GraphStore, grant: LeaseGrant) -> Result<SnapshotId, Error> {
        store.publish_with_lease(&self.snapshot, self.nodes, Some(grant)).await
    }
}
