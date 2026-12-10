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

/// Comptime results are active independent immutable inputs, with their own
/// retention. The job's key never contains the edit event, annotation plane,
/// other projection's verdict, or an unverified command string.
pub struct ReadyProjection {
    pub inputs: SnapshotId,
    pub job: Option<crate::graph::JobId>,
    pub projection: wosy_protocol::Projection,
}

pub async fn admit_projection(
    store: &GraphStore,
    mut snapshot: Snapshot,
    grant: LeaseGrant,
    projection: wosy_protocol::Projection,
    producer_version: Option<[u8; 32]>,
    comptime: NodeId,
    nodes: Vec<Node>,
) -> Result<ReadyProjection, Error> {
    use crate::graph::{JobPhase, JobPriority, JobRequest};
    use wosy_protocol::Projection;
    let job = match (projection, producer_version) {
        (Projection::Parse, None) => None,
        (Projection::Check, Some(producer)) => Some((JobPhase::Check, producer)),
        (Projection::Build, Some(producer)) => Some((JobPhase::Build, producer)),
        _ => return Err(Error::Invalid("projection registration does not match the requested command")),
    };
    let prepare = snapshot.roots.get(&RootKind::Preparation).copied()
        .ok_or(Error::Invalid("projection cannot be admitted without canonical Prepare"))?;
    if snapshot.roots.insert(RootKind::Comptime, comptime) != Some(comptime) {
        snapshot.roots.remove(&RootKind::Build);
        snapshot.roots.remove(&RootKind::Check);
    }
    let inputs = store.publish_with_lease(&snapshot, nodes, Some(grant)).await?;
    let job = if let Some((phase, producer)) = job {
        let request = JobRequest { phase, producer, inputs: vec![prepare, comptime] };
        Some(store.enqueue(inputs, request, JobPriority::Requested).await?)
    } else {
        None
    };
    Ok(ReadyProjection { inputs, job, projection })
}
