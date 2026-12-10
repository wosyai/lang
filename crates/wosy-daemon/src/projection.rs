//! Build and Check publication paths from the same Prepare identity. The
//! actual producer supplies typed results, never a client transport message.
use crate::graph::{
    Edge, EdgeKind, Error, GraphStore, LeaseGrant, Node, NodeId, NodeKind, RootKind, Snapshot,
    SnapshotId,
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Producer {
    Build { version: [u8; 32] },
    Check { version: [u8; 32] },
}

#[derive(Serialize, Deserialize)]
pub struct CheckRecord {
    pub witness: NodeId,
    pub outcome: wosy_protocol::Outcome,
    pub diagnostics: Vec<wosy_protocol::Diagnostic>,
}

#[derive(Serialize, Deserialize)]
pub struct BuildRecord {
    pub outcome: wosy_protocol::Outcome,
    pub diagnostics: Vec<wosy_protocol::Diagnostic>,
    pub artifacts: Vec<ArtifactSelection>,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct ArtifactSelection {
    pub recipe: NodeId,
    pub variant: wosy_protocol::Identity,
    pub key: wosy_protocol::Identity,
    pub codegen: wosy_protocol::Identity,
    pub partition: wosy_protocol::Identity,
}

pub struct ProjectionPublication {
    snapshot: Snapshot,
    nodes: Vec<Node>,
}

impl ProjectionPublication {
    pub fn build(
        snapshot: Snapshot, version: [u8; 32], comptime: NodeId, result: &BuildRecord,
        evidence: impl IntoIterator<Item = NodeId>, nodes: Vec<Node>,
    ) -> Result<Self, Error> {
        use std::collections::BTreeSet;
        let evidence: Vec<_> = evidence.into_iter().collect();
        let partitions: BTreeSet<_> = evidence.iter().map(|id| id.wire()).collect();
        let mut variants = BTreeSet::new();
        if result.outcome == wosy_protocol::Outcome::Rejected && !result.artifacts.is_empty() {
            return Err(Error::Invalid("rejected Build selected artifacts"));
        }
        let typed_nodes = nodes.iter().filter(|node| matches!(node.kind(), NodeKind::ArtifactRecipe | NodeKind::ArtifactPartition))
            .map(|node| Ok((node.id()?, node))).collect::<Result<std::collections::BTreeMap<_, _>, Error>>()?;
        for artifact in &result.artifacts {
            if !partitions.contains(&artifact.partition) || !partitions.contains(&artifact.recipe.wire())
                || !variants.insert(artifact.variant)
            {
                return Err(Error::Invalid("Build variant is not closed by the selected projection"));
            }
            let recipe = typed_nodes.get(&artifact.recipe)
                .ok_or(Error::Invalid("Build selected no canonical recipe for an artifact"))?;
            let inputs = crate::artifact::ArtifactInputs::from_recipe(recipe)?;
            if inputs.variant_identity()? != artifact.variant || inputs.codegen_identity()? != artifact.codegen
                || inputs.key()?.0 != artifact.key.0 || inputs.partitioned_ir.wire() != artifact.partition
                || inputs.producer != version
            {
                return Err(Error::Invalid("Build artifact disagrees with its canonical recipe"));
            }
            let partition = typed_nodes.get(&inputs.partitioned_ir)
                .ok_or(Error::Invalid("Build selected no typed artifact partition"))?;
            let contents = crate::partition::Partition::from_graph(partition)?;
            let prepare = snapshot.roots.get(&RootKind::Preparation).copied()
                .ok_or(Error::Invalid("artifact partition lacks the target's Prepare"))?;
            let expected = [prepare, inputs.comptime_values, inputs.build_inputs].into_iter()
                .chain(inputs.policies.iter().copied());
            if contents.blob != inputs.ir_content || contents.producer != version
                || !partition.edges().iter().map(|edge| (edge.kind, edge.to)).eq(
                    expected.map(|node| (EdgeKind::DerivedFrom, node)))
            {
                return Err(Error::Invalid("Build recipe and partition do not share the selected compiler inputs"));
            }
        }
        Self::new(snapshot, Producer::Build { version }, comptime, result, evidence, nodes, None)
    }

    pub fn check(
        snapshot: Snapshot, version: [u8; 32], comptime: NodeId, result: &CheckRecord, metadata: Option<NodeId>,
        evidence: impl IntoIterator<Item = NodeId>, nodes: Vec<Node>,
    ) -> Result<Self, Error> {
        let evidence: Vec<_> = evidence.into_iter().collect();
        let witness = nodes.iter().filter(|node| node.kind() == NodeKind::Witness)
            .find(|node| node.id().is_ok_and(|id| id == result.witness))
            .ok_or(Error::Invalid("Check did not produce its one selected witness node"))?;
        if !evidence.contains(&result.witness) {
            return Err(Error::Invalid("the Check witness is not rooted in the selected result"));
        }
        crate::witness::verify_node(witness, version)?;
        Self::new(snapshot, Producer::Check { version }, comptime, result, evidence, nodes, metadata)
    }

    /// Snapshot is selected by the daemon, not submitted from the wire.
    /// If unchanged, the sibling phase remains reachable but is not an
    /// input to this derivation. Different comptime results invalidate it.
    fn new<T: Serialize>(
        mut snapshot: Snapshot,
        producer: Producer,
        comptime: NodeId,
        result: &T,
        evidence_roots: impl IntoIterator<Item = NodeId>,
        mut additions: Vec<Node>,
        metadata: Option<NodeId>,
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
        if let Some(to) = metadata {
            if role != RootKind::Check || snapshot.roots.get(&RootKind::Annotations) != Some(&to) {
                return Err(Error::Invalid("authored source metadata belongs to another Check snapshot"));
            }
            edges.push(Edge { kind: EdgeKind::DerivedFrom, slot: 2, to });
        }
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

    /// Commit the job result, closure and caller lease together. A replaced
    /// worker cannot publish a new visible root, and recovery cannot find a
    /// published verdict whose job-completion transaction never happened.
    pub async fn complete(
        self, store: &GraphStore, ready: &ReadyProjection, grant: LeaseGrant,
        claim: crate::graph::JobClaim, now: u64,
    ) -> Result<SnapshotId, Error> {
        let id = ready.job.ok_or(Error::Invalid("projection was not scheduled"))?;
        store.publish_completed_job(&self.snapshot, self.nodes, grant, crate::graph::jobs::Completion {
            id, claim, inputs_snapshot: ready.inputs, occurrence_context: ready.occurrence_context, now,
        }).await
    }

}

/// Comptime results are active independent immutable inputs, with their own
/// retention. The job's key never contains the edit event, annotation plane,
/// other projection's verdict, or an unverified command string.
pub struct ReadyProjection {
    pub inputs: SnapshotId,
    pub job: Option<crate::graph::JobId>,
    pub projection: wosy_protocol::Projection,
    pub(crate) check_metadata: Option<NodeId>,
    occurrence_context: crate::graph::RevisionEvent,
}

pub async fn admit_projection(
    store: &GraphStore,
    mut snapshot: Snapshot,
    grant: LeaseGrant,
    projection: wosy_protocol::Projection,
    producer_version: Option<[u8; 32]>,
    occurrence_context: crate::graph::RevisionEvent,
    comptime: NodeId,
    nodes: Vec<Node>,
    observes_authored_source: bool,
) -> Result<ReadyProjection, Error> {
    use crate::graph::{JobPhase, JobPriority, JobRequest};
    use wosy_protocol::Projection;
    let job = match (projection, producer_version) {
        (Projection::Parse, None) => None,
        (Projection::Check(options), Some(producer)) => Some((JobPhase::Check, producer, Some(options))),
        (Projection::Build, Some(producer)) => Some((JobPhase::Build, producer, None)),
        _ => return Err(Error::Invalid("projection registration does not match the requested command")),
    };
    let prepare = snapshot.roots.get(&RootKind::Preparation).copied()
        .ok_or(Error::Invalid("projection cannot be admitted without canonical Prepare"))?;
    if snapshot.roots.insert(RootKind::Comptime, comptime) != Some(comptime) {
        snapshot.roots.remove(&RootKind::Build);
        snapshot.roots.remove(&RootKind::Check);
    }
    let check_metadata = if observes_authored_source {
        if !matches!(projection, Projection::Check(_)) {
            return Err(Error::Invalid("authored source metadata is not an executable Build dependency"));
        }
        Some(*snapshot.roots.get(&RootKind::Annotations)
            .ok_or(Error::Invalid("source-aware Check requires original annotations"))?)
    } else { None };
    let inputs = store.publish_with_lease(&snapshot, nodes, Some(grant)).await?;
    let job = if let Some((phase, producer, check_options)) = job {
        let request = JobRequest {
            phase, producer, check_options, occurrence_context: Some(occurrence_context), inputs: [prepare, comptime].into_iter().chain(check_metadata).collect(),
        };
        Some(store.enqueue(inputs, request, JobPriority::Requested).await?)
    } else {
        None
    };
    Ok(ReadyProjection { inputs, job, projection, occurrence_context, check_metadata })
}

/// Reattach completed work only to the same immutable compiler inputs and
/// producer. The new snapshot retains its own source event and annotations;
/// returning reusable compiler work does not rewind the source observation.
pub enum RestoredProjection {
    Build(SnapshotId, BuildRecord),
    Check(SnapshotId, CheckRecord),
}

pub async fn restore_projection(
    store: &GraphStore,
    ready: &ReadyProjection,
    grant: LeaseGrant,
    now: u64,
) -> Result<Option<RestoredProjection>, Error> {
    use crate::graph::JobPhase;
    use wosy_protocol::Projection;
    let (phase, role, kind) = match ready.projection {
        Projection::Parse => return Ok(None),
        Projection::Build => (JobPhase::Build, RootKind::Build, NodeKind::Build),
        Projection::Check(_) => (JobPhase::Check, RootKind::Check, NodeKind::Check),
    };
    let Some(job) = ready.job else { return Ok(None); };
    let Some((_, read)) = store.read_authorized(ready.inputs.wire(), grant.principal, now).await?
        else { return Ok(None); };
    let Some((request, saved)) = read.completed_job_result(job)? else { return Ok(None); };
    let mut selected = read.selected_snapshot()?;
    drop(read);
    let prepare = selected.roots.get(&RootKind::Preparation).copied()
        .ok_or(Error::Invalid("completed projection lacks selected Prepare"))?;
    let comptime = selected.roots.get(&RootKind::Comptime).copied()
        .ok_or(Error::Invalid("completed projection lacks selected Comptime"))?;
    if ready.check_metadata.is_some_and(|metadata| selected.roots.get(&RootKind::Annotations) != Some(&metadata)) {
        return Err(Error::Invalid("saved Check metadata belongs to a different annotation plane"));
    }
    let prerequisites: Vec<_> = [prepare, comptime].into_iter().chain(ready.check_metadata).collect();
    let inputs: Vec<_> = prerequisites.iter().enumerate()
        .map(|(slot, &to)| Edge { kind: EdgeKind::DerivedFrom, slot: slot as u32, to })
        .collect();
    if saved.kind() != kind || request.phase != phase || request.inputs != prerequisites
        || request.occurrence_context != Some(ready.occurrence_context)
        || request.check_options != match ready.projection { Projection::Check(options) => Some(options), _ => None }
        || !saved.edges().iter().filter(|edge| edge.kind == EdgeKind::DerivedFrom).eq(inputs.iter())
    {
        return Err(Error::Invalid("completed projection job does not apply to these compiler inputs"));
    }
    let expected_version = request.producer;
    selected.roots.insert(role, saved.id()?);
    match ready.projection {
        Projection::Build => {
            let (producer, result): (Producer, BuildRecord) = serde_json::from_slice(saved.data())?;
            if producer != (Producer::Build { version: expected_version }) {
                return Err(Error::Invalid("completed Build record came from a different producer"));
            }
            let root = store.publish_with_lease(&selected, [], Some(grant)).await?;
            Ok(Some(RestoredProjection::Build(root, result)))
        }
        Projection::Check(_) => {
            let (producer, result): (Producer, CheckRecord) = serde_json::from_slice(saved.data())?;
            if producer != (Producer::Check { version: expected_version }) {
                return Err(Error::Invalid("completed Check record came from a different producer"));
            }
            let root = store.publish_with_lease(&selected, [], Some(grant)).await?;
            Ok(Some(RestoredProjection::Check(root, result)))
        }
        Projection::Parse => unreachable!("Parse has no persisted derivation"),
    }
}
