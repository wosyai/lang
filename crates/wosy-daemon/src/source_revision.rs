//! Close a publication from the authorized base and lowered CST deltas.
//! This produces source roots only, never a fabricated Build or Check verdict.
use crate::graph::{
    Edge, EdgeKind, Error, GitPackageKey, GraphRead, GraphStore, Node, NodeId, NodeKind, RevisionEvent, RootKind,
    Snapshot, SnapshotId, SourceForest,
};
use serde::Serialize;
use std::collections::BTreeMap;
use wosy_protocol::{CstDelta, Identity, WorkspaceRevision};

#[derive(Clone, Copy, Debug)]
pub struct ProducerSchema {
    pub grammar: Identity,
    pub lowering: Identity,
}

#[derive(Serialize)]
struct Configuration {
    project_config: Identity,
    profile: Identity,
    grammar: Identity,
    lowering: Identity,
}

#[derive(Serialize)]
struct Provenance {
    effective_inputs: Identity,
    git: Option<GitPackageKey>,
}

pub struct SourcePublication {
    snapshot: Snapshot,
    nodes: Vec<Node>,
}

impl SourcePublication {
    /// The actual immutable dependency and patch roots are supplied by the
    /// daemon's dependency resolver; it never fabricates them from Git names.
    /// `base` must be opened from the requesting workspace's authorized root.
    pub fn prepare(
        base: Option<&GraphRead<'_>>,
        revision: &WorkspaceRevision,
        deltas: &[CstDelta],
        producer: ProducerSchema,
        dependency_roots: impl IntoIterator<Item = NodeId>,
    ) -> Result<Self, Error> {
        if revision.grammar != producer.grammar || revision.lowering != producer.lowering {
            return Err(Error::Invalid("incompatible grammar or lowering producer"));
        }
        let mut forest = SourceForest::rooted(base)?;
        for delta in deltas { forest.apply(delta)?; }
        let source = forest.finish()?;
        let mut nodes = source.nodes;

        let configuration = Node::new(NodeKind::ProjectConfig, serde_json::to_vec(&Configuration {
            project_config: revision.project_config,
            profile: revision.profile,
            grammar: revision.grammar,
            lowering: revision.lowering,
        })?, Vec::new())?;
        let config = configuration.id()?;
        nodes.push(configuration);

        let provenance = Node::new(NodeKind::Provenance, serde_json::to_vec(&Provenance {
            effective_inputs: revision.executable_inputs,
            git: revision.git.as_ref().map(|git|
                GitPackageKey::from_canonical_origin(&git.origin, &git.revision, &git.tree))
                .transpose()?,
        })?, vec![
            Edge { kind: EdgeKind::About, slot: 0, to: source.executable },
            Edge { kind: EdgeKind::About, slot: 1, to: source.annotations },
        ])?;
        let provenance_id = provenance.id()?;
        nodes.push(provenance);

        let edges = dependency_roots.into_iter().enumerate().map(|(slot, to)|
            Ok(Edge { kind: EdgeKind::Contains, to, slot: u32::try_from(slot)
                .map_err(|_| Error::Invalid("dependency index exceeds graph format"))? }))
            .collect::<Result<Vec<_>, Error>>()?;
        let dependencies = Node::new(NodeKind::Dependency, revision.dependencies.0.to_vec(), edges)?;
        let dep_root = dependencies.id()?;
        nodes.push(dependencies);

        let snapshot = Snapshot {
            event: RevisionEvent::from_producer_event(revision.event.0),
            roots: BTreeMap::from([
                (RootKind::ProjectConfig, config),
                (RootKind::ExecutableSource, source.executable),
                (RootKind::Annotations, source.annotations),
                (RootKind::Dependencies, dep_root),
                (RootKind::Provenance, provenance_id),
            ]),
        };
        Ok(Self { snapshot, nodes })
    }

    pub async fn publish_for_session(
        self, store: &GraphStore, grant: crate::graph::LeaseGrant,
    ) -> Result<SnapshotId, Error> {
        store.publish_with_lease(&self.snapshot, self.nodes, Some(grant)).await
    }

    pub async fn publish(self, store: &GraphStore) -> Result<SnapshotId, Error> {
        store.publish(&self.snapshot, self.nodes).await
    }
}
