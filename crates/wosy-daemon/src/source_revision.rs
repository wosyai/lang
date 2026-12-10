//! Close a publication from the authorized base and lowered CST deltas.
//! This produces source roots only, never a fabricated Build or Check verdict.
use crate::graph::{
    Edge, EdgeKind, Error, GitPackageKey, GraphRead, GraphStore, Node, NodeId, NodeKind, RevisionEvent, RootKind,
    Snapshot, SnapshotId, SourceForest,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use wosy_protocol::{CstDelta, Identity, WorkspaceRevision};

#[derive(Clone, Copy, Debug)]
pub struct ProducerSchema {
    pub grammar: Identity,
    pub lowering: Identity,
}

#[derive(Deserialize, Serialize)]
struct Configuration {
    project_config: Identity,
    profile: Identity,
    grammar: Identity,
    lowering: Identity,
}

pub(crate) fn recorded_schema(node: &Node) -> Result<ProducerSchema, Error> {
    if node.kind() != NodeKind::ProjectConfig { return Err(Error::Invalid("snapshot has no canonical project configuration")); }
    let record: Configuration = serde_json::from_slice(node.data())?;
    Ok(ProducerSchema { grammar: record.grammar, lowering: record.lowering })
}

#[derive(Deserialize, Serialize)]
struct Provenance {
    occurrence_context: RevisionEvent,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    file_epoch: Option<RevisionEvent>,
    effective_inputs: Identity,
    git: Option<GitPackageKey>,
}

pub(crate) fn selected_file_epoch(read: &GraphRead<'_>) -> Result<Option<RevisionEvent>, Error> {
    let Some(node) = read.component(RootKind::Provenance)? else { return Ok(None); };
    Ok(serde_json::from_slice::<Provenance>(node.data())?.file_epoch)
}

pub struct SourcePublication {
    snapshot: Snapshot,
    nodes: Vec<Node>,
    pub(crate) occurrence_context: RevisionEvent,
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
        dependency_nodes: impl IntoIterator<Item = Node>,
    ) -> Result<Self, Error> {
        if revision.grammar != producer.grammar || revision.lowering != producer.lowering {
            return Err(Error::Invalid("incompatible grammar or lowering producer"));
        }
        let event = RevisionEvent::from_producer_event(revision.event.0);
        let mut adjacent_epoch = None;
        let mut prior_event_source = None;
        if let Some(read) = base {
            let prior = read.selected_snapshot()?;
            if prior.event == event { prior_event_source = prior.roots.get(&RootKind::ExecutableSource).copied(); }
            if prior.event == event || Some(prior.event.wire()) == revision.previous_observation {
                adjacent_epoch = selected_file_epoch(read)?;
            }
        }
        let mut forest = SourceForest::rooted(base)?;
        forest.track_lineage(event, adjacent_epoch)?;
        for delta in deltas { forest.apply(delta)?; }
        let source = forest.finish()?;
        if prior_event_source.is_some_and(|previous| previous != source.executable) {
            return Err(Error::Invalid("one exact revision event cannot have two executable source roots"));
        }
        let mut nodes = source.nodes;
        nodes.extend(dependency_nodes);

        let configuration = Node::new(NodeKind::ProjectConfig, serde_json::to_vec(&Configuration {
            project_config: revision.project_config,
            profile: revision.profile,
            grammar: revision.grammar,
            lowering: revision.lowering,
        })?, Vec::new())?;
        let config = configuration.id()?;
        nodes.push(configuration);

        let edges = dependency_roots.into_iter().enumerate().map(|(slot, to)|
            Ok(Edge { kind: EdgeKind::Contains, to, slot: u32::try_from(slot)
                .map_err(|_| Error::Invalid("dependency index exceeds graph format"))? }))
            .collect::<Result<Vec<_>, Error>>()?;
        let dependencies = Node::new(NodeKind::Dependency, revision.dependencies.0.to_vec(), edges)?;
        let dep_root = dependencies.id()?;
        nodes.push(dependencies);

        let occurrence_context = if let Some(base) = base {
            let prior = base.selected_snapshot()?;
            if (prior.event == event || Some(prior.event.wire()) == revision.previous_observation)
                && prior.roots.get(&RootKind::ExecutableSource) == Some(&source.executable)
                && prior.roots.get(&RootKind::ProjectConfig) == Some(&config)
                && prior.roots.get(&RootKind::Dependencies) == Some(&dep_root)
            {
                base.component(RootKind::Provenance)?.map(|node| {
                    serde_json::from_slice::<Provenance>(node.data()).map(|value| value.occurrence_context)
                }).transpose()?.unwrap_or(prior.event)
            } else {
                event
            }
        } else {
            event
        };
        let mut provenance_edges = vec![
            Edge { kind: EdgeKind::About, slot: 0, to: source.executable },
            Edge { kind: EdgeKind::About, slot: 1, to: source.annotations },
        ];
        provenance_edges.extend(source.lineage.map(|to| Edge { kind: EdgeKind::About, slot: 2, to }));
        let provenance = Node::new(NodeKind::Provenance, serde_json::to_vec(&Provenance {
            occurrence_context, file_epoch: Some(adjacent_epoch.unwrap_or(event)),
            effective_inputs: revision.executable_inputs,
            git: revision.git.as_ref().map(|git|
                GitPackageKey::from_canonical_origin(&git.origin, &git.revision, &git.tree))
                .transpose()?,
        })?, provenance_edges)?;
        let provenance_id = provenance.id()?;
        nodes.push(provenance);

        let snapshot = Snapshot {
            event,
            roots: BTreeMap::from([
                (RootKind::ProjectConfig, config),
                (RootKind::ExecutableSource, source.executable),
                (RootKind::Annotations, source.annotations),
                (RootKind::Dependencies, dep_root),
                (RootKind::Provenance, provenance_id),
            ]),
        };
        Ok(Self { snapshot, nodes, occurrence_context })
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
