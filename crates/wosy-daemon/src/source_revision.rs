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

#[cfg(feature = "compiler-kernel")]
pub(crate) fn matches_resolution(
    selected: &GraphRead<'_>, expected: &crate::prepare::ResolutionIdentity,
) -> Result<bool, Error> {
    let Some(config) = selected.component(RootKind::ProjectConfig)? else { return Ok(false); };
    let Some(dependencies) = selected.component(RootKind::Dependencies)? else { return Ok(false); };
    let config: Configuration = serde_json::from_slice(config.data())?;
    Ok(config.project_config == expected.project_config && config.profile == expected.profile
        && dependencies.data() == expected.dependencies.0)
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

fn source_provenance(read: &GraphRead<'_>) -> Result<Option<Provenance>, Error> {
    Ok(read.component(RootKind::Provenance)?
        .map(|node| serde_json::from_slice(node.data())).transpose()?)
}

pub(crate) fn selected_file_epoch(read: &GraphRead<'_>) -> Result<Option<RevisionEvent>, Error> {
    Ok(source_provenance(read)?.and_then(|p| p.file_epoch))
}

pub struct SourcePublication {
    snapshot: Snapshot,
    nodes: Vec<Node>,
    pub(crate) occurrence_context: RevisionEvent,
}

impl SourcePublication {
    /// Parse has no dependency resolver. Preserve the already selected closure
    /// of the same configuration, rather than replacing it with a bare root
    /// and breaking occurrence continuity on annotation-only observations.
    pub(crate) fn syntax(
        base: Option<&GraphRead<'_>>, revision: &WorkspaceRevision, deltas: &[CstDelta], producer: ProducerSchema,
    ) -> Result<Self, Error> {
        Self::from_source(base, revision, deltas, producer, |config| {
            if let Some(read) = base {
                if read.selected_snapshot()?.roots.get(&RootKind::ProjectConfig) == Some(&config) {
                    if let Some(closure) = read.component(RootKind::Dependencies)?
                        .filter(|node| node.data() == revision.dependencies.0)
                    {
                        return Ok((closure, Vec::new()));
                    }
                }
            }
            Ok((Node::new(NodeKind::Dependency, revision.dependencies.0.to_vec(), Vec::new())?, Vec::new()))
        })
    }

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
        Self::from_source(base, revision, deltas, producer, |_| {
            let edges = dependency_roots.into_iter().enumerate().map(|(slot, to)|
                Ok(Edge { kind: EdgeKind::Contains, to, slot: u32::try_from(slot)
                    .map_err(|_| Error::Invalid("dependency index exceeds graph format"))? }))
                .collect::<Result<Vec<_>, Error>>()?;
            Ok((Node::new(NodeKind::Dependency, revision.dependencies.0.to_vec(), edges)?,
                dependency_nodes.into_iter().collect()))
        })
    }

    fn from_source(
        base: Option<&GraphRead<'_>>, revision: &WorkspaceRevision, deltas: &[CstDelta], producer: ProducerSchema,
        dependencies: impl FnOnce(NodeId) -> Result<(Node, Vec<Node>), Error>,
    ) -> Result<Self, Error> {
        if revision.grammar != producer.grammar || revision.lowering != producer.lowering {
            return Err(Error::Invalid("incompatible grammar or lowering producer"));
        }
        let configuration = Node::new(NodeKind::ProjectConfig, serde_json::to_vec(&Configuration {
            project_config: revision.project_config,
            profile: revision.profile,
            grammar: revision.grammar,
            lowering: revision.lowering,
        })?, Vec::new())?;
        let config = configuration.id()?;
        let event = RevisionEvent::from_producer_event(revision.event.0);
        let mut adjacent_epoch = None;
        let mut prior_event_source = None;
        let mut prior_event_annotations = None;
        if let Some(read) = base {
            let prior = read.selected_snapshot()?;
            if prior.event == event {
                // Parse and Prepare can publish different dependency edges for
                // the same observation. Its client-observed inputs cannot change.
                let observed = source_provenance(read)?.ok_or(Error::Invalid("revision event lacks source provenance"))?;
                if observed.effective_inputs != revision.executable_inputs {
                    return Err(Error::Invalid("one exact revision event cannot have two observed input identities"));
                }
                if prior.roots.get(&RootKind::ProjectConfig) != Some(&config) {
                    return Err(Error::Invalid("one exact revision event cannot have two compiler configurations"));
                }
                // Parse and Prepare may ground different edges. Those edges
                // enrich one observed dependency identity; they cannot replace it.
                let selected = read.component(RootKind::Dependencies)?
                    .ok_or(Error::Invalid("revision event lacks dependency inputs"))?;
                if selected.data() != revision.dependencies.0 {
                    return Err(Error::Invalid("one exact revision event cannot have two dependency input identities"));
                }
                adjacent_epoch = observed.file_epoch;
                prior_event_source = prior.roots.get(&RootKind::ExecutableSource).copied();
                prior_event_annotations = prior.roots.get(&RootKind::Annotations).copied();
            } else if Some(prior.event.wire()) == revision.previous_observation {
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
        if prior_event_annotations.is_some_and(|previous| previous != source.annotations) {
            return Err(Error::Invalid("one exact revision event cannot have two annotation roots"));
        }
        let mut nodes = source.nodes;
        nodes.push(configuration);

        let (dependencies, dependency_nodes) = dependencies(config)?;
        nodes.extend(dependency_nodes);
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

#[cfg(test)]
mod tests {
    use super::*;
    use wosy_protocol::source::FileStructure;
    use wosy_syntax::{CanonicalCstSnapshotElement as Element, CanonicalCstSnapshotNode, SyntaxKind};

    fn file(name: &str, note: &str) -> FileStructure {
        FileStructure::from_lowered(&CanonicalCstSnapshotNode {
            kind: SyntaxKind::Root, text: "".into(),
            children: vec![
                Element::Token { kind: SyntaxKind::Identifier, text: name.into() },
                Element::Token { kind: SyntaxKind::TypedComment, text: note.into() },
            ],
        }).unwrap()
    }

    fn revision(event: u8, prior: Option<u8>, config: u8) -> WorkspaceRevision {
        WorkspaceRevision {
            event: Identity([event; 32]), previous_observation: prior.map(|byte| Identity([byte; 32])),
            executable_inputs: Identity([event; 32]), git: None,
            project_config: Identity([config; 32]), dependencies: Identity([3; 32]),
            grammar: Identity([4; 32]), lowering: Identity([5; 32]), profile: Identity([6; 32]),
            target: None, parameter_overrides: BTreeMap::new(),
        }
    }

    async fn publish(
        store: &GraphStore, base: Option<SnapshotId>, next: WorkspaceRevision, deltas: Vec<CstDelta>,
    ) -> SnapshotId {
        let selected = match base { Some(base) => store.read(base).await.unwrap(), None => None };
        let schema = ProducerSchema { grammar: next.grammar, lowering: next.lowering };
        let publication = SourcePublication::prepare(selected.as_ref(), &next, &deltas, schema, [], []).unwrap();
        drop(selected);
        publication.publish(store).await.unwrap()
    }

    #[tokio::test]
    async fn mixed_plane_edits_preserve_sibling_roots_in_either_order_after_reopen() {
        let path = std::env::temp_dir().join(format!("wosy-mixed-planes-{}", std::process::id()));
        std::fs::create_dir(&path).unwrap();
        struct Remove(std::path::PathBuf);
        impl Drop for Remove { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }
        let _cleanup = Remove(path.clone());
        let store = GraphStore::open(&path, 1_048_576, 1_048_576).await.unwrap();
        let package = Identity([12; 32]);
        let parse = |name: &str, text: &str| {
            let id = wosy_syntax::SourceIdentity::new("fixture".into(), "main".into(), name.into(),
                blake3::hash(text.as_bytes()).to_hex().to_string());
            let parsed = wosy_syntax::parse(id, text.to_owned(), &["WHY".into()]);
            assert!(parsed.errors.is_empty());
            FileStructure::from_lowered(&parsed.canonical_cst().snapshot().root).unwrap()
        };
        let a = parse("a.w", "%%start\n#WHY: before\ni32 a = 7;\n%%end");
        let a1 = parse("a.w", "%%start\n#WHY: after\ni32 a = 7;\n%%end");
        let b = parse("b.w", "%%start\ni32 b = 9;\n%%end");
        let b1 = parse("b.w", "%%start\ni32 b = 8;\n%%end");
        assert_eq!(a.executable, a1.executable);
        assert_ne!(a.annotations, a1.annotations);
        assert_ne!(b.executable, b1.executable);
        assert_eq!(b.annotations, b1.annotations);
        let base = publish(&store, None, revision(1, None, 1), vec![
            a.delta(package, "a.w".into(), None).unwrap(), b.delta(package, "b.w".into(), None).unwrap(),
        ]).await;
        store.close().await.unwrap();
        drop(store);
        let store = GraphStore::open(&path, 1_048_576, 1_048_576).await.unwrap();
        let da = a1.delta(package, "a.w".into(), Some(&a)).unwrap();
        let db = b1.delta(package, "b.w".into(), Some(&b)).unwrap();
        let ab = publish(&store, Some(base), revision(2, Some(1), 1), vec![da.clone(), db.clone()]).await;
        let ba = publish(&store, Some(base), revision(2, Some(1), 1), vec![db, da]).await;
        assert_eq!(ab, ba);
        let fresh = publish(&store, None, revision(3, None, 1), vec![
            a1.delta(package, "a.w".into(), None).unwrap(), b1.delta(package, "b.w".into(), None).unwrap(),
        ]).await;
        let result = store.snapshot(ab).unwrap().unwrap();
        let fresh = store.snapshot(fresh).unwrap().unwrap();
        let initial = store.snapshot(base).unwrap().unwrap();
        for plane in [RootKind::ExecutableSource, RootKind::Annotations] {
            assert_eq!(result.roots[&plane], fresh.roots[&plane]);
            assert_ne!(result.roots[&plane], initial.roots[&plane]);
        }
        let read = store.read(ab).await.unwrap().unwrap();
        assert_eq!(read.selected_file_birth(package, "a.w").unwrap(), Some(initial.event));
        assert_eq!(read.selected_file_birth(package, "b.w").unwrap(), Some(result.event));
        drop(read);
        store.close().await.unwrap();
    }

    #[tokio::test]
    async fn file_lineage_survives_sibling_edits_not_deletion_or_a_gap() {
        let path = std::env::temp_dir().join(format!("wosy-file-lineage-{}", std::process::id()));
        std::fs::create_dir(&path).unwrap();
        struct Remove(std::path::PathBuf);
        impl Drop for Remove { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }
        let _cleanup = Remove(path.clone());
        let store = GraphStore::open(&path, 1_048_576, 1_048_576).await.unwrap();
        let package = Identity([12; 32]);
        let a = file("old", "comment");
        let b = file("unaffected", "comment");
        let a_modified = file("changed", "comment");
        let b_comment = file("unaffected", "new comment");
        let first = publish(&store, None, revision(19, None, 1), vec![
            a.delta(package, "a.w".into(), None).unwrap(),
            b.delta(package, "b.w".into(), None).unwrap(),
        ]).await;
        let second = publish(&store, Some(first), revision(20, Some(19), 2), vec![
            a_modified.delta(package, "a.w".into(), Some(&a)).unwrap(),
            b_comment.delta(package, "b.w".into(), Some(&b)).unwrap(),
        ]).await;
        let absent = publish(&store, Some(second), revision(21, Some(20), 2), vec![CstDelta {
            package, path: "a.w".into(), previous_file: Some(a_modified.executable), file: None,
            annotations: None, additions: vec![], reused: vec![],
        }]).await;
        let restored = publish(&store, Some(absent), revision(22, Some(21), 2), vec![
            a_modified.delta(package, "a.w".into(), None).unwrap(),
        ]).await;
        let gap = publish(&store, Some(restored), revision(23, Some(99), 2), vec![]).await;
        let after_gap = publish(&store, Some(gap), revision(24, Some(23), 2), vec![]).await;
        store.close().await.unwrap();
        drop(store);
        let store = GraphStore::open(&path, 1_048_576, 1_048_576).await.unwrap();
        for (snapshot, expected_a, expected_b) in [
            (first, Some(19), 19), (second, Some(20), 19), (absent, None, 19),
            (restored, Some(22), 19), (gap, Some(23), 23), (after_gap, Some(23), 23),
        ] {
            let read = store.read(snapshot).await.unwrap().unwrap();
            let token = |value| RevisionEvent::from_producer_event([value; 32]);
            assert_eq!(read.selected_file_birth(package, "a.w").unwrap(), expected_a.map(token));
            assert_eq!(read.selected_file_birth(package, "b.w").unwrap(), Some(token(expected_b)));
            assert!(read.selected_file_birth(package, "missing.w").unwrap().is_none());
        }
        store.close().await.unwrap();
    }
}
