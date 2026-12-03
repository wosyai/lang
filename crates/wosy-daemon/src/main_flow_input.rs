//! A read-only source handoff for the common MainFlowOnly grammar.
//! Dev6 does not own the canonical proof checker or any Check verdict.
use super::{source_proposal::same_cst, ConfiguredSourceView, Result, SourceStore};
use std::sync::Arc;
use wosy_project::TargetLayout;
use wosy_protocol::{BuildSourceSelection, CheckRootScope, Import, NodeId};
use wosy_syntax::SourceIdentity;

#[derive(Debug, Eq, PartialEq)]
pub enum MainFlowInputRefusal {
    SourceUnavailable,
    ProfileNotSelected,
    OutsideCommonScope,
    UnverifiedGrammar,
}

pub enum MainFlowInputPreparation {
    Ready(Arc<MainFlowSourceInput>),
    Refused(MainFlowInputRefusal),
}

/// Authored input only. The owner of a different parser must verify its own
/// canonical grammar and semantic shape before deriving typed declarations.
/// This type never contains foreign CST IDs, a proof, or a reusable verdict.
pub struct MainFlowSourceInput {
    selection: BuildSourceSelection,
    profile: String,
    layout: TargetLayout,
    categories: Vec<String>,
    identity: NodeId,
    authored: AuthoredInput,
    authored_policy: Option<(NodeId, NodeId)>,
    graph_parses: usize,
    dependency_roots: Option<Box<[usize]>>,
    primary_roots: Option<Box<[usize]>>,
    dependency_entries: Box<[usize]>,
}

enum AuthoredInput {
    Root { source: SourceIdentity, text: String, shape: NodeId },
    LocalGraph(Box<[MainFlowAuthoredModule]>),
}

/// Immutable authored graph in entry-first, ordered namespace traversal.
pub struct MainFlowAuthoredModule {
    source: SourceIdentity,
    text: Arc<str>,
    file: NodeId,
    edges: Box<[MainFlowAuthoredEdge]>,
    roles: NodeId,
    namespace_root: Option<wosy_project::PackageRelativePath>,
}

pub struct MainFlowAuthoredEdge {
    import: Import,
    target: usize,
}

impl MainFlowAuthoredModule {
    pub fn source(&self) -> &SourceIdentity { &self.source }
    pub fn text(&self) -> &str { &self.text }
    pub fn namespace_root(&self)->Option<&std::path::Path> {self.namespace_root.as_ref().map(|path|path.as_path())}
    pub fn role_stamp(&self) -> NodeId { self.roles }
    pub fn edges(&self) -> &[MainFlowAuthoredEdge] { &self.edges }
}

impl MainFlowAuthoredEdge {
    pub fn import(&self) -> &Import { &self.import }
    pub fn target(&self) -> usize { self.target }
}

impl MainFlowSourceInput {
    pub fn selection(&self) -> &BuildSourceSelection { &self.selection }
    pub fn profile(&self) -> &str { &self.profile }
    pub fn layout(&self) -> TargetLayout { self.layout }
    pub fn source(&self) -> &SourceIdentity {
        match &self.authored {
            AuthoredInput::Root { source, .. } => source,
            AuthoredInput::LocalGraph(modules) => &modules[0].source,
        }
    }
    pub fn text(&self) -> &str {
        match &self.authored {
            AuthoredInput::Root { text, .. } => text,
            AuthoredInput::LocalGraph(modules) => &modules[0].text,
        }
    }
    pub fn modules(&self) -> Option<&[MainFlowAuthoredModule]> {
        match &self.authored {
            AuthoredInput::Root { .. } => None,
            AuthoredInput::LocalGraph(modules) => Some(modules),
        }
    }
    /// Number of actual parser calls that produced a newly allocated graph
    /// packet. Reusing the whole packet preserves this receipt, not the work.
    #[doc(hidden)]
    pub fn graph_preparation_parses(&self) -> usize { self.graph_parses }
    pub fn primary_roots(&self) -> Option<&[usize]> { self.primary_roots.as_deref() }
    pub fn dependency_roots(&self) -> Option<&[usize]> { self.dependency_roots.as_deref() }
    pub fn dependency_entries(&self)->&[usize] {&self.dependency_entries}
    pub fn categories(&self) -> &[String] { &self.categories }
    /// Grammar stamp for the root-only contract. For local graphs this
    /// returns the authenticated aggregate root, not an entry grammar stamp.
    pub fn shape(&self) -> NodeId {
        match self.authored {
            AuthoredInput::Root { shape, .. } => shape,
            AuthoredInput::LocalGraph(_) => self.selection.root,
        }
    }
    pub fn identity(&self) -> NodeId { self.identity }
}

impl SourceStore {
    /// Prepare a narrow, exact root-only authored input. This deliberately
    /// does not use Build-analysis admission, its diagnostics, or its keys.
    /// A previously owned packet is reusable only as source preparation.
    #[doc(hidden)]
    pub fn prepare_common_main_flow_source(
        &self, selected: &BuildSourceSelection, profile: &str, prior: Option<&Arc<MainFlowSourceInput>>,
    ) -> Result<MainFlowInputPreparation> {
        self.prepare_main_flow_source(selected, profile, prior, false, false, CheckRootScope::MainFlow)
    }

    #[doc(hidden)]
    pub fn prepare_dependency_check_source(
        &self, selected: &BuildSourceSelection, profile: &str,
    ) -> Result<MainFlowInputPreparation> {
        self.prepare_main_flow_source(selected, profile, None, true, true, CheckRootScope::Dependencies)
    }

    pub(super) fn prepare_main_flow_source(
        &self, selected: &BuildSourceSelection, profile: &str, prior: Option<&Arc<MainFlowSourceInput>>,
        allow_local_graph: bool,
        allow_locked_git_graph:bool,
        scope:CheckRootScope,
    ) -> Result<MainFlowInputPreparation> {
        use MainFlowInputPreparation::{Ready, Refused};
        use MainFlowInputRefusal::*;
        let Some(view) = self.snapshot(selected.root)? else { return Ok(Refused(SourceUnavailable)); };
        let ConfiguredSourceView { source: view, config } = view.configured()?;
        let entry = config.namespaces.get(&config.entry.package).ok_or("missing selected entry namespace")?;
        if entry.git.is_some() || entry.project != selected.project || config.target != selected.target {
            return Ok(Refused(SourceUnavailable));
        }
        if config.parser.schema.0 != *wosy_syntax::base_cst_schema() { return Ok(Refused(UnverifiedGrammar)); }
        let Some(artifact) = config.profiles.get(profile) else { return Ok(Refused(ProfileNotSelected)); };
        if !config.matches_check_scope(scope) {
            return Ok(Refused(OutsideCommonScope));
        }
        let primary = super::validated_check_roots(&config, true)?;
        let dependencies = super::validated_check_roots(&config, false)?;
        let graph = scope.primary() || view.files.len() != 1 || !view.module_edges.get(&config.entry).is_some_and(Vec::is_empty);
        if artifact.exports.is_some() || (graph && (!allow_local_graph || (!allow_locked_git_graph && config.namespaces.values().any(|n| n.git.is_some())))) {
            return Ok(Refused(OutsideCommonScope));
        }
        let layout = artifact.target_layout()?;
        if let Some(prior) = prior.filter(|prior| &prior.selection == selected && prior.profile == profile && prior.modules().is_some() == graph) {
            return Ok(Ready(Arc::clone(prior)));
        }
        if graph {
            use std::collections::BTreeMap;
            let by_node = view.modules.iter().map(|(key, id)| (*id, key)).collect::<BTreeMap<_,_>>();
            let resolve = |roster:&[wosy_protocol::FileKey]| roster.iter().map(|key| view.modules.get(key).copied()
                .ok_or("missing dependency Check root module")).collect::<std::result::Result<Vec<_>, _>>();
            let primary = resolve(primary)?;
            let roots = resolve(dependencies)?;
            let mut pending = primary.iter().chain(&roots).rev().copied().collect::<Vec<_>>();
            pending.push(*view.modules.get(&config.entry).ok_or("missing entry module")?);
            let mut ordinals = BTreeMap::new();
            let mut ordered = Vec::new();
            while let Some(id) = pending.pop() {
                if ordinals.contains_key(&id) { continue; }
                let key = *by_node.get(&id).ok_or("unselected module")?;
                let edges = view.module_edges.get(key).ok_or("unselected module edges")?;
                ordinals.insert(id, ordered.len());
                ordered.push(key);
                pending.extend(edges.iter().rev());
            }
            if ordered.len() != view.files.len() { return Ok(Refused(UnverifiedGrammar)); }
            let policy = (config.inputs, config.parser.id());
            let previously_verified = prior
                .filter(|p| p.authored_policy == Some(policy)
                    && p.selection.project == selected.project && p.selection.target == selected.target)
                .and_then(|p| p.modules())
                .into_iter().flatten().map(|m| (m.file, m)).collect::<BTreeMap<_, _>>();
            let mut graph_parses = 0;
            let mut modules = Vec::<MainFlowAuthoredModule>::with_capacity(ordered.len());
            for key in ordered {
                let file = view.files[key].file;
                // The admitted file digest binds authored roles, annotations,
                // source identity, revision and parser policy. Reuse only
                // that per-file receipt; all edges come from the new root.
                let (source, text, stamp) = if let Some(saved) = previously_verified.get(&file) {
                    (saved.source.clone(), Arc::clone(&saved.text), saved.roles)
                } else {
                    let authored = view.authored(key)?;
                    let text = authored.cst.root.text().to_string();
                    graph_parses += 1;
                    let fresh = wosy_syntax::parse_with_snapshot(authored.cst.source.clone(), text, &config.parser.categories);
                    let parsed = fresh.result();
                    let roles = same_cst(&authored.cst.root, &parsed.canonical_root.root);
                    if !parsed.is_valid() || parsed.comments != authored.comments || roles.is_none()
                        || blake3::hash(parsed.text.as_bytes()).to_hex().as_str() != authored.cst.source.revision
                    {
                        return Ok(Refused(UnverifiedGrammar));
                    }
                    // This authored packet has no client ComptimeResultRoot.
                    if roles == Some(true) { return Ok(Refused(OutsideCommonScope)); }
                    let Some(stamp) = wosy_syntax::local_main_flow_role_stamp(&parsed.canonical_root.root, &parsed.text)
                    else { return Ok(Refused(OutsideCommonScope)); };
                    (authored.cst.source, Arc::<str>::from(fresh.into_result().text), NodeId(stamp))
                };
                let imports = &view.files[key].metadata.imports;
                let dependencies = &view.module_edges[key];
                if imports.len() != dependencies.len() { return Ok(Refused(UnverifiedGrammar)); }
                let edges = imports.iter().zip(dependencies).map(|(import, id)| {
                    ordinals.get(id).map(|&target| MainFlowAuthoredEdge { import: import.clone(), target })
                        .ok_or("dependency outside selected graph")
                }).collect::<std::result::Result<Box<[_]>,_>>()?;
                let namespace=config.namespaces.get(&key.package).ok_or("authored Check namespace missing")?;
                if namespace.project!=source.project {return Ok(Refused(UnverifiedGrammar));}
                modules.push(MainFlowAuthoredModule { source, text, file, edges, roles: stamp, namespace_root:namespace.source_root.clone() });
            }
            // The retained root already binds all authored bytes, ordered
            // imports, config and parser policy. Separate this key domain from
            // the root-only grammar and bind layout/profile explicitly.
            let mut identity = blake3::Hasher::new_derive_key("Wosy selected local MainFlow graph v1");
            identity.update(wosy_syntax::LOCAL_MAIN_FLOW_ROLES.as_bytes()).update(&selected.root.0).update(&config.parser.id().0)
                .update(&layout.pointer_size.to_be_bytes()).update(&layout.pointer_alignment.to_be_bytes())
                .update(profile.as_bytes());
            return Ok(Ready(Arc::new(MainFlowSourceInput {
                selection: selected.clone(), profile: profile.to_owned(), layout,
                categories: config.parser.categories, identity: NodeId(*identity.finalize().as_bytes()),
                authored: AuthoredInput::LocalGraph(modules.into_boxed_slice()),
                authored_policy: Some(policy), graph_parses,
                primary_roots: config.package_check_roots.as_ref().map(|_| primary.iter().map(|root| ordinals[root]).collect()),
                dependency_entries: config.dependency_check_entries.values().map(|key|
                    view.modules.get(key).and_then(|id|ordinals.get(id)).copied()
                        .ok_or("missing authenticated dependency target entry"))
                    .collect::<std::result::Result<Box<[_]>,_>>()?,
                dependency_roots: config.dependency_check_roots.as_ref().map(|_| roots.iter()
                    .map(|root| ordinals[root]).collect()),
            })));
        }
        let authored = view.authored(&config.entry)?;
        let text = authored.cst.root.text().to_string();
        let fresh = wosy_syntax::parse_with_snapshot(
            authored.cst.source.clone(), text, &config.parser.categories,
        );
        let parsed = fresh.result();
        if !parsed.is_valid() || parsed.comments != authored.comments
            || !matches!(same_cst(&authored.cst.root, &parsed.canonical_root.root), Some(_))
        {
            return Ok(Refused(UnverifiedGrammar));
        }
        let Some(shape) = wosy_syntax::main_flow_semantic_shape(&fresh).map(NodeId) else { return Ok(Refused(OutsideCommonScope)); };
        let mut identity = blake3::Hasher::new_derive_key("Wosy common MainFlowOnly authored input v1");
        identity.update(&selected.root.0).update(&config.parser.id().0).update(&shape.0)
            .update(&layout.pointer_size.to_be_bytes()).update(&layout.pointer_alignment.to_be_bytes())
            .update(profile.as_bytes());
        Ok(Ready(Arc::new(MainFlowSourceInput {
            selection: selected.clone(), profile: profile.to_owned(), layout,
            categories: config.parser.categories, identity: NodeId(*identity.finalize().as_bytes()),
            authored: AuthoredInput::Root { source: authored.cst.source, text: fresh.into_result().text, shape },
            authored_policy: None, graph_parses: 0, dependency_roots: None, primary_roots: None, dependency_entries: Box::new([]),
        })))
    }
}
