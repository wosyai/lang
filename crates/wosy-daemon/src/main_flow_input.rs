//! A read-only source handoff for the common MainFlowOnly grammar.
//! Dev6 does not own the canonical proof checker or any Check verdict.
use super::{source_proposal::same_cst, ConfiguredSourceView, Result, SourceStore};
use std::sync::Arc;
use wosy_project::TargetLayout;
use wosy_protocol::{BuildSourceSelection, Import, NodeId};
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
    checkpoint_support: [NodeId; 3],
    authored: AuthoredInput,
    authored_policy: Option<(NodeId, NodeId)>,
    graph_parses: usize,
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
    checkpoint_module: NodeId,
    edges: Box<[MainFlowAuthoredEdge]>,
    roles: NodeId,
}

pub struct MainFlowAuthoredEdge {
    import: Import,
    target: usize,
}

impl MainFlowAuthoredModule {
    pub fn source(&self) -> &SourceIdentity { &self.source }
    pub fn text(&self) -> &str { &self.text }
    pub fn role_stamp(&self) -> NodeId { self.roles }
    pub(super) fn checkpoint_module(&self) -> NodeId { self.checkpoint_module }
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
    /// Project the already acknowledged authored graph onto the local Check
    /// provider schema. Single-file ungraphed packets are not this contract.
    pub fn provider_input(
        &self,
        binding: wosy_protocol::main_flow_check::MainFlowCheckBinding,
        checkpoint_key: [u8; 32],
        previous: Option<Vec<u8>>,
    ) -> Option<wosy_protocol::main_flow_check::MainFlowProviderInput> {
        use wosy_protocol::main_flow_check::{MainFlowProviderEdge, MainFlowProviderInput, MainFlowProviderModule};
        if binding.input != self.identity() || binding.root != self.selection().root {
            return None;
        }
        let modules = self.modules()?.iter().map(|module| Some(MainFlowProviderModule {
            source: module.source().clone(),
            text: module.text().to_owned(),
            roles: module.role_stamp(),
            edges: module.edges().iter().map(|edge| {
                let import = edge.import();
                Some(MainFlowProviderEdge {
                    origin: import.origin.clone(),
                    path: import.path.as_path().to_str()?.to_owned(),
                    binding: import.binding.clone(),
                    span: wosy_syntax::ByteSpan::new(import.span.start, import.span.end),
                    target: edge.target(),
                })
            }).collect::<Option<_>>()?,
        })).collect::<Option<_>>()?;
        Some(MainFlowProviderInput {
            binding,
            profile: self.profile().to_owned(),
            layout: self.layout(),
            categories: self.categories().to_vec(),
            checkpoint_key,
            previous,
            modules,
        })
    }

    /// Number of actual parser calls that produced a newly allocated graph
    /// packet. Reusing the whole packet preserves this receipt, not the work.
    #[doc(hidden)]
    pub fn graph_preparation_parses(&self) -> usize { self.graph_parses }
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

    // Exact config, executable and dependency projections, in canonical
    // source-root order. The annotation projection is intentionally absent:
    // only a provider that can relocate evidence may opt into this support.
    pub(super) fn checkpoint_support(&self) -> [NodeId; 3] { self.checkpoint_support }
}

impl SourceStore {
    /// Prepare a narrow, exact root-only authored input. This deliberately
    /// does not use Build-analysis admission, its diagnostics, or its keys.
    /// A previously owned packet is reusable only as source preparation.
    #[doc(hidden)]
    pub fn prepare_common_main_flow_source(
        &self, selected: &BuildSourceSelection, profile: &str, prior: Option<&Arc<MainFlowSourceInput>>,
    ) -> Result<MainFlowInputPreparation> {
        self.prepare_main_flow_source(selected, profile, prior, false)
    }

    pub(super) fn prepare_main_flow_source(
        &self, selected: &BuildSourceSelection, profile: &str, prior: Option<&Arc<MainFlowSourceInput>>,
        allow_local_graph: bool,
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
        let has_imports = view.files.len() != 1 || !view.module_edges.get(&config.entry).is_some_and(Vec::is_empty);
        // The exact authored provider consumes the same verified graph packet
        // for a local program with one module as it does for one with imports.
        // Do not drive that provider through the older root-only subset.
        let graph = allow_local_graph;
        if artifact.exports.is_some() || (has_imports && !allow_local_graph)
            || (graph && config.namespaces.values().any(|n| n.git.is_some())) {
            return Ok(Refused(OutsideCommonScope));
        }
        let layout = artifact.target_layout()?;
        let checkpoint_support = [view.config, view.executable, view.dependencies];
        if let Some(prior) = prior.filter(|prior| &prior.selection == selected && prior.profile == profile && prior.modules().is_some() == graph) {
            return Ok(Ready(Arc::clone(prior)));
        }
        if graph {
            use std::collections::BTreeMap;
            let by_node = view.modules.iter().map(|(key, id)| (*id, key)).collect::<BTreeMap<_,_>>();
            let mut pending = vec![*view.modules.get(&config.entry).ok_or("missing entry module")?];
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
                modules.push(MainFlowAuthoredModule {
                    source, text, file, edges, roles: stamp,
                    checkpoint_module: *view.modules.get(key).ok_or("unselected checkpoint module")?,
                });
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
                checkpoint_support,
                authored: AuthoredInput::LocalGraph(modules.into_boxed_slice()),
                authored_policy: Some(policy), graph_parses,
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
                checkpoint_support,
            authored: AuthoredInput::Root { source: authored.cst.source, text: fresh.into_result().text, shape },
            authored_policy: None, graph_parses: 0,
        })))
    }
}
