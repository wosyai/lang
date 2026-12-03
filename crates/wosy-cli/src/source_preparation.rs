//! Prepare base source for the incremental store. Build and Check do not use
//! this primitive yet. The resolver and parser are the ordinary compiler paths.
use wosy_protocol::CheckRootScope;
use crate::{artifact_inputs::{project_configuration_identity, ObservedBuilderBasis}, project_sources::{self, LiveSourceReader}};
use rowan::{NodeOrToken, WalkEvent};
use std::collections::BTreeMap;
use std::path::Path;
use wosy_project::{
    packages::{observe_comptime_watches, ComptimeWatchLimits, WatchedComptimeFile},
    ObservedClosedComptimeProfile, ProjectConfiguration, ProjectContext, SourceGraph,
};
use wosy_compiler::{
    derive_closed_comptime_fragment, derive_forwarded_pair_startup_comptime_plan,
    derive_pair_startup_call_graph_comptime_plan, ClosedComptimeFragment, ClosedComptimeRejection,
    ForwardedPairStartupComptimePlan, PairStartupCallGraphComptimePlan, ScalarTargetLayout,
};
use wosy_protocol::{
    imports_from_cst, Delta, FileEntry, FileKey, FileMetadata, InstalledGitSelection, Kind,
    Namespace, NodeId, ParserPolicy, SourceConfig,
};
use wosy_syntax::{ComptimeCst, CstNode, FreshParseResult, SourceSpan, SyntaxKind};

mod comptime_inputs;
mod wasip1_inputs;
pub use wasip1_inputs::{
    prepare_wasip1_comptime_inputs, ComptimeInputsFreshness, PreparedWasip1ComptimeInputs,
    Wasip1ComptimeInputSelection,
};
use wasip1_inputs::Wasip1InputsBasis;
pub use comptime_inputs::{
    ClosedComptimeInputFacts, ClosedComptimeInputSelection, ForwardedPairComptimeInputFacts,
    ForwardedPairComptimeInputSelection, PairCallGraphComptimeInputFacts, StartupComptimeInputSelection,
};

pub type Files = BTreeMap<FileKey, FileEntry>;

/// The same exact configuration input identity on fresh observation and
/// on the selected, dependency-free pending input cut.
pub(crate) fn source_configuration_inputs(
    manifest: &str, packages: &BTreeMap<String, wosy_project::ResolvedPackage>,
) -> Result<NodeId, String> {
    wosy_project::packages::compiler_source_configuration_identity(manifest, packages).map(NodeId)
}

pub struct PreparedSources {
    pub root: NodeId,
    pub delta: Delta,
    pub parsed: usize,
    pub reused: usize,
}

fn pack_cst(tree: &CstNode, delta: &mut Delta) -> (NodeId, NodeId) {
    // Postorder without recursion or copying the text of every ancestor.
    let mut stack: Vec<(Vec<NodeId>, Vec<NodeId>)> = Vec::new();
    for event in tree.preorder_with_tokens() {
        match event {
            WalkEvent::Enter(NodeOrToken::Node(_)) => stack.push((Vec::new(), Vec::new())),
            WalkEvent::Enter(NodeOrToken::Token(token)) => {
                let mut data = (token.kind() as u16).to_be_bytes().to_vec();
                data.extend_from_slice(token.text().as_bytes());
                let id = delta.add(Kind::Token, data, vec![]);
                let pair = stack.last_mut().expect("token inside Rowan node");
                pair.0.push(id);
                if token.kind() != SyntaxKind::TypedComment {
                    pair.1.push(id);
                }
            }
            WalkEvent::Leave(NodeOrToken::Node(node)) => {
                let (children, exec) = stack.pop().expect("balanced Rowan tree");
                let data = (node.kind() as u16).to_be_bytes();
                let same = children == exec;
                let authored = delta.add(Kind::Syntax, data.to_vec(), children);
                let executable = if same { authored } else { delta.add(Kind::Syntax, data.to_vec(), exec) };
                if let Some(pair) = stack.last_mut() {
                    pair.0.push(authored);
                    pair.1.push(executable);
                } else {
                    return (authored, executable);
                }
            }
            WalkEvent::Leave(NodeOrToken::Token(_)) => {}
        }
    }
    unreachable!("Rowan root has an exit")
}

fn json(value: &impl serde::Serialize) -> Vec<u8> {
    serde_json::to_vec(value).expect("source record serialization")
}

fn parse_file(
    metadata: FileMetadata,
    text: String,
    categories: &[String],
    delta: &mut Delta,
    singleton: bool,
    observe: impl FnOnce(&FreshParseResult) -> Result<(), String>,
) -> Result<(FileEntry, FreshParseResult), String> {
    let path = metadata.source.path.as_path().to_str().ok_or("source path is not UTF-8")?;
    let source = wosy_syntax::SourceIdentity::new(
        metadata.source.project.clone(),
        metadata.source.package.clone(),
        path.to_owned(),
        metadata.revision.hex(),
    );
    let (fresh, diagnostics) = wosy_compiler::parse_source_with_snapshot(source, text, categories);
    let result = fresh.result();
    if !diagnostics.is_empty() {
        return Err(format!("{}:{}: {diagnostics:?}", result.source.package, result.source.path));
    }
    let imports = if singleton {
        let imports = imports_from_cst(&result.canonical_cst().root)?;
        if !imports.is_empty() { return Err("forwarded comptime input requires the selected singleton entry".into()); }
        Some(imports)
    } else { None };
    observe(&fresh)?;
    let imports = match imports {
        Some(checked) => checked,
        None => imports_from_cst(&result.canonical_cst().root)?,
    };
    let metadata = FileMetadata { imports, ..metadata };
    let (authored, executable) = pack_cst(&result.canonical_cst().root, delta);
    let annotation = delta.add(Kind::Annotations, json(&result.comments), vec![]);
    let file = delta.add(Kind::File, json(&metadata), vec![authored, executable, annotation]);
    Ok((FileEntry { metadata, file, authored, executable, annotation }, fresh))
}

/// The compiler's resolved module graph has already established reachability,
/// aliases, and cycle diagnostics. Derive module identities in dependency order,
/// reusing shared subgraphs on diamonds.
fn module_roots(graph: &SourceGraph, leaves: &[NodeId], delta: &mut Delta) -> Vec<NodeId> {
    let mut roots = vec![None; graph.nodes.len()];
    for root in 0..graph.nodes.len() {
        if roots[root].is_some() { continue; }
        let mut stack = vec![(root, 0usize)];
        while let Some((id, next)) = stack.last_mut() {
            let edges = &graph.nodes[*id].namespace_edges;
            if let Some(edge) = edges.get(*next) {
                *next += 1;
                if roots[edge.target.0].is_none() {
                    stack.push((edge.target.0, 0));
                }
            } else {
                let children = std::iter::once(leaves[*id])
                    .chain(edges.iter().map(|e| roots[e.target.0].expect("dependency visited")))
                    .collect();
                roots[*id] = Some(delta.add(Kind::Module, vec![], children));
                stack.pop();
            }
        }
    }
    roots.into_iter().map(|id| id.expect("reachable module")).collect()
}

pub fn prepare(root: &Path, target: Option<&str>, base: Option<&Files>) -> Result<PreparedSources, String> {
    Ok(prepare_with_files(root, target, base)?.0)
}

/// Watches are client inputs for one exact selected authored occurrence.
/// They do not alter SourcePreparation, publish a result, or grant mounts.
#[derive(Debug, Eq, PartialEq)]
pub struct PreparedComptimeWatches {
    pub target: String,
    pub profile: String,
    pub id: String,
    pub site: SourceSpan,
    pub files: Vec<WatchedComptimeFile>,
}

struct WatchSelection<'a> {
    profile: &'a str,
    /// None selects the consumer's own ordinary singleton entry.
    owner: Option<&'a str>,
    id: &'a str,
    limits: ComptimeWatchLimits,
    site: Option<(SourceSpan, FileKey)>,
    input: Option<ComptimeInputCapture>,
}

#[derive(Clone, Copy)]
enum ComptimeInputKind { Closed, Forwarded, Graph }

impl ComptimeInputKind {
    fn name(self) -> &'static str {
        match self { Self::Closed => "closed", Self::Forwarded => "forwarded", Self::Graph => "startup graph" }
    }
}

struct ComptimeInputCapture {
    kind: ComptimeInputKind,
    layout: ScalarTargetLayout,
    ir_limit: usize,
    selected_profile: Option<ObservedClosedComptimeProfile>,
    observed: Option<ObservedComptimePlan>,
}

enum ObservedComptimePlan {
    Closed(ClosedComptimeFragment),
    Forwarded(ForwardedPairStartupComptimePlan),
    Graph(PairStartupCallGraphComptimePlan),
}

impl ObservedComptimePlan {
    fn site(&self) -> Option<&SourceSpan> {
        match self {
            Self::Closed(fragment) => Some(fragment.site()),
            Self::Forwarded(plan) => plan.calls().first().map(|call| call.facts().site()),
            Self::Graph(plan) => Some(plan.evidence().site()),
        }
    }
}

impl WatchSelection<'_> {
    fn observe(&mut self, fresh: &FreshParseResult, file: &FileKey, consumer: &str) -> Result<(), String> {
        let parsed = fresh.result();
        if parsed.source.package != self.owner.unwrap_or(consumer) { return Ok(()); }
        if let Some(input) = &mut self.input {
            let derived = match input.kind {
                ComptimeInputKind::Closed => {
                    let profile = input.selected_profile.as_ref().expect("observed selected profile");
                    derive_closed_comptime_fragment(fresh, self.id, input.layout, |name| {
                        profile.parameters().get(name).copied().map(crate::comptime_fragment::compiler_parameter)
                    }).map(ObservedComptimePlan::Closed)
                }
                ComptimeInputKind::Forwarded => derive_forwarded_pair_startup_comptime_plan(fresh, self.id, input.layout)
                    .map(ObservedComptimePlan::Forwarded),
                ComptimeInputKind::Graph => derive_pair_startup_call_graph_comptime_plan(fresh, self.id, input.layout)
                    .map(ObservedComptimePlan::Graph),
            };
            return match derived {
                Ok(plan) if self.site.is_none() => {
                    let site = plan.site().ok_or("comptime plan has no observed authored site")?;
                    self.site = Some((site.clone(), file.clone()));
                    input.observed = Some(plan);
                    Ok(())
                }
                Ok(_) => Err("comptime watch id is repeated in the reachable owning package".into()),
                Err(ClosedComptimeRejection::SiteNotFound) => Ok(()),
                Err(error) => Err(format!("{} comptime input was not prepared: {error:?}", input.kind.name())),
            };
        }
        for occurrence in parsed.root.descendants().filter_map(|node| ComptimeCst::from_node(&node)) {
            if occurrence.id.text() != self.id { continue; }
            if self.site.is_some() {
                return Err("comptime watch id is repeated in the reachable owning package".into());
            }
            self.site = Some((SourceSpan::new(parsed.source.clone(), occurrence.span), file.clone()));
        }
        Ok(())
    }
}

enum ComptimeAttachment {
    Watches(PreparedComptimeWatches),
    Closed(ClosedComptimeInputFacts),
    Forwarded(ForwardedPairComptimeInputFacts),
    Graph(PairCallGraphComptimeInputFacts),
    Wasip1(Wasip1InputsBasis),
}

/// Reuse the ordinary resolver and its actual fresh authored CST; no
/// duplicate parser, cache, evaluator launch or claim of specialization.
pub fn prepare_comptime_watches(
    root: &Path, target: &str, profile: &str, owner: &str, id: &str, limits: ComptimeWatchLimits,
) -> Result<(PreparedSources, PreparedComptimeWatches), String> {
    let selected = WatchSelection { profile, owner: Some(owner), id, limits, site: None, input: None };
    match prepare_from_observation(root, Some(target), None, None, None, Some(selected), None, CheckRootScope::MainFlow) {
        Ok((prepared, _, _, Some(ComptimeAttachment::Watches(watches)))) => Ok((prepared, watches)),
        Ok(_) => unreachable!("successful selection produces watch observation"),
        Err(ObservationError::Source(error)) => Err(error),
        Err(ObservationError::LiveRead(_) | ObservationError::Changed) =>
            unreachable!("watch observation takes the fresh source path"),
    }
}

/// Observe one closed candidate and its selected source/configuration in the
/// same authored graph assembly. No result, tool execution, reuse key, or
/// proof that this candidate is reached during compile-time control flow.
pub fn prepare_closed_comptime_input_facts(
    root: &Path, scope: ClosedComptimeInputSelection<'_>,
) -> Result<(PreparedSources, ClosedComptimeInputFacts), String> {
    let selected = WatchSelection {
        profile: scope.profile, owner: Some(scope.owner), id: scope.id, limits: scope.watch_limits, site: None,
        input: Some(ComptimeInputCapture {
            kind: ComptimeInputKind::Closed, layout: scope.evaluator_layout, ir_limit: scope.max_ir_bytes,
            selected_profile: None, observed: None,
        }),
    };
    match prepare_from_observation(root, Some(scope.target), None, None, None, Some(selected), None, CheckRootScope::MainFlow) {
        Ok((prepared, _, _, Some(ComptimeAttachment::Closed(facts)))) => Ok((prepared, facts)),
        Ok(_) => unreachable!("successful attachment produces closed input facts"),
        Err(ObservationError::Source(error)) => Err(error),
        Err(ObservationError::LiveRead(_) | ObservationError::Changed) =>
            unreachable!("closed comptime observation takes the fresh source path"),
    }
}

/// Capture the actual consumer's one-hop startup evidence, configured
/// evaluator declarations and owning watches during ordinary source assembly.
/// No result storage, execution or cache key is produced.
pub fn prepare_forwarded_pair_comptime_input_facts(
    root: &Path, scope: ForwardedPairComptimeInputSelection<'_>,
) -> Result<(PreparedSources, ForwardedPairComptimeInputFacts), String> {
    match prepare_startup_comptime_inputs(root, scope, ComptimeInputKind::Forwarded)? {
        (prepared, ComptimeAttachment::Forwarded(facts)) => Ok((prepared, facts)),
        _ => unreachable!("successful forwarding selection produces an input observation"),
    }
}

/// Capture the compiler's bounded startup graph with the current consumer
/// source and selected profile/watch observations. An all-bypass graph
/// still observes its own authored site and has no evaluator egress.
/// No tool execution, result storage, or public command is involved.
pub fn prepare_pair_call_graph_comptime_input_facts(
    root: &Path, scope: StartupComptimeInputSelection<'_>,
) -> Result<(PreparedSources, PairCallGraphComptimeInputFacts), String> {
    match prepare_startup_comptime_inputs(root, scope, ComptimeInputKind::Graph)? {
        (prepared, ComptimeAttachment::Graph(facts)) => Ok((prepared, facts)),
        _ => unreachable!("successful startup graph produces an input observation"),
    }
}

fn prepare_startup_comptime_inputs(
    root: &Path, scope: StartupComptimeInputSelection<'_>, kind: ComptimeInputKind,
) -> Result<(PreparedSources, ComptimeAttachment), String> {
    if !cfg!(target_os = "linux") {
        return Err(format!("{} comptime input observation requires Linux regular source and watch reads", kind.name()));
    }
    let selected = WatchSelection {
        profile: scope.profile, owner: None, id: scope.id, limits: scope.watch_limits, site: None,
        input: Some(ComptimeInputCapture {
            kind, layout: scope.evaluator_layout, ir_limit: scope.max_ir_bytes, selected_profile: None, observed: None,
        }),
    };
    match prepare_from_observation(root, Some(scope.target), None, None, None, Some(selected), None, CheckRootScope::MainFlow) {
        Ok((prepared, _, _, Some(facts))) => Ok((prepared, facts)),
        Ok(_) => unreachable!("successful startup observation produces input facts"),
        Err(ObservationError::Source(error)) => Err(error),
        Err(ObservationError::LiveRead(_) | ObservationError::Changed) =>
            unreachable!("startup comptime observation takes the fresh source path"),
    }
}

pub(crate) fn prepare_with_files(
    root: &Path, target: Option<&str>, base: Option<&Files>,
) -> Result<(PreparedSources, Files), String> {
    prepare_with_scope(root, target, base, CheckRootScope::MainFlow)
}

pub(crate) fn prepare_with_scope(
    root: &Path, target: Option<&str>, base: Option<&Files>, scope: CheckRootScope,
) -> Result<(PreparedSources, Files), String> {
    match prepare_from_observation(root, target, base, None, None, None, None, scope) {
        Ok((prepared, files, _, _)) => Ok((prepared, files)),
        Err(ObservationError::Source(error)) => Err(error),
        Err(ObservationError::LiveRead(_)) => unreachable!("fresh preparation uses the ordinary reader"),
        Err(ObservationError::Changed) => unreachable!("preparation accepts fresh ordinary source"),
    }
}

/// Use the ordinary locator and canonical source-root constructor. A
/// different/missing authored revision ends the probe without parsing it.
pub(crate) struct LiveSourceVerification {
    pub builder: Option<ObservedBuilderBasis>,
}

pub(crate) fn verify_live_source(
    root: &Path, target: &str, base: &Files, selected: NodeId, reader: LiveSourceReader,
    observe_builder: bool,
) -> Result<Option<LiveSourceVerification>, Box<dyn std::error::Error + Send + Sync>> {
    verify_live_source_with_scope(root, target, base, selected, reader, observe_builder, CheckRootScope::MainFlow)
}

pub(crate) fn verify_live_source_with_scope(
    root: &Path, target: &str, base: &Files, selected: NodeId, reader: LiveSourceReader,
    observe_builder: bool, scope: CheckRootScope,
) -> Result<Option<LiveSourceVerification>, Box<dyn std::error::Error + Send + Sync>> {
    match prepare_from_observation(root, Some(target), Some(base), Some(reader), observe_builder.then_some(selected), None, None, scope) {
        Ok((observed, _, builder, _)) if observed.root == selected => Ok(Some(LiveSourceVerification { builder })),
        Ok(_) | Err(ObservationError::Changed) => Ok(None),
        Err(ObservationError::Source(error)) => Err(error.into()),
        Err(ObservationError::LiveRead(error)) => Err(error.into()),
    }
}

enum ObservationError {
    Changed,
    Source(String),
    LiveRead(std::io::Error),
}

impl From<String> for ObservationError {
    fn from(error: String) -> Self { Self::Source(error) }
}

impl From<&str> for ObservationError {
    fn from(error: &str) -> Self { Self::Source(error.into()) }
}

fn prepare_from_observation(
    root: &Path, target: Option<&str>, base: Option<&Files>, mut live: Option<LiveSourceReader>,
    builder_source: Option<NodeId>, mut watch: Option<WatchSelection<'_>>,
    wasip1: Option<Wasip1ComptimeInputSelection<'_>>, scope: CheckRootScope,
) -> Result<(PreparedSources, Files, Option<ObservedBuilderBasis>, Option<ComptimeAttachment>), ObservationError> {
    let check_time = |live: &Option<LiveSourceReader>| {
        live.as_ref().map_or(Ok(()), LiveSourceReader::check_time).map_err(ObservationError::LiveRead)
    };
    check_time(&live)?;
    let project = root.canonicalize().map_err(|e| e.to_string())?;
    check_time(&live)?;
    let configuration = ProjectConfiguration::load_with_manifest(&project);
    check_time(&live)?;
    let (cfg, manifest) = configuration?;
    let target = cfg.resolve_target(target)?;
    let ctx = ProjectContext::from_manifest(&project, &target, manifest.as_table())?;
    if let Some(watch) = &mut watch {
        cfg.artifact_profile(&target, watch.profile)?;
        let owner = watch.owner.unwrap_or(&ctx.package);
        if owner != ctx.package && !cfg.resolved_packages.contains_key(owner) {
            return Err("comptime watch owner is not in the resolved project".into());
        }
        if let Some(input) = &mut watch.input {
            input.selected_profile = Some(ObservedClosedComptimeProfile::observe_input_declarations(
                &cfg, &manifest, &target, watch.profile,
            )?);
        }
    }

    let wasm_profile = wasip1.map(|selection| {
        let (_, _, artifact, _) = cfg.artifact_profile(&target, selection.profile)?;
        if artifact.backend != "llvm" || artifact.output != "wasm-wasip1" {
            return Err("computed stdout stage requires an explicit llvm/wasm-wasip1 profile".to_owned());
        }
        ObservedClosedComptimeProfile::observe_input_declarations(
            &cfg, &manifest, &target, selection.profile,
        )
    }).transpose()?;

    // A source preparation is not an artifact key or a completed SnapshotRoot.
    let parser = ParserPolicy {
        schema: NodeId(*wosy_syntax::base_cst_schema()),
        categories: ctx.comment_categories.clone(),
    };
    let policy = parser.id();
    let inputs = source_configuration_inputs(manifest.raw(), &cfg.resolved_packages)?;
    let mut namespaces: BTreeMap<_, _> = cfg.resolved_packages.iter().map(|(name, p)| {
        let git = if let Some(locked) = &p.git_pin_identity {
            let patches = p.patch_stack_id
                .ok_or_else(|| format!("Git dependency {name} has no verified patch stack"))?;
            Some(InstalledGitSelection { locked: locked.clone(), patches })
        } else {
            None
        };
        Ok((name.clone(), Namespace {
            project: p.identity.project.clone(),
            source_root: Some(p.identity.path.clone()),
            git,
        }))
    }).collect::<Result<_, String>>()?;
    namespaces.insert(ctx.package.clone(), Namespace {
        project: project.to_str().ok_or("project path is not UTF-8")?.to_owned(),
        source_root: cfg.module_source_root.clone()
            .filter(|path| path.as_path() != Path::new(".")),
        git: None,
    });
    let mut delta = Delta::default();
    let (mut parsed, mut reused) = (0, 0);
    let mut files = Files::new();
    let mut wasm_fresh = wasip1.map(|_| BTreeMap::new());
    let mut wasm_remaining = wasip1.map(|selection| selection.max_authored_source_bytes);
    let singleton = watch.as_ref().is_some_and(|selection| selection.owner.is_none());
    let graph = project_sources::load_with_dependency_roots(&project, &ctx, &cfg, scope, |path, opened| match live.as_mut() {
        Some(reader) => reader.observe(path, opened).map(|id| (id, None)).map_err(ObservationError::LiveRead),
        None if wasm_remaining.is_some() => {
            #[cfg(target_os = "linux")]
            {
                let remaining = wasm_remaining.as_mut().expect("WASI source observation");
                let (revision, text) = project_sources::read_bounded_regular_source(path, opened, *remaining)?;
                *remaining -= text.len();
                Ok((revision, Some(text)))
            }
            #[cfg(not(target_os = "linux"))]
            { Err("WASI comptime observation requires Linux regular source reads".into()) }
        }
        None if singleton => {
            #[cfg(target_os = "linux")]
            {
                project_sources::read_regular_source(path, opened, None)
                    .map(|(id, text)| (id, Some(text))).map_err(Into::into)
            }
            #[cfg(not(target_os = "linux"))]
            {
                Err("forwarded comptime input observation requires Linux regular source reads".into())
            }
        }
        None => project_sources::read_source(path, opened).map(|(id, text)| (id, Some(text))).map_err(Into::into),
    }, |source, revision, text| -> Result<_, ObservationError> {
        let key = FileKey::from(source);
        let revision = NodeId::parse_hex(&revision.0).expect("source observation is a BLAKE3 hash");
        let file = if let Some(old) = base.and_then(|files| files.get(&key)).filter(|old| {
            old.metadata.revision == revision && old.metadata.policy == policy && old.metadata.source == *source
        }) {
            reused += 1;
            old.clone()
        } else if let Some(text) = text {
            parsed += 1;
            let metadata = FileMetadata {
                source: source.clone(), revision, policy, imports: Vec::new(), bytes: text.len() as u32,
            };
            let (file, fresh) = parse_file(metadata, text, &ctx.comment_categories, &mut delta, singleton, |parsed| {
                watch.as_mut().map_or(Ok(()), |watch| watch.observe(parsed, &key, &ctx.package))
            })?;
            if let Some(wasm_fresh) = &mut wasm_fresh { wasm_fresh.insert(key.clone(), fresh); }
            file
        } else {
            return Err(ObservationError::Changed);
        };
        let imports = file.metadata.imports.clone();
        files.insert(key, file);
        Ok(imports)
    });
    check_time(&live)?;
    let (graph, roster) = graph.map_err(|error| match error {
        crate::project_sources::Error::Observe(error) => error,
        crate::project_sources::Error::Graph(error) => ObservationError::Source(format!("{error:?}")),
    })?;
    let watches = if let Some(watch) = watch {
        let (site, file) = watch.site.ok_or("comptime watch id does not name a reachable authored site")?;
        let owner = watch.owner.unwrap_or(&ctx.package);
        let files = observe_comptime_watches(&project, &ctx.package, &cfg, &manifest, owner, watch.id, watch.limits)?;
        Some((PreparedComptimeWatches { target: target.clone(), profile: watch.profile.into(), id: watch.id.into(), site, files }, file, watch.input))
    } else { None };
    let profiles = cfg.targets[&target].profiles.keys().filter_map(|profile| {
        cfg.artifact_profile(&target, profile).ok().map(|(_, _, artifact, _)| {
            (profile.clone(), artifact.clone())
        })
    }).collect();
    let artifact_variants = cfg.targets[&target].profiles.keys().filter_map(|profile| {
        let variants: BTreeMap<_, _> = cfg.targets[&target].artifacts.iter().filter_map(|(key, artifact)| {
            artifact.profiles.get(profile).map(|selected| (key.clone(),
                wosy_protocol::NamedSourceArtifact { identity: artifact.artifact.clone(), profile: selected.clone() }))
        }).collect();
        (variants.len() > 1).then(|| (profile.clone(), variants))
    }).collect();
    let config = SourceConfig {
        entry: FileKey::from(&graph.nodes[0].source), namespaces, target, inputs, parser, profiles, artifact_variants,
        dependency_check_entries: roster.dependency_entries.iter().map(|(name,source)|(name.clone(),FileKey::from(source))).collect(),
        dependency_check_roots: roster.dependencies.map(|roots| roots.iter().map(FileKey::from).collect()),
        package_check_roots: roster.primary.map(|roots| roots.iter().map(FileKey::from).collect()),
    };
    let schema = config.schema();
    let config = delta.add(Kind::Config, json(&config), vec![]);
    let mut by_location = BTreeMap::new();
    let mut leaves = Vec::new();
    for node in &graph.nodes {
        let key = FileKey::from(&node.source);
        let file = &files[&key];
        let executable = delta.add(Kind::ExecutableFile, json(&key), vec![file.executable]);
        let annotation = delta.add(Kind::AnnotationFile, json(&key), vec![file.annotation]);
        leaves.push(executable);
        by_location.insert(key, (node.id.0, executable, annotation));
    }
    let modules = module_roots(&graph, &leaves, &mut delta);
    let executable = delta.add(Kind::Executables, vec![], by_location.values().map(|v| v.1).collect());
    let annotation = delta.add(Kind::AnnotationTree, vec![], by_location.values().map(|v| v.2).collect());
    let dependencies = delta.add(Kind::Dependencies, vec![], by_location.values().map(|v| modules[v.0]).collect());
    let roots = [config, executable, annotation, dependencies].into_iter().chain(files.values().map(|f| f.file)).collect();
    let root = delta.add(Kind::SourcePreparation, schema.to_vec(), roots);
    if let Some(selection) = wasip1 {
        let authored_cst = files[&FileKey::from(&graph.nodes[0].source)].authored;
        let inputs = Wasip1InputsBasis::assemble(
            project, cfg, manifest, ctx.package, root, authored_cst, inputs, graph, wasm_fresh.expect("fresh WASI graph"),
            wasm_profile.expect("selected WASI profile"), selection,
        )?;
        return Ok((PreparedSources { root, delta, parsed, reused }, files, None, Some(ComptimeAttachment::Wasip1(inputs))));
    }
    let comptime = if let Some((watches, captured, input)) = watches {
        if let Some(input) = input {
            let authored = files.get(&captured).expect("compiler observed this exact file in the source assembly").authored;
            let configuration = project_configuration_identity(manifest.raw().as_bytes(), &cfg)?;
            let tools = input.selected_profile.expect("selected consumer").into_tools();
            let facts = match input.observed.expect("compiler plan for the observed authored site") {
                ObservedComptimePlan::Closed(fragment) => ComptimeAttachment::Closed(ClosedComptimeInputFacts::observe(
                    root, authored, configuration, watches, tools, fragment, input.ir_limit,
                )?),
                ObservedComptimePlan::Forwarded(plan) => ComptimeAttachment::Forwarded(ForwardedPairComptimeInputFacts::observe(
                    root, authored, configuration, watches, tools, plan, input.ir_limit,
                )?),
                ObservedComptimePlan::Graph(plan) => ComptimeAttachment::Graph(PairCallGraphComptimeInputFacts::observe(
                    root, authored, configuration, watches, tools, plan, input.ir_limit,
                )?),
            };
            Some(facts)
        } else { Some(ComptimeAttachment::Watches(watches)) }
    } else { None };
    let builder = if builder_source == Some(root) {
        Some(ObservedBuilderBasis {
            project,
            configuration_identity: project_configuration_identity(manifest.raw().as_bytes(), &cfg)?,
            configuration: cfg,
            source: project_sources::observations(graph),
        })
    } else { None };
    Ok((PreparedSources { root, delta, parsed, reused }, files, builder, comptime))
}

#[cfg(all(test, target_os = "linux"))]
mod dependency_check_preparation_tests {
    use super::*;

    #[test]
    fn dormant_edit_invalidates_only_dependency_scoped_source_root() {
        let fixture = std::env::temp_dir().join(format!("wosy-checked-dependency-roots-{}", std::process::id()));
        let root = fixture.join("app");
        let dependency = fixture.join("library");
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::create_dir_all(dependency.join("src")).unwrap();
        std::fs::write(root.join("src/main.w"), "%%start\nbool ready = true;\n%%end").unwrap();
        std::fs::write(root.join("wosy.toml"), r#"
[package]
name = "app"
default_target = "app"
[dependencies.library]
path = "../library"
[comments]
categories = ["WHY"]
[builders.nominal]
command = ["fixture-must-not-build"]
toolchain_identity = "source-only fixture"
[runners.nominal]
command = ["fixture-must-not-run"]
[targets.app]
root = "src/main.w"
[targets.app.artifacts.main]
artifact = "Main"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "native"
builder = "nominal"
run_runner = "nominal"
[targets.app.artifacts.main.profiles.wasm]
backend = "llvm"
output = "wasm-wasip1"
builder = "nominal"
run_runner = "nominal"
[targets.app.profiles.dev]
main_artifact = "main"
[targets.app.profiles.wasm]
main_artifact = "main"
"#).unwrap();
        std::fs::write(dependency.join("wosy.toml"), "[package]\nname = \"library\"\nsource_root = \"src\"\n").unwrap();
        let dormant = dependency.join("src/dormant.w");
        let failure = r#"%%start
bool(bool) dormant = fn(flag) {
    core.require(flag, { .stdout = "dependency-only"; .stderr = ""; .code = 29; .files = []; });
    flag
};
%%end"#;
        std::fs::write(&dormant, failure).unwrap();
        let (ordinary, ordinary_files) = prepare_with_scope(&root, None, None, CheckRootScope::MainFlow).unwrap();
        let (scoped, scoped_files) = prepare_with_scope(&root, None, None, CheckRootScope::Dependencies).unwrap();
        assert_ne!(ordinary.root, scoped.root);
        assert_eq!(ordinary_files.len(), 1);
        assert_eq!(scoped_files.len(), 2);
        use crate::{source_state::SqliteSourceState, source_recovery::ClientSourceLimits};
        let limits = ClientSourceLimits { nodes: usize::MAX, encoded_bytes: usize::MAX };
        let mut ordinary_client = SqliteSourceState::open(&root, limits).unwrap();
        let mut scoped_client = SqliteSourceState::open_dependency_check(&root, limits).unwrap();
        let ordinary_stage = ordinary_client.stage("app").unwrap();
        let scoped_stage = scoped_client.stage("app").unwrap();
        assert_eq!(ordinary_stage.root, ordinary.root);
        assert_eq!(scoped_stage.root, scoped.root);
        assert!(ordinary_client.acknowledge("app", ordinary_stage.pending.unwrap()).unwrap());
        assert!(scoped_client.acknowledge("app", scoped_stage.pending.unwrap()).unwrap());
        assert_eq!(ordinary_client.selection("app").unwrap().selected, Some(ordinary.root));
        assert_eq!(scoped_client.selection("app").unwrap().selected, Some(scoped.root));
        let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
        runtime.block_on(async {
            let store = wosy_daemon::SourceStore::open(&fixture.join("daemon"), 8 << 20).unwrap();
            store.publish(ordinary.root, &ordinary.delta).await.unwrap();
            store.publish(scoped.root, &scoped.delta).await.unwrap();
            assert!(store.snapshot(scoped.root).unwrap().is_some());
            let selection = wosy_protocol::BuildSourceSelection {
                project: root.canonicalize().unwrap().to_str().unwrap().to_owned(),
                target: "app".into(), root: scoped.root,
            };
            for profile in ["dev", "wasm"] {
                assert!(matches!(store.prepare_common_main_flow_source(&selection, profile, None).unwrap(),
                    wosy_daemon::MainFlowInputPreparation::Refused(wosy_daemon::MainFlowInputRefusal::OutsideCommonScope)));
                let wosy_daemon::MainFlowInputPreparation::Ready(input) =
                    store.prepare_dependency_check_source(&selection, profile).unwrap() else {
                        panic!("authenticated dependency root was not prepared for {profile}")
                    };
                let modules = input.modules().unwrap();
                let roots = input.dependency_roots().unwrap();
                assert_eq!(roots, &[1]);
                assert_eq!(modules[roots[0]].source().path, "src/dormant.w");
                assert!(modules[0].edges().is_empty());
            }
            use std::{num::NonZeroUsize, sync::Arc};
            use wosy_daemon::{MainFlowCheck, MainFlowCheckOrigin, SourceStorageWorker};
            use wosy_compiler::{NativeCheckEntry, StraightLineCheck};
            let store=Arc::new(store);
            let worker=Arc::new(SourceStorageWorker::new(store.clone(),tokio::runtime::Handle::current(),
                NonZeroUsize::MIN,NonZeroUsize::MAX,NonZeroUsize::MAX).unwrap());
            let checker=worker.attach_native_main_flow(StraightLineCheck::new([42;32]).including_dependencies());
            for profile in ["dev","wasm"] {
                let deadline=std::time::Instant::now()+std::time::Duration::from_secs(10);
                let wosy_daemon::MainFlowInputPreparation::Ready(input)=checker.prepare_input(
                    selection.clone(),profile.into(),None,deadline).await.unwrap() else {panic!("missing package input")};
                for expected in [MainFlowCheckOrigin::Derived,MainFlowCheckOrigin::Reused] {
                    let MainFlowCheck::Evaluated(result)=checker.check(input.clone(),deadline).await.unwrap()
                        else {panic!("missing package verdict")};
                    assert_eq!(result.origin(),expected);
                    let effects=result.report().ordered().iter().filter_map(|entry|match entry {
                        NativeCheckEntry::Effects{origin,deferred}=>Some((origin,deferred)), _=>None,
                    }).collect::<Vec<_>>();
                    assert_eq!(effects.len(),1);
                    assert_eq!(effects[0].0.source.path,"src/dormant.w");
                    assert_eq!(effects[0].1.stdout,b"dependency-only");
                    assert_eq!(effects[0].1.code,29.into());
                }
            }
            drop((checker,worker));
            let store=Arc::into_inner(store).unwrap();
            store.close().await.unwrap();
        });
        let reader = || LiveSourceReader::new(usize::MAX, None);
        assert!(verify_live_source_with_scope(&root, "app", &scoped_files, scoped.root, reader(), false, CheckRootScope::Dependencies).unwrap().is_some());
        assert!(verify_live_source_with_scope(&root, "app", &scoped_files, scoped.root, reader(), false, CheckRootScope::MainFlow).unwrap().is_none());

        std::fs::write(&dormant, "%%start\nbool ready = false;\n%%end").unwrap();
        assert!(verify_live_source_with_scope(&root, "app", &ordinary_files, ordinary.root, reader(), false, CheckRootScope::MainFlow).unwrap().is_some());
        assert!(verify_live_source_with_scope(&root, "app", &scoped_files, scoped.root, reader(), false, CheckRootScope::Dependencies).unwrap().is_none());
        let (updated, _) = prepare_with_scope(&root, None, Some(&scoped_files), CheckRootScope::Dependencies).unwrap();
        assert_ne!(updated.root, scoped.root);
        drop(scoped_client);
        let mut reopened = SqliteSourceState::open_dependency_check(&root, limits).unwrap();
        let changed = reopened.stage("app").unwrap();
        assert_eq!(changed.root, updated.root);
        assert!(reopened.acknowledge("app", changed.pending.unwrap()).unwrap());
        let unchanged = ordinary_client.stage("app").unwrap();
        assert_eq!(unchanged.root, ordinary.root);
        assert!(unchanged.pending.is_none());
        drop((ordinary_client, reopened));
        std::fs::remove_dir_all(fixture).unwrap();
    }
}
