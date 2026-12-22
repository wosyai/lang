//! Reachable authored artifact declarations in the real Base startup.
//! The adapter owns selected configuration, not runtime semantics.

use super::{
    CompileParameterSelection, CompileParameterSite, CompileParameterValue, EvaluationIds, ExecutionGraph, ExecutionPartition,
    Memory, PathCondition,
    PlaceObservations, PreparedExecution, PreparedSourceSite, RegionDemand, RegionInputOutcome,
    RegionInputs, RuntimeResolvedParameterDefault, StaticSourceMetadata,
};
use super::evaluate::EvalPurpose;
use super::super::{
    CoreOperationId, PreparedScalarProject, SemanticExecutionAddress, SemanticFlowPoint,
    SemanticInvocationTarget, SemanticLookup, SemanticMaterialization, SemanticModuleId, SemanticNode,
    SemanticReads, SemanticType,
};
use std::collections::{BTreeMap, HashSet};
use std::sync::Arc;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RuntimeArtifactSelection {
    pub root: SemanticModuleId,
    pub target: String,
    pub profile: String,
    /// Logical artifact of the real host-selected configuration, not a
    /// manifest key, path, or hash. The caller authenticates that selection.
    pub artifact: Arc<str>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RuntimeArtifactDeclaration {
    pub root: SemanticExecutionAddress,
    pub occurrence: usize,
    pub name: Arc<str>,
    pub location: wosy_syntax::SourceSpan,
}

pub enum RuntimeArtifactDiscovery {
    Complete(Vec<RuntimeArtifactDeclaration>),
    /// One actual occurrence supplied different static names on its
    /// observed runtime paths; no complete manifest is available.
    NonUniform { root: SemanticExecutionAddress, occurrence: usize },
    InvalidConfiguration(Vec<crate::Diagnostic>),
    /// Pending ordinary work is not a partial list ready for emission.
    Open,
}

pub struct RuntimeArtifactObservation {
    selection: RuntimeArtifactSelection,
    pub outcome: RuntimeArtifactDiscovery,
    parameter_defaults: ParameterDefaultRecords,
    package_defaults: ParameterDefaultRecords,
    prepared: Arc<()>,
    pub reads: SemanticReads,
}

type ParameterSiteArguments = BTreeMap<Vec<SemanticType>, usize>;

struct ParameterDefaultRecords {
    ordered: Vec<RuntimeResolvedParameterDefault>,
    sites: BTreeMap<SemanticExecutionAddress, BTreeMap<usize, ParameterSiteArguments>>,
}

impl ParameterDefaultRecords {
    fn new(ordered: Vec<RuntimeResolvedParameterDefault>) -> Self {
        let mut sites = BTreeMap::<_, BTreeMap<_, ParameterSiteArguments>>::new();
        for (index, row) in ordered.iter().enumerate() {
            sites.entry(row.root.clone()).or_default()
                .entry(row.occurrence).or_default().insert(row.type_arguments.clone(), index);
        }
        Self { ordered, sites }
    }

    fn at(&self, site: &CompileParameterDefaultSite<'_>) -> Option<&RuntimeResolvedParameterDefault> {
        let index = self.sites.get(site.root)?.get(&site.occurrence)?.get(site.type_arguments)?;
        let row = self.ordered.get(*index)?;
        matches_default(row, site).then_some(row)
    }
}

pub struct CompileParameterDefaultSite<'a> {
    pub root: &'a SemanticExecutionAddress,
    pub occurrence: usize,
    pub type_arguments: &'a [SemanticType],
    pub expected: &'a SemanticType,
    pub location: &'a wosy_syntax::SourceSpan,
}

pub struct CompiledParameterDefaultReceipt {
    selection: RuntimeArtifactSelection,
    observed: RuntimeResolvedParameterDefault,
    artifact_scoped: bool,
    prepared: Arc<()>,
}

impl CompiledParameterDefaultReceipt {
    pub fn selection(&self) -> &RuntimeArtifactSelection { &self.selection }

    pub(super) fn resolve(self, project: &PreparedScalarProject, site: CompileParameterDefaultSite<'_>,
        current_artifact: Option<&str>) -> Option<CompileParameterValue>
    {
        (Arc::ptr_eq(&self.prepared, project.live_snapshot_token())
            && self.artifact_scoped.then_some(self.selection.artifact.as_ref()) == current_artifact
            && matches_default(&self.observed, &site))
            .then_some(self.observed.outcome)
    }
}

fn matches_default(found: &RuntimeResolvedParameterDefault, site: &CompileParameterDefaultSite<'_>) -> bool {
    &found.root == site.root && found.occurrence == site.occurrence
        && found.type_arguments.as_slice() == site.type_arguments
        && &found.expected == site.expected && &found.location == site.location
}

impl RuntimeArtifactObservation {
    pub fn selection(&self) -> &RuntimeArtifactSelection { &self.selection }

    pub fn belongs_to(&self, prepared: &PreparedScalarProject) -> bool {
        Arc::ptr_eq(&self.prepared, prepared.live_snapshot_token())
    }

    /// The list is empty unless the ordinary producer classified its own
    /// executable space. No Check outcome can populate this collection.
    pub fn parameter_defaults(&self) -> &[RuntimeResolvedParameterDefault] {
        if matches!(self.outcome, RuntimeArtifactDiscovery::Complete(_)) { &self.parameter_defaults.ordered }
        else { &[] }
    }

    pub fn parameter_default_at(&self, site: CompileParameterDefaultSite<'_>)
        -> Option<CompiledParameterDefaultReceipt>
    {
        // The default frontier is certified independently; an unrelated
        // declaration may still block publishing the Build inventory.
        let observed = self.parameter_defaults.at(&site)?;
        Some(CompiledParameterDefaultReceipt {
            selection: self.selection.clone(), observed: observed.clone(), artifact_scoped: true,
            prepared: Arc::clone(&self.prepared),
        })
    }

    /// The fallback roots have the same authenticated target/profile
    /// startup, but do not stand for one artifact when they execute.
    pub fn package_parameter_default_at(&self, site: CompileParameterDefaultSite<'_>)
        -> Option<CompiledParameterDefaultReceipt>
    {
        let observed = self.package_defaults.at(&site)?;
        Some(CompiledParameterDefaultReceipt {
            selection: self.selection.clone(), observed: observed.clone(), artifact_scoped: false,
            prepared: Arc::clone(&self.prepared),
        })
    }
}

/// Supply static data already authorized by Build selection. There is no
/// hook for Check results, refinement facts, or runtime input invention.
pub trait RuntimeArtifactInputs {
    fn compile_parameter(&mut self, _: CompileParameterSite<'_>) -> Option<CompileParameterSelection> { None }
    fn source_metadata(&mut self, _: PreparedSourceSite<'_>) -> Option<StaticSourceMetadata> { None }
}

struct SelectedRuntimeInputs<'a> {
    artifact: Option<Arc<str>>,
    parameters: &'a mut dyn RuntimeArtifactInputs,
}

impl RegionInputs for SelectedRuntimeInputs<'_> {
    fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
        -> Option<Vec<RegionInputOutcome>>
    { None }

    fn compile_parameter(&mut self, site: CompileParameterSite<'_>) -> Option<CompileParameterSelection> {
        self.parameters.compile_parameter(site)
    }

    fn source_metadata(&mut self, site: PreparedSourceSite<'_>) -> Option<StaticSourceMetadata> {
        self.parameters.source_metadata(site)
    }

    fn current_artifact(&mut self, _: PreparedSourceSite<'_>) -> Option<Arc<str>> {
        self.artifact.clone()
    }
}

/// Observe only the selected Base startup and its ordinary calls. A
/// high-language/remote producer must supply its real lowering first;
/// this is not a replacement for compute dispatch or a Build verdict.
pub fn observe_runtime_base_artifacts(
    prepared: &PreparedScalarProject, selection: RuntimeArtifactSelection,
    parameters: &mut dyn RuntimeArtifactInputs,
) -> SemanticLookup<RuntimeArtifactObservation> {
    observe_runtime_base(prepared, selection, parameters, false)
}

/// Reuse the ordinary startup snapshots to observe defaults across the
/// selected package's independent root domain, without passing Check
/// assumptions or lending those roots the primary artifact identity.
pub fn observe_runtime_base_artifacts_and_package_defaults(
    prepared: &PreparedScalarProject, selection: RuntimeArtifactSelection,
    parameters: &mut dyn RuntimeArtifactInputs,
) -> SemanticLookup<RuntimeArtifactObservation> {
    observe_runtime_base(prepared, selection, parameters, true)
}

fn observe_runtime_base(
    prepared: &PreparedScalarProject, selection: RuntimeArtifactSelection,
    parameters: &mut dyn RuntimeArtifactInputs, package_defaults_requested: bool,
) -> SemanticLookup<RuntimeArtifactObservation> {
    let mut evaluator = PreparedExecution::new(prepared);
    let mut resolver = SelectedRuntimeInputs { artifact: Some(Arc::clone(&selection.artifact)), parameters };
    let entry = SemanticExecutionAddress::ModuleInitialization(selection.root.clone());
    let mut ids = EvaluationIds::default();
    let mut execution = match evaluator.evaluate_with_purpose(
        EvalPurpose::RuntimeObservation, &entry, PathCondition::default(), Arc::from([]), &mut ids,
        Memory::default(), PlaceObservations::default(), &mut resolver,
    ) {
        SemanticLookup::Found(run) => run,
        SemanticLookup::Absent => return SemanticLookup::Absent,
        SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
        SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
    };
    let package_defaults = if package_defaults_requested && execution.pending.is_empty()
        && execution.parameter_diagnostics.is_empty() && !execution.returns.is_empty()
    {
        resolver.artifact = None;
        observe_package_defaults(&mut evaluator, &selection.root, &execution, &mut ids, &mut resolver)
            .unwrap_or_default()
    } else { Vec::new() };
    let (complete_artifact_cone, complete_default_cone) =
        if execution.pending.is_empty() { (true, true) }
        else { projection_closure_beyond_pending(&mut evaluator, &entry, &execution) };
    let defaults_uniform = execution.parameter_defaults_are_uniform();
    let has_observed_disposition = !execution.pending.is_empty()
        || !execution.returns.is_empty() || !execution.terminal_paths.is_empty();
    let outcome = if !execution.parameter_diagnostics.is_empty() {
        RuntimeArtifactDiscovery::InvalidConfiguration(std::mem::take(&mut execution.parameter_diagnostics))
    } else if let Some(((root, occurrence), _)) = execution.declared_artifacts.iter().find(|(_, name)| name.is_none()) {
        RuntimeArtifactDiscovery::NonUniform { root: root.clone(), occurrence: *occurrence }
    } else if !defaults_uniform || !has_observed_disposition || !complete_artifact_cone
    {
        RuntimeArtifactDiscovery::Open
    } else {
        let declarations = execution.declared_artifacts.into_iter().map(|((root, occurrence), name)| {
            let SemanticLookup::Found(location) = evaluator.location(&root, occurrence) else { return None; };
            Some(RuntimeArtifactDeclaration { root, occurrence, name: name?, location })
        }).collect::<Option<Vec<_>>>();
        match declarations {
            Some(declarations) => RuntimeArtifactDiscovery::Complete(declarations),
            None => RuntimeArtifactDiscovery::Open,
        }
    };
        let parameter_defaults = if complete_default_cone && defaults_uniform && has_observed_disposition
        && matches!(outcome, RuntimeArtifactDiscovery::Complete(_) | RuntimeArtifactDiscovery::Open)
    {
        execution.resolved_parameter_defaults.into_values().flatten().collect()
    } else { Vec::new() };
    SemanticLookup::Found(RuntimeArtifactObservation { selection, outcome,
        parameter_defaults: ParameterDefaultRecords::new(parameter_defaults),
        package_defaults: ParameterDefaultRecords::new(package_defaults),
        prepared: Arc::clone(prepared.live_snapshot_token()), reads: evaluator.take_reads() })
}

fn observe_package_defaults(
    evaluator: &mut PreparedExecution<'_>, root: &SemanticModuleId, startup: &ExecutionPartition,
    ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
) -> Option<Vec<RuntimeResolvedParameterDefault>> {
    let SemanticLookup::Found(bodies) = evaluator.package_callables(root) else { return None; };
    let SemanticLookup::Found(bindings) = evaluator.package_callable_bindings(root) else { return None; };
    let mut templates = Vec::new();
    let mut no_parameter_cone = BTreeMap::new();
    for body in bodies {
        let SemanticLookup::Found(variants) = evaluator.callable_templates(body) else { return None; };
        for template in variants {
            let entry = SemanticExecutionAddress::Callable(template.clone());
            let no_defaults = locally_excludes_defaults(evaluator, &entry);
            no_parameter_cone.insert(entry, no_defaults);
            if !no_defaults { templates.push(template); }
        }
    }
    // Do not eliminate a single root based on which calls were reached
    // by startup or another ordinary root. The narrower Check analysis
    // may select that fallback context, and differing calls must agree
    // before we issue an unqualified site receipt.
    let mut sites = BTreeMap::new();
    let mut accept = |evaluator: &mut PreparedExecution<'_>, result| {
        let SemanticLookup::Found(partitions): SemanticLookup<Vec<ExecutionPartition>> = result else { return None; };
        for run in partitions {
            if !run.parameter_diagnostics.is_empty() { return None; }
            if !run.pending.is_empty() {
                let entry = run.root_call.as_ref()?.activation.target.root();
                if !projection_closure_beyond_pending(evaluator, &entry, &run).1 { return None; }
            }
            for (key, value) in run.resolved_parameter_defaults {
                sites.entry(key).and_modify(|previous| {
                    if *previous != value { *previous = None; }
                }).or_insert(value);
            }
        }
        Some(())
    };
    for row in &startup.returns {
        for template in &templates {
            let runs = evaluator.partition_template_domains(EvalPurpose::RuntimeObservation, template,
                Some(row), ids, resolver);
            accept(evaluator, runs)?;
        }
        for (symbol, ty) in &bindings {
            let entry = evaluator.observed_binding_target(symbol, ty, row)?.root();
            if *no_parameter_cone.entry(entry.clone())
                .or_insert_with(|| locally_excludes_defaults(evaluator, &entry)) { continue; }
            let runs = evaluator.partition_binding_domains(EvalPurpose::RuntimeObservation, symbol, ty,
                row, ids, resolver);
            accept(evaluator, runs)?;
        }
    }
    Some(sites.into_values().flatten().collect())
}

/// A reachable Prepare graph can certify that a root cannot demand a
/// parameter even when an input domain is not available (such as a
/// generic template). Missing or externally dispatched operations do
/// not qualify, and the callable is not removed from Check coverage.
fn locally_excludes_defaults(evaluator: &mut PreparedExecution<'_>, entry: &SemanticExecutionAddress) -> bool {
    let SemanticLookup::Found(graph) = evaluator.graph(entry) else { return false; };
    ordinary_projection_closure(evaluator, &graph, vec![graph.entry()]).is_some()
}

fn flow_point_excludes_default(
    evaluator: &mut PreparedExecution<'_>, entry: &SemanticExecutionAddress, point: SemanticFlowPoint,
) -> Option<bool> {
    if evaluator.flow_point_stays_in_frame(entry, point) { return Some(true); }
    if let SemanticFlowPoint::Install { block, item } = point {
        if matches!(evaluator.binding_install(entry, block, item), SemanticLookup::Found(binding)
            if binding.materialization == SemanticMaterialization::Infallible
                && binding.receivers.iter().all(|receiver| receiver.allocator.is_none()))
        { return Some(true); }
    }
    if let SemanticFlowPoint::SelectInvocation { occurrence }
        | SemanticFlowPoint::Execute(SemanticNode::Expression(occurrence)) = point
    {
        if matches!(evaluator.invocation(entry, occurrence), SemanticLookup::Found(invocation)
            if invocation.target == SemanticInvocationTarget::Core(CoreOperationId::DeclareArtifact))
        { return Some(false); }
    }
    None
}

/// Use the scheduler's erased-contract continuation; the condition and
/// output subgraphs do not execute in ordinary observation. Other guards
/// are followed in both directions, not decided by missing values.
fn ordinary_projection_closure(
    evaluator: &mut PreparedExecution<'_>, graph: &ExecutionGraph, mut work: Vec<SemanticFlowPoint>,
) -> Option<bool> {
    let mut seen = HashSet::new();
    let mut artifacts_closed = true;
    while let Some(point) = work.pop() {
        if !seen.insert(point) { continue; }
        if let SemanticFlowPoint::SelectInvocation { occurrence } = point {
            if let SemanticLookup::Found(invocation) = evaluator.invocation(graph.root(), occurrence) {
                if let SemanticInvocationTarget::Core(operation) = invocation.target {
                    if let Some(resume) = EvalPurpose::RuntimeObservation.erased_contract_continuation(operation, occurrence) {
                        work.push(resume);
                        continue;
                    }
                }
            }
        }
        artifacts_closed &= flow_point_excludes_default(evaluator, graph.root(), point)?;
        let edges = graph.successors(point);
        if edges.is_empty() && point != graph.completion() && point != SemanticFlowPoint::Terminal { return None; }
        work.extend(edges.iter().rev().map(|edge| edge.to));
    }
    Some(artifacts_closed)
}

/// Independently classify the artifact/default producers in the shared
/// ordinary future cone. Unknown calls stay outside both certifications.
/// A typed declaration itself cannot read another parameter; evaluation
/// of its arguments is still covered by the same control-flow scan.
fn projection_closure_beyond_pending(
    evaluator: &mut PreparedExecution<'_>, entry: &SemanticExecutionAddress, execution: &ExecutionPartition,
) -> (bool, bool) {
    const OPEN: (bool, bool) = (false, false);
    if !execution.deferred_cycles.is_empty() || execution.pending.iter().any(|row| &row.root != entry)
        || execution.calls.iter().enumerate().any(|(row, child)|
            !execution.completed_call(row, child.activation.id()).is_some_and(|completion| !completion.open))
    {
        return OPEN;
    }
    let SemanticLookup::Found(graph) = evaluator.graph(entry) else { return OPEN; };
    let seeds = execution.pending.iter().map(|row| row.point).collect::<Vec<_>>();
    let mut missing = seeds.iter().copied().collect::<HashSet<_>>();
    for point in graph.entry_points() {
        missing.remove(&point);
        if missing.is_empty() { break; }
    }
    if !missing.is_empty() { return OPEN; }
    ordinary_projection_closure(evaluator, &graph, seeds)
        .map_or(OPEN, |artifacts_closed| (artifacts_closed, true))
}
