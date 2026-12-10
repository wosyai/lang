//! Reachable authored artifact declarations in the real Base startup.
//! The adapter owns selected configuration, not runtime semantics.

use super::{
    CompileParameterSelection, CompileParameterSite, CompileParameterValue, EvaluationIds, ExecutionPartition,
    Memory, PathCondition,
    PlaceObservations, PreparedExecution, PreparedSourceSite, RegionDemand, RegionInputOutcome,
    RegionInputs, RuntimeResolvedParameterDefault, StaticSourceMetadata,
};
use super::evaluate::EvalPurpose;
use super::super::{
    PreparedScalarProject, SemanticExecutionAddress, SemanticFlowPoint, SemanticLookup, SemanticMaterialization,
    SemanticModuleId, SemanticReads, SemanticType,
};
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
    parameter_defaults: Vec<RuntimeResolvedParameterDefault>,
    prepared: Arc<()>,
    pub reads: SemanticReads,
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
    prepared: Arc<()>,
}

impl CompiledParameterDefaultReceipt {
    pub fn selection(&self) -> &RuntimeArtifactSelection { &self.selection }

    pub(super) fn resolve(self, project: &PreparedScalarProject, site: CompileParameterDefaultSite<'_>,
        current_artifact: &str) -> Option<CompileParameterValue>
    {
        (Arc::ptr_eq(&self.prepared, project.live_snapshot_token())
            && self.selection.artifact.as_ref() == current_artifact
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
    pub fn parameter_defaults(&self) -> &[RuntimeResolvedParameterDefault] { &self.parameter_defaults }

    pub fn parameter_default_at(&self, site: CompileParameterDefaultSite<'_>)
        -> Option<CompiledParameterDefaultReceipt>
    {
        if !matches!(self.outcome, RuntimeArtifactDiscovery::Complete(_)) { return None; }
        let observed = self.parameter_defaults.iter().find(|row| matches_default(row, &site))?;
        Some(CompiledParameterDefaultReceipt {
            selection: self.selection.clone(), observed: observed.clone(), prepared: Arc::clone(&self.prepared),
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
    artifact: Arc<str>,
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
        Some(Arc::clone(&self.artifact))
    }
}

/// Observe only the selected Base startup and its ordinary calls. A
/// high-language/remote producer must supply its real lowering first;
/// this is not a replacement for compute dispatch or a Build verdict.
pub fn observe_runtime_base_artifacts(
    prepared: &PreparedScalarProject, selection: RuntimeArtifactSelection,
    parameters: &mut dyn RuntimeArtifactInputs,
) -> SemanticLookup<RuntimeArtifactObservation> {
    let mut evaluator = PreparedExecution::new(prepared);
    let mut resolver = SelectedRuntimeInputs { artifact: Arc::clone(&selection.artifact), parameters };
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
    let outcome = if !execution.parameter_diagnostics.is_empty() {
        RuntimeArtifactDiscovery::InvalidConfiguration(std::mem::take(&mut execution.parameter_diagnostics))
    } else if let Some(((root, occurrence), _)) = execution.declared_artifacts.iter().find(|(_, name)| name.is_none()) {
        RuntimeArtifactDiscovery::NonUniform { root: root.clone(), occurrence: *occurrence }
    } else if !execution.parameter_defaults_are_uniform()
        || (execution.pending.is_empty() && execution.returns.is_empty() && execution.terminal_paths.is_empty())
        || (!execution.pending.is_empty() && !inventory_is_independent_of_pending(&mut evaluator, &entry, &execution))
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
        let parameter_defaults = if matches!(outcome, RuntimeArtifactDiscovery::Complete(_)) {
        execution.resolved_parameter_defaults.into_values().flatten().collect()
    } else { Vec::new() };
    SemanticLookup::Found(RuntimeArtifactObservation { selection, outcome, parameter_defaults,
        prepared: Arc::clone(prepared.live_snapshot_token()), reads: evaluator.take_reads() })
}

/// Completeness of the Build-side projection, not of the program's
/// execution. A pending arithmetic value in the entry's own frame cannot
/// mutate a past declaration, and it cannot select a later declaration or
/// compile parameter if no structurally possible continuation can do so.
/// A pending child may return to a different frame: this local rule never
/// discards it, a deferred cycle, a dispatch, or an unknown call.
fn inventory_is_independent_of_pending(
    evaluator: &mut PreparedExecution<'_>, entry: &SemanticExecutionAddress, execution: &ExecutionPartition,
) -> bool {
    if !execution.deferred_cycles.is_empty() || execution.pending.iter().any(|row| &row.root != entry)
        || execution.calls.iter().enumerate().any(|(row, child)|
            !execution.completed_call(row, child.activation.id()).is_some_and(|completion| !completion.open))
    {
        return false;
    }
    let SemanticLookup::Found(graph) = evaluator.graph(entry) else { return false; };
    let Some(points) = graph.future_points(execution.pending.iter().map(|row| row.point)) else { return false; };
    // Reuse the indexed graph authority, retaining its stable successor
    // order for semantic reads and consulting even unknown branch sides.
    let mut classified = 0;
    for point in graph.entry_points().filter(|point| points.contains(point)) {
        classified += 1;
        if evaluator.flow_point_stays_in_frame(entry, point) { continue; }
        if let SemanticFlowPoint::Install { block, item } = point {
            if matches!(evaluator.binding_install(entry, block, item), SemanticLookup::Found(binding)
                if binding.materialization == SemanticMaterialization::Infallible
                    && binding.receivers.iter().all(|receiver| receiver.allocator.is_none()))
            {
                continue;
            }
        }
        return false;
    }
    classified == points.len()
}
