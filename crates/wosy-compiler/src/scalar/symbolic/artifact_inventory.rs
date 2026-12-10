//! Reachable authored artifact declarations in the real Base startup.
//! The adapter owns selected configuration, not runtime semantics.

use super::{
    CompileParameterSelection, CompileParameterSite, EvaluationIds, Memory, PathCondition,
    PlaceObservations, PreparedExecution, PreparedSourceSite, RegionDemand, RegionInputOutcome,
    RegionInputs, RuntimeResolvedParameterDefault, StaticSourceMetadata,
};
use super::evaluate::EvalPurpose;
use super::super::{
    PreparedScalarProject, SemanticExecutionAddress, SemanticLookup, SemanticModuleId, SemanticReads,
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
    pub selection: RuntimeArtifactSelection,
    pub outcome: RuntimeArtifactDiscovery,
    /// Usable for emission only when the overall observation is Complete.
    /// Distinct concrete specializations retain their actual type arguments.
    pub parameter_defaults: Vec<RuntimeResolvedParameterDefault>,
    pub reads: SemanticReads,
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
    } else if !execution.pending.is_empty() || !execution.parameter_defaults_are_uniform()
        || (execution.returns.is_empty() && execution.terminal_paths.is_empty())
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
    SemanticLookup::Found(RuntimeArtifactObservation { selection, outcome, parameter_defaults, reads: evaluator.take_reads() })
}
