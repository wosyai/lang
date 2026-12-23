//! Root selection for Check. This is not an alternate typechecker or a
//! Build validation. Incomplete working partitions are not checker verdicts.

use super::evaluate::{TargetCompletion, TargetFinalPolicy};
use super::{AuthoredCheckOutput, AuthoredOutputError, ContractFailure, EvaluationIds,
    ClosedReturn, ExecutionPartition, PreparedExecution, RegionInputs};
use super::super::{
    SemanticBodyId, SemanticClosureSite, SemanticExecutionAddress, SemanticFlowPoint, SemanticInvocationTarget,
    SemanticNode, SemanticOperation, SemanticStorageFact, SemanticSymbolKind,
    SemanticInstanceId, SemanticLookup, SemanticModuleId, SemanticSymbolId, SemanticTemplateId, SemanticType,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RootCoverage {
    MainFlowOnly,
    Package,
}

pub struct AdditionalRoot {
    pub template: SemanticTemplateId,
    /// One authored function root, evaluated across the possible startup
    /// snapshots without erasing the distinct call identities.
    pub contexts: Vec<RootContext>,
}

pub struct AdditionalBindingRoot {
    pub symbol: SemanticSymbolId,
    pub contexts: Vec<RootContext>,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum CandidateRoot {
    Template(SemanticTemplateId),
    Binding(SemanticSymbolId),
}

pub struct RootContext {
    pub startup_outcome: Option<usize>,
    pub execution: SemanticLookup<ExecutionPartition>,
}

/// Artifact execution and its effective selected std policy. Kept
/// crate-local: the product adapter authenticates source/profile and
/// obtains these concrete callables from that same Prepare.
#[derive(Clone, Copy)]
pub(crate) enum TargetMainSelection<'a> {
    BaseProcedure { final_policy: Option<TargetFinalPolicy<'a>> },
    Lowered { entry: &'a SemanticInstanceId, final_policy: Option<TargetFinalPolicy<'a>> },
}

pub struct TargetMainFlow {
    pub artifact: Arc<str>,
    pub entry: Vec<RootContext>,
    pub completion: Vec<RootContext>,
    pub final_policy_present: bool,
}

pub struct CheckRoots {
    /// The actual source-ordered initialization partition. Public
    /// authored-contract inspection can run it without a target policy.
    pub main: SemanticLookup<ExecutionPartition>,
    /// Real target continuation stages, when selected for product Check.
    pub target_main: Option<TargetMainFlow>,
    pub additional: Vec<AdditionalRoot>,
    pub additional_bindings: Vec<AdditionalBindingRoot>,
    /// Named callables in the loaded package whose template inventory is
    /// not closed yet. The caller must not treat an absent table as empty.
    pub missing_templates: Vec<SemanticBodyId>,
}

/// Verdict for the authored contracts only. Proof obligations and the
/// standard library's main-flow contract are separately registered in the
/// same execution before any client can report complete Check success.
#[derive(Debug, Eq, PartialEq)]
pub enum ClosedContracts {
    NoViolation,
    FirstViolation(AuthoredCheckOutput),
}

#[derive(Debug, Eq, PartialEq)]
pub enum CheckVerdict {
    Success,
    Failure(CheckFailure),
}

#[derive(Debug, Eq, PartialEq)]
pub enum CheckFailure {
    Diagnostic(crate::Diagnostic),
    Authored(AuthoredCheckOutput),
}

pub struct CheckRun {
    pub roots: CheckRoots,
    pub module: SemanticModuleId,
    pub coverage: RootCoverage,
    /// The precise semantic queries from this same Prepare/Check run.
    /// Local positions are not persistent identity; a producer must
    /// anchor them independently before retaining a reusable receipt.
    pub reads: super::super::SemanticReads,
    /// Unclosed internal work is not a public Check verdict.
    pub verdict: Option<CheckVerdict>,
    /// Base-language span before client rendering. This is retained for
    /// invalidation and diagnostics, not appended to author-selected output.
    pub witness_location: Option<wosy_syntax::SourceSpan>,
}

impl CheckRoots {
    fn target_contexts(&self) -> impl Iterator<Item = &RootContext> {
        self.target_main.iter().flat_map(|flow| flow.entry.iter().chain(&flow.completion))
    }

    fn main_partitions(&self) -> impl Iterator<Item = &ExecutionPartition> {
        let startup = match &self.main { SemanticLookup::Found(run) => Some(run), _ => None };
        startup.into_iter().chain(self.target_contexts().filter_map(|context| match &context.execution {
            SemanticLookup::Found(run) => Some(run), _ => None,
        }))
    }

    fn main_group_contains(&self, execution: &ExecutionPartition) -> bool {
        self.main_partitions().any(|candidate| std::ptr::eq(candidate, execution))
    }

    fn search_siblings<'a>(&'a self, execution: &'a ExecutionPartition)
        -> impl Iterator<Item = &'a ExecutionPartition> + 'a
    {
        let in_main = self.main_group_contains(execution);
        self.main_partitions().filter(move |root| in_main || execution.same_structural_root(root))
            .chain(self.root_contexts().filter_map(move |context| match &context.execution {
                SemanticLookup::Found(run) if execution.same_structural_root(run) => Some(run),
                _ => None,
            }))
    }

    fn root_contexts(&self) -> impl Iterator<Item = &RootContext> {
        self.additional.iter().flat_map(|work| &work.contexts)
            .chain(self.additional_bindings.iter().flat_map(|work| &work.contexts))
    }

    pub fn is_closed(&self) -> bool {
        self.missing_templates.is_empty()
            && !self.violations().any(|row| uses_unexpanded_summary(row))
            && matches!(&self.main, SemanticLookup::Found(main) if main.pending.is_empty() && !main.is_proof_conditioned())
            && self.target_contexts().chain(self.root_contexts()).all(|context|
                matches!(&context.execution, SemanticLookup::Found(run) if run.pending.is_empty() && !run.is_proof_conditioned()))
            && self.target_main.iter().all(|flow| flow.final_policy_present
                && !flow.completion.is_empty()
                && flow.completion.iter().all(|context|
                    matches!(&context.execution, SemanticLookup::Found(run) if run.target_policy_is_closed())))
    }

    fn belongs_to(&self, prepared: &super::super::PreparedScalarProject) -> bool {
        matches!(&self.main, SemanticLookup::Found(main) if main.matches_prepared(prepared))
            && self.target_contexts().chain(self.root_contexts()).all(|context|
                matches!(&context.execution, SemanticLookup::Found(run) if run.matches_prepared(prepared)))
    }

    fn partitions(&self) -> impl Iterator<Item = &ExecutionPartition> {
        self.main_partitions().chain(self.root_contexts().filter_map(|context| match &context.execution {
            SemanticLookup::Found(run) => Some(run), _ => None,
        }))
    }

    fn violations(&self) -> impl Iterator<Item = &ContractFailure> {
        self.partitions().flat_map(|execution| &execution.contract_failures)
    }

    /// Compare logical names across every analyzed invocation of the same
    /// authored occurrence, not merely within each independent root.
    pub fn artifact_declaration_conflict(&self) -> Option<(&SemanticExecutionAddress, usize)> {
        let mut artifact_names = BTreeMap::new();
        for ((root, occurrence), arrived) in self.partitions().flat_map(|run| &run.declared_artifacts) {
            let key = (root, *occurrence);
            let uniform = match arrived {
                None => false,
                Some(name) => artifact_names.insert(key, name).is_none_or(|before| before == name),
            };
            if !uniform { return Some(key); }
        }
        None
    }

    fn has_missing_sibling(&self, execution: &ExecutionPartition) -> bool {
        // A root preselected at package scope may not have an executable
        // result for every startup snapshot yet. For such a root the
        // authored report's full set of sibling paths is not established.
        let incomplete_group = |contexts: &[RootContext]| {
            contexts.iter().any(|context| matches!(&context.execution,
                SemanticLookup::Found(run) if std::ptr::eq(run, execution)))
                && contexts.iter().any(|context| !matches!(context.execution, SemanticLookup::Found(_)))
        };
        self.additional.iter().any(|work| incomplete_group(&work.contexts))
            || self.additional_bindings.iter().any(|work| incomplete_group(&work.contexts))
    }

    fn structural_siblings<'a>(&'a self, execution: &'a ExecutionPartition, first: &'a ContractFailure)
        -> impl Iterator<Item = &'a ContractFailure> + 'a
    {
        self.search_siblings(execution)
            .flat_map(|other| &other.contract_failures).filter(move |other|
                other.root == first.root && other.occurrence == first.occurrence && other.kind == first.kind
                    && other.trace.same_structure(&first.trace))
    }

    fn ready_witness(&self) -> Option<(&ExecutionPartition, &ContractFailure, Vec<num_bigint::BigInt>)> {
        for execution in self.partitions().filter(|execution|
            !execution.contract_failures.is_empty() && !self.has_missing_sibling(execution))
        {
            for witness in &execution.contract_failures {
                if uses_unexpanded_summary(witness) || self.search_siblings(execution).any(|sibling|
                    sibling.pending.iter().any(|open| open.trace.could_extend_to(&witness.trace)))
                { continue; }
                let Some(counts) = structural_counts(witness) else { continue; };
                // An unclassified relation on a sibling may still contribute
                // observations to the selected structural path. Only a
                // contradictory exact recipe may remove that sibling.
                if counts.is_empty() || self.structural_siblings(execution, witness).all(|other|
                    constrain_counts(other, &counts).is_some_and(|paths| paths.iter().all(|path|
                        other.trace.proves_repetition_counts(path, &counts))))
                {
                    return Some((execution, witness, counts));
                }
            }
        }
        None
    }
}

fn uses_unexpanded_summary(witness: &ContractFailure) -> bool {
    witness.trace.repetitions().any(|step| step.is_none())
}

fn repeated_corridors(trace: &super::PathTrace) -> Option<Vec<(super::trace::TraceCount<'_>, u8)>> {
    let mut terms = trace.repetitions().collect::<Option<Vec<_>>>()?;
    terms.reverse();
    Some(terms)
}

/// Choose feasible repetition counts by their exact comparison
/// predicates, never by assuming that an interval envelope is dense.
fn structural_counts(row: &ContractFailure) -> Option<Vec<num_bigint::BigInt>> {
    use super::Relation::{Eq, Ge, Le};
    let extents = repeated_corridors(&row.trace)?;
    let mut frontier = vec![row.path.clone()];
    // Install the actual structural minima before choosing any coordinate,
    // so selecting an early count cannot destroy a feasible later one.
    for &(extent, minimum) in &extents {
        frontier = refine_count(&frontier, extent, Ge, &minimum.into())?;
        if frontier.is_empty() { return None; }
    }
    let mut counts = Vec::with_capacity(extents.len());
    for (extent, _) in extents {
        let mut bounds = frontier.iter().map(|path| extent.bounds(path));
        let first = bounds.next()?;
        let (mut low, mut high) = (first.low?, first.high?);
        for bounds in bounds {
            low = low.min(bounds.low?);
            high = high.max(bounds.high?);
        }
        if let Some(smallest) = refine_count(&frontier, extent, Eq, &low).filter(|rows| !rows.is_empty()) {
            frontier = smallest;
            counts.push(low);
            continue;
        }
        while low < high {
            let middle = &low + (&high - &low) / 2_u8;
            if refine_count(&frontier, extent, Le, &middle)?.is_empty() {
                low = middle + 1_u8;
            } else {
                high = middle;
            }
        }
        frontier = refine_count(&frontier, extent, Eq, &low)?;
        if frontier.is_empty() { return None; }
        counts.push(low);
    }
    Some(counts)
}

fn refine_count(
    frontier: &[super::PathCondition], extent: super::trace::TraceCount<'_>,
    relation: super::Relation, count: &num_bigint::BigInt,
) -> Option<Vec<super::PathCondition>> {
    let mut rows = Vec::new();
    for path in frontier { rows.extend(extent.refine(path, relation, count)?); }
    Some(rows)
}

fn constrain_counts(row: &ContractFailure, counts: &[num_bigint::BigInt]) -> Option<Vec<super::PathCondition>> {
    let extents = repeated_corridors(&row.trace)?;
    if counts.len() != extents.len() { return None; }
    let mut paths = vec![row.path.clone()];
    for ((extent, minimum), count) in extents.into_iter().zip(counts) {
        if count < &minimum.into() { return Some(Vec::new()); }
        paths = refine_count(&paths, extent, super::Relation::Eq, count)?;
        if paths.is_empty() { break; }
    }
    Some(paths)
}

impl PreparedExecution<'_> {
    /// Use the same resolver for evaluation, evidence refinement and
    /// diagnostics. A resolver from another run cannot certify these roots.
    pub(crate) fn run_check(
        &mut self, root: &SemanticModuleId, coverage: RootCoverage, resolver: &mut dyn RegionInputs,
    ) -> Result<SemanticLookup<CheckRun>, AuthoredOutputError> {
        self.run_check_with_target(root, coverage, None, resolver)
    }

    pub(crate) fn run_selected_check(
        &mut self, root: &SemanticModuleId, coverage: RootCoverage, artifact: &str, selection: TargetMainSelection<'_>,
        resolver: &mut dyn RegionInputs,
    ) -> Result<SemanticLookup<CheckRun>, AuthoredOutputError> {
        self.run_check_with_target(root, coverage, Some((artifact, selection)), resolver)
    }

    fn run_check_with_target(
        &mut self, root: &SemanticModuleId, coverage: RootCoverage, selection: Option<(&str, TargetMainSelection<'_>)>,
        resolver: &mut dyn RegionInputs,
    ) -> Result<SemanticLookup<CheckRun>, AuthoredOutputError> {
        let roots = match self.check_roots_with_target(root, coverage, selection, resolver) {
            SemanticLookup::Found(roots) => roots,
            SemanticLookup::Absent => return Ok(SemanticLookup::Absent),
            SemanticLookup::Unavailable => return Ok(SemanticLookup::Unavailable),
            SemanticLookup::AmbiguousModule => return Ok(SemanticLookup::AmbiguousModule),
        };
        let (verdict, witness_location) = self.finish_check(&roots, resolver)?;
        let reads = self.take_reads();
        Ok(SemanticLookup::Found(CheckRun { roots, module: root.clone(), coverage, reads, verdict, witness_location }))
    }

    fn finish_check(&mut self, roots: &CheckRoots, resolver: &dyn RegionInputs)
        -> Result<(Option<CheckVerdict>, Option<wosy_syntax::SourceSpan>), AuthoredOutputError>
    {
        if let Some((root, occurrence)) = roots.artifact_declaration_conflict() {
            let span = match self.location(root, occurrence) {
                SemanticLookup::Found(span) => Some(span),
                _ => None,
            };
            let labels = span.iter().cloned().map(|span| crate::DiagnosticLabel {
                kind: crate::DiagnosticLabelKind::Primary, span, message: "artifact declared here".into(),
            }).collect();
            let diagnostic = crate::Diagnostic {
                code: "B0003".into(), severity: crate::DiagnosticSeverity::Error,
                message: "artifact declaration does not resolve to one static name".into(), labels, notes: Vec::new(),
            };
            return Ok((Some(CheckVerdict::Failure(CheckFailure::Diagnostic(diagnostic))), span));
        }
        // Each diagnostic here is already a refuted proof obligation.
        // Open unrelated proofs cannot turn this counterexample into success.
        if let Some(first) = roots.partitions().flat_map(|run| &run.parameter_diagnostics)
            .chain(resolver.check_diagnostics())
            .find(|row| row.severity == crate::DiagnosticSeverity::Error)
        {
            let span = first.labels.iter().find(|label| label.kind == crate::DiagnosticLabelKind::Primary)
                .map(|label| label.span.clone());
            return Ok((Some(CheckVerdict::Failure(CheckFailure::Diagnostic(first.clone()))), span));
        }
        // Similarly, a concrete check failure does not need to finish an
        // unrelated call. Wait if unfinished work can still affect the
        // precision of this same structural report.
        if let Some((execution, first, counts)) = roots.ready_witness() {
            let output = self.output_for_structural_path(roots, execution, first, &counts)?;
            let span = match self.location(&first.root, first.occurrence) {
                SemanticLookup::Found(span) => Some(span), _ => None,
            };
            return Ok((Some(CheckVerdict::Failure(CheckFailure::Authored(output))), span));
        }
        // A closed transfer partition can still contain a failure whose
        // structural witness is not yet materializable. Its presence
        // rules out Success independently of replay/serialization readiness.
        if roots.violations().next().is_some() { return Ok((None, None)); }
        let open_parametric_proof = roots.partitions().filter_map(|run| run.root_call.as_ref()).any(|root| {
            matches!(root.activation.target, super::ActivationTarget::ParametricRoot { .. })
                && !resolver.parametric_proof_obligations_closed(root)
        });
        let open_parametric_call_proof = roots.partitions().flat_map(|run| &run.calls).any(|call| {
            matches!(call.activation.target, super::ActivationTarget::ParametricCall { .. })
                && !resolver.parametric_call_proof_obligations_closed(call)
        });
        if !roots.is_closed() || resolver.has_open_check_obligations() || open_parametric_proof || open_parametric_call_proof {
            return Ok((None, None));
        }
        if !roots.belongs_to(self.prepared) { return Err(AuthoredOutputError::MismatchedPreparedSnapshot); }
        Ok((Some(CheckVerdict::Success), None))
    }

    fn output_for_structural_path(
        &mut self, roots: &CheckRoots, execution: &ExecutionPartition, first: &ContractFailure,
        counts: &[num_bigint::BigInt],
    ) -> Result<AuthoredCheckOutput, AuthoredOutputError> {
        let same = roots.structural_siblings(execution, first);
        if counts.is_empty() {
            return self.materialize_authored_output(&same.collect::<Vec<_>>());
        }
        let mut rows = Vec::new();
        for other in same {
            let paths = constrain_counts(other, counts).ok_or(AuthoredOutputError::StateNotRefined)?;
            rows.extend(paths.into_iter().map(|path| ContractFailure {
                root: other.root.clone(), occurrence: other.occurrence, kind: other.kind,
                path, trace: other.trace.clone(), output: other.output.clone(), observations: other.observations.clone(),
            }));
        }
        self.materialize_authored_output_for_counts(&rows.iter().collect::<Vec<_>>(), Some(counts))
    }

    /// The orchestration layer calls this after a complete work partition.
    /// `None` is internal work, not a third public semantic result.
    pub fn finish_closed_contracts(&mut self, roots: &CheckRoots)
        -> Result<Option<ClosedContracts>, AuthoredOutputError>
    {
        if !roots.is_closed() { return Ok(None); }
        if !roots.belongs_to(self.prepared) { return Err(AuthoredOutputError::MismatchedPreparedSnapshot); }
        let Some((execution, first, counts)) = roots.ready_witness() else {
            return Ok(if roots.violations().next().is_some() { None } else { Some(ClosedContracts::NoViolation) });
        };
        self.output_for_structural_path(roots, execution, first, &counts).map(|output| Some(ClosedContracts::FirstViolation(output)))
    }

    pub fn check_roots(
        &mut self, root: &SemanticModuleId, coverage: RootCoverage, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<CheckRoots> {
        self.check_roots_with_target(root, coverage, None, resolver)
    }

    fn check_roots_with_target(
        &mut self, root: &SemanticModuleId, coverage: RootCoverage, selection: Option<(&str, TargetMainSelection<'_>)>,
        resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<CheckRoots> {
        self.use_check_policy_scope();
        // A target product may not omit its selected standard access
        // policy. An isolated region observation is still useful
        // without an artifact's policy selection.
        self.requires_checked_access_policy = selection.is_some();
        let mut ids = EvaluationIds::default();
        if let Some((artifact, _)) = selection { resolver.set_target_artifact_scope(Some(artifact)); }
        let main = self.partition_target_with_ids(root, &mut ids, resolver);
        let target_main = selection.map(|(artifact, selection)| {
            let final_policy_present = match selection {
                TargetMainSelection::BaseProcedure { final_policy }
                | TargetMainSelection::Lowered { final_policy, .. } => final_policy.is_some(),
            };
            let mut flow = TargetMainFlow { artifact: Arc::from(artifact), entry: Vec::new(),
                completion: Vec::new(), final_policy_present };
            let SemanticLookup::Found(startup) = &main else { return flow; };
            match selection {
                TargetMainSelection::BaseProcedure { final_policy } => {
                    let Some(policy) = final_policy else { return flow; };
                    let phase = TargetCompletion::Base { module: root, policy };
                    for row in 0..startup.returns.len() {
                        let execution = self.partition_target_completion(startup, row, phase, &mut ids, resolver);
                        flow.completion.push(RootContext { startup_outcome: Some(row), execution });
                    }
                }
                TargetMainSelection::Lowered { entry, final_policy } => {
                    for row in 0..startup.returns.len() {
                        let execution = self.partition_lowered_target_entry(startup, row, root, entry, &mut ids, resolver);
                        if let (SemanticLookup::Found(parent), Some(policy)) = (&execution, final_policy) {
                            let phase = TargetCompletion::Lowered { entry, policy };
                            for output in 0..parent.returns.len() {
                                let execution = self.partition_target_completion(parent, output, phase, &mut ids, resolver);
                                flow.completion.push(RootContext { startup_outcome: Some(row), execution });
                            }
                        }
                        flow.entry.push(RootContext { startup_outcome: Some(row), execution });
                    }
                }
            }
            flow
        });
        if selection.is_some() { resolver.set_target_artifact_scope(None); }
        let mut result = CheckRoots { main, target_main, additional: Vec::new(), additional_bindings: Vec::new(), missing_templates: Vec::new() };
        if coverage == RootCoverage::MainFlowOnly { return SemanticLookup::Found(result); }

        // A call hidden behind unfinished main-flow work can make a
        // fallback root inapplicable. A diagnostic at a fabricated
        // fallback input cannot preempt that actual call context.
        if !matches!(&result.main, SemanticLookup::Found(main) if main.pending.is_empty()) {
            return SemanticLookup::Found(result);
        }
        let SemanticLookup::Found(callables) = self.package_callables(root) else {
            return SemanticLookup::Unavailable;
        };
        let SemanticLookup::Found(bindings) = self.package_callable_bindings(root) else {
            return SemanticLookup::Unavailable;
        };
        let bindings: BTreeMap<_, _> = bindings.into_iter().collect();
        let main = match &result.main { SemanticLookup::Found(main) => Some(main), _ => None };
        if result.target_contexts().any(|context| !matches!(&context.execution,
            SemanticLookup::Found(run) if run.pending.is_empty())) {
            return SemanticLookup::Found(result);
        }
        let mut used = result.main_partitions().flat_map(ExecutionPartition::used_templates)
            .chain(result.target_contexts().filter_map(|context| match &context.execution {
                SemanticLookup::Found(run) => Some(&run.root_call.as_ref()?.activation.target.nominal()?.template),
                _ => None,
            }))
            .cloned().collect::<BTreeSet<_>>();
        let mut used_bindings = result.main_partitions().flat_map(ExecutionPartition::used_callable_bindings)
            .cloned().collect::<BTreeSet<_>>();
        let startup = main.map_or(&[][..], |run| run.returns.as_slice());
        let mut candidates = bindings.keys().filter(|symbol| !used_bindings.contains(*symbol)).cloned()
            .map(CandidateRoot::Binding).collect::<BTreeSet<_>>();
        for body in callables {
            let SemanticLookup::Found(templates) = self.callable_templates(body.clone()) else {
                result.missing_templates.push(body);
                continue;
            };
            candidates.extend(templates.into_iter().filter(|template| !used.contains(template)).map(CandidateRoot::Template));
        }
        let dependency_order = self.root_order(&candidates, &bindings, startup);
        for candidate in dependency_order {
            let mut contexts = Vec::new();
            match &candidate {
                CandidateRoot::Template(template) if used.contains(template) => continue,
                CandidateRoot::Binding(symbol) if used_bindings.contains(symbol) => continue,
                _ => (),
            }
            for (start, snapshot) in startup.iter().enumerate().map(|(index, value)| (Some(index), Some(value)))
                .chain(startup.is_empty().then_some((None, None)))
            {
                let executions = match &candidate {
                    CandidateRoot::Template(template) =>
                        self.partition_symbolic_domains_from(template, snapshot, &mut ids, resolver),
                    CandidateRoot::Binding(symbol) => match snapshot {
                        Some(snapshot) => self.partition_symbolic_binding_from(
                            symbol, &bindings[symbol], snapshot, &mut ids, resolver),
                        None => SemanticLookup::Unavailable,
                    },
                };
                match executions {
                    SemanticLookup::Found(executions) => contexts.extend(executions.into_iter().map(|execution|
                        RootContext { startup_outcome: start, execution: SemanticLookup::Found(execution) })),
                    SemanticLookup::Absent => contexts.push(RootContext { startup_outcome: start, execution: SemanticLookup::Absent }),
                    SemanticLookup::Unavailable => contexts.push(RootContext { startup_outcome: start, execution: SemanticLookup::Unavailable }),
                    SemanticLookup::AmbiguousModule => contexts.push(RootContext { startup_outcome: start, execution: SemanticLookup::AmbiguousModule }),
                }
            }
            // Static or observed closure targets guide order only. Only a real
            // invocation in the same package analysis removes a fallback root.
            for run in contexts.iter().filter_map(|ctx| match &ctx.execution {
                SemanticLookup::Found(run) => Some(run), _ => None,
            }) {
                used.extend(run.used_templates().cloned());
                used_bindings.extend(run.used_callable_bindings().cloned());
            }
            let reachability_open = contexts.iter().any(|ctx| match &ctx.execution {
                SemanticLookup::Found(run) if run.pending.is_empty() => false,
                SemanticLookup::Found(run) => !self.open_leaf_cannot_reach_a_later_root(run),
                _ => true,
            });
            match candidate {
                CandidateRoot::Template(template) => result.additional.push(AdditionalRoot { template, contexts }),
                CandidateRoot::Binding(symbol) => result.additional_bindings.push(AdditionalBindingRoot { symbol, contexts }),
            }
            // A later candidate may still receive a real call from this
            // root, through any selected callable/capture. Until that
            // reachability is classified, neither a fallback diagnostic
            // nor a success is justified for the later candidate.
            if reachability_open { break; }

        }
        SemanticLookup::Found(result)
    }

    /// Continue other roots only when Prepare proves an open callable
    /// has no outgoing callable discovery at all. This is deliberately
    /// not a guess about an open child, indirect call, allocator/factory,
    /// std-mode helper or unresolved operator. Its own result stays open.
    fn open_leaf_cannot_reach_a_later_root(&mut self, execution: &ExecutionPartition) -> bool {
        let Some(call) = &execution.root_call else { return false; };
        let root = call.activation.target.root();
        if !execution.calls.is_empty() || !execution.deferred_cycles.is_empty()
            || execution.pending.iter().any(|pending| pending.root != root)
        {
            return false;
        }
        let SemanticLookup::Found(graph) = self.graph(&root) else { return false; };
        let local = graph.entry_points().all(|point| self.flow_point_stays_in_frame(&root, point));
        local
    }

    fn root_order(
        &mut self, available: &BTreeSet<CandidateRoot>, bindings: &BTreeMap<SemanticSymbolId, SemanticType>,
        startup: &[ClosedReturn],
    ) -> Vec<CandidateRoot> {
        let mut graph = BTreeMap::new();
        for caller in available {
            let mut targets = BTreeSet::new();
            let mut add = |target| { if available.contains(&target) { targets.insert(target); } };
            let mut lexical_regions = match caller {
                CandidateRoot::Template(template) => vec![SemanticExecutionAddress::Callable(template.clone())],
                CandidateRoot::Binding(symbol) => startup.iter().filter_map(|snapshot| {
                    let target = self.observed_binding_target(symbol, &bindings[symbol], snapshot)?;
                    if let Some(nominal) = target.nominal() {
                        add(CandidateRoot::Template(nominal.template.clone()));
                    }
                    Some(target.root())
                }).collect::<Vec<_>>(),
            };
            let mut visited = BTreeSet::new();
            while let Some(root) = lexical_regions.pop() {
                if !visited.insert(root.clone()) { continue; }
                let SemanticLookup::Found(graph) = self.graph(&root) else { continue; };
                for point in graph.entry_points() {
                    match point {
                        SemanticFlowPoint::SelectInvocation { occurrence } => {
                            let SemanticLookup::Found(call) = self.invocation(&root, occurrence) else { continue; };
                            match call.target {
                                SemanticInvocationTarget::Instance(target) => add(CandidateRoot::Template(target.template)),
                                SemanticInvocationTarget::Template { target, .. } => add(CandidateRoot::Template(target)),
                                SemanticInvocationTarget::Symbol(symbol) if symbol.kind == SemanticSymbolKind::Value =>
                                    add(CandidateRoot::Binding(symbol)),
                                _ => (),
                            }
                        }
                        SemanticFlowPoint::Execute(SemanticNode::Expression(occurrence)) => {
                            let SemanticLookup::Found(op) = self.operation(&root, occurrence) else { continue; };
                            if op.operation == SemanticOperation::ConstructCallable {
                                lexical_regions.extend(super::prepared::closure_address(&root,
                                    SemanticClosureSite::Literal { occurrence }));
                            } else if matches!(op.operation, SemanticOperation::ReadName | SemanticOperation::ReadMember) {
                                let SemanticLookup::Found(SemanticStorageFact::Module(symbol)) =
                                    self.storage(&root, occurrence) else { continue; };
                                match symbol.kind {
                                    SemanticSymbolKind::Value => add(CandidateRoot::Binding(symbol)),
                                    SemanticSymbolKind::Function => {
                                        let nominal = SemanticBodyId { module: symbol.module, name: symbol.name };
                                        if let SemanticLookup::Found(templates) = self.callable_templates(nominal) {
                                            for template in templates { add(CandidateRoot::Template(template)); }
                                        }
                                    }
                                    _ => (),
                                }
                            }
                        }
                        SemanticFlowPoint::Item { block, item } if matches!(
                            self.local_closure_binding(&root, block, item), SemanticLookup::Found(_)
                        ) => lexical_regions.extend(super::prepared::closure_address(&root,
                            SemanticClosureSite::LocalFunction { block, item })),
                        _ => (),
                    }
                }
            }
            graph.insert(caller.clone(), targets);
        }
        component_source_order(&graph)
    }

}


/// SCCs in root-to-leaf order. The order is structural and deterministic
/// even when two callables refer to each other. Neither DFS uses host
/// recursion or enumerates runtime states.
fn component_source_order<N: Clone + Ord>(graph: &BTreeMap<N, BTreeSet<N>>) -> Vec<N> {
    let mut seen = BTreeSet::new();
    let mut postorder = Vec::new();
    let mut transposed = graph.keys().cloned().map(|node| (node, BTreeSet::new())).collect::<BTreeMap<_, _>>();
    for (caller, targets) in graph {
        for target in targets {
            transposed.get_mut(target).expect("the graph contains the scheduled target").insert(caller.clone());
        }
        let mut work = vec![(caller.clone(), false)];
        while let Some((node, exiting)) = work.pop() {
            if exiting {
                postorder.push(node);
            } else if seen.insert(node.clone()) {
                work.push((node.clone(), true));
                work.extend(graph[&node].iter().rev().cloned().map(|child| (child, false)));
            }
        }
    }
    seen.clear();
    let mut sorted = Vec::new();
    for entry in postorder.into_iter().rev() {
        let mut members = BTreeSet::new();
        let mut work = vec![entry];
        while let Some(node) = work.pop() {
            if seen.insert(node.clone()) {
                members.insert(node.clone());
                work.extend(transposed[&node].iter().cloned());
            }
        }
        sorted.extend(members);
    }
    sorted
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_components_run_before_the_helpers_they_may_call() {
        let graph = BTreeMap::from([
            ("helper", BTreeSet::new()),
            ("outer", BTreeSet::from(["recursive", "helper"])),
            ("recursive", BTreeSet::from(["outer", "helper"])),
        ]);
        assert_eq!(component_source_order(&graph), ["outer", "recursive", "helper"]);
    }
}

#[cfg(test)]
mod selected_target_tests {
    use super::*;
    use crate::{derive_scalar_declarations_from_cst, parse_source, prepare_scalar_project,
        ScalarPreparationInputs, ScalarTargetLayout};
    use super::super::{evaluate::NoDemands, TraceStep};
    use wosy_syntax::SourceIdentity;

    #[test]
    fn selected_entry_verifies_each_applicable_direct_proof_without_supplying_a_driver_verdict() {
        use super::super::{ActivationId, Condition, RegionDemand, RegionInputOutcome, RootCall, Value};
        use super::super::proof_root::RootProofReadFailure::Inconclusive;
        use crate::{PreparedProofFailure, PreparedProofRule, proof_kernel::ProofFailureKind};

        struct Verify<'a> {
            entry: &'a SemanticInstanceId,
            activations: Vec<ActivationId>,
        }
        impl RegionInputs for Verify<'_> {
            fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
                -> Option<Vec<RegionInputOutcome>> { None }

            fn root_completed(&mut self, eval: &mut PreparedExecution<'_>, part: &ExecutionPartition,
                root: &RootCall, ids: &mut EvaluationIds)
            {
                if root.activation.target.nominal() != Some(self.entry) { return; }
                let prepared = eval.prepared;
                assert!(eval.is_check_policy_scope() && part.matches_prepared(prepared));
                assert!(part.pending.is_empty() && part.contract_failures.is_empty());
                let [row] = part.returns.as_slice() else { panic!("one actual entry return"); };
                assert!(matches!(row.outputs.as_slice(), [Value::Bool(Condition::Constant(true))]));
                let activation = root.activation.id();
                let member = &self.entry.template.function;
                let ordinals = prepared.proof_attachments(&member.module, &member.name).expect("attached proofs");
                let mut observed = BTreeSet::new();
                for &ordinal in ordinals.iter() {
                    let proof = &prepared.proof_declarations()[ordinal];
                    let owner = prepared.materialize_proof_instance(ordinal, self.entry)
                        .unwrap_or_else(|error| panic!("{} materialization: {error:?}", proof.name));
                    assert!(owner.matches_prepared(prepared));
                    assert_eq!(owner.binding().instance.as_ref(), Some(self.entry));
                    assert_eq!(proof.source, owner.source);
                    let result = eval.verify_direct_root_proof(part, &owner, activation, ids);
                    let expected = match proof.name.as_str() {
                        "positive" => matches!(&result, Ok(Some(derivation)) if derivation.dependencies().is_empty()),
                        "false_step" => {
                            let [show] = owner.binding().plan.as_ref().unwrap().steps.as_slice()
                                else { panic!("one authored Show"); };
                            assert!(matches!(show.rule, PreparedProofRule::Show(_)));
                            matches!(&result, Err(PreparedProofFailure::Step(failure))
                                if failure.span == show.span && failure.reason == ProofFailureKind::Goal(Inconclusive))
                        }
                        "partial_domain" => matches!(&result, Err(PreparedProofFailure::Domain(Inconclusive))),
                        "outside" => matches!(&result, Ok(None)),
                        name => panic!("unexpected selected attachment: {name}"),
                    };
                    assert!(expected, "{}: {result:?}", proof.name);
                    assert!(observed.insert(proof.name.as_str()));
                }
                assert_eq!(observed, BTreeSet::from(["positive", "false_step", "partial_domain", "outside"]));
                self.activations.push(activation.clone());
            }
        }

        let source = SourceIdentity::new("project".into(), "fixture".into(), "selectedproof.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool() entry = fn { true };
            proof positive for entry() -> (out) where (true) ensures (out) { core.show(out); }
            proof false_step for entry() -> (out) ensures (out) { core.show(!out); }
            proof partial_domain for entry() -> (out) where (core.div_trunc<u8>(1,0) == 1) ensures (out) {}
            proof outside for entry() -> (out) where (false) ensures (!out) {}
            unit(bool) policy = fn(outcome) {
                core.require(outcome, {.stdout = ""; .stderr = "entry failed"; .code = 1; .files = [];});
            };
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let module = SemanticModuleId::from(&source);
        let select = |name: &str| {
            let id = SemanticBodyId { module: module.clone(), name: name.into() };
            let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed {name}"); };
            body.template_id().unwrap().instance(vec![]).unwrap()
        };
        let entry = select("entry");
        let policy = select("policy");
        let mut eval = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(graph) = eval.flow(&SemanticExecutionAddress::Callable(policy.template.clone()))
            else { panic!("prepared final policy"); };
        let require_ordinal = graph.edges.iter().find_map(|edge| match edge.from {
            SemanticFlowPoint::AnalysisGate { occurrence, .. } => Some(occurrence), _ => None,
        }).expect("authored final require");
        let mut observer = Verify { entry: &entry, activations: Vec::new() };
        let SemanticLookup::Found(run) = eval.run_selected_check(&module, RootCoverage::MainFlowOnly, "Fixture",
            TargetMainSelection::Lowered { entry: &entry, final_policy: Some(TargetFinalPolicy {
                instance: &policy, require_ordinal,
            }) }, &mut observer).expect("target check") else { panic!("selected target"); };
        let [ctx] = run.roots.target_main.as_ref().expect("target flow").entry.as_slice() else { panic!("one entry"); };
        let SemanticLookup::Found(part) = &ctx.execution else { panic!("entry executed"); };
        assert_eq!(observer.activations.as_slice(), std::slice::from_ref(part.root_call.as_ref().unwrap().activation.id()));
        assert!(run.roots.is_closed());
        assert!(observer.check_diagnostics().is_empty() && run.verdict.is_none());
    }

    #[test]
    fn selected_ordinary_entry_retains_its_static_and_instance_proof_terms_at_root_completion() {
        use super::super::{ActivationId, Condition, RegionDemand, RegionInputOutcome, RootCall, Value};

        struct Observe<'a> {
            selected: &'a SemanticInstanceId,
            seen: Vec<ActivationId>,
        }

        impl RegionInputs for Observe<'_> {
            fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
                -> Option<Vec<RegionInputOutcome>> { None }

            fn root_completed(&mut self, eval: &mut PreparedExecution<'_>, part: &ExecutionPartition,
                root: &RootCall, _: &mut EvaluationIds)
            {
                if root.activation.target.nominal() != Some(self.selected) { return; }
                assert!(eval.is_check_policy_scope() && part.matches_prepared(eval.prepared));
                assert!(part.pending.is_empty() && part.contract_failures.is_empty());
                assert_eq!(part.returns.len(), 1);
                let row = part.root_return(0).expect("selected activation returned");
                assert_eq!(&row.activation, root.activation.id());
                assert!(matches!(row.outputs.as_slice(), [Value::Bool(Condition::Constant(true))]));
                assert!(row.trace.newest_first().any(|step| matches!(step,
                    TraceStep::TargetEntry { startup, target }
                        if startup == &self.selected.template.function.module && target == self.selected)));

                let member = &self.selected.template.function;
                let prepared = eval.prepared;
                let attached = prepared.proof_attachments(&member.module, &member.name)
                    .expect("selected ordinary declaration has a proof");
                let [declaration] = attached.as_ref() else { panic!("one exact attachment"); };
                let proof = &prepared.proof_declarations()[*declaration];
                assert_eq!(proof.name, "entry_law");
                let [binding] = prepared.proof_plans(*declaration) else { panic!("ordinary binding"); };
                assert_eq!(binding.instance, None, "ordinary non-family binding");
                let conclusion = binding.plan.as_ref().expect("typed plan").conclusion;
                let address = SemanticExecutionAddress::ProofTerm { module: (&proof.source).into(),
                    proof: proof.name.clone(), ordinal: binding.region_ordinal(conclusion) };
                assert!(matches!(eval.flow(&address), SemanticLookup::Found(_)));
                let owner = prepared.materialize_proof_instance(*declaration, self.selected).unwrap_or_else(|error|
                    panic!("materialization Err({error:?}); selected={:?}; declaration={declaration}; source={:?}; static={address:?}",
                        self.selected, proof.source));
                assert!(owner.matches_prepared(prepared));
                let binding = owner.binding();
                assert_eq!(binding.instance.as_ref(), Some(self.selected));
                let conclusion = binding.plan.as_ref().expect("materialized typed plan").conclusion;
                let concrete = owner.address(binding.region_ordinal(conclusion)).expect("materialized conclusion");
                assert!(matches!(&concrete, SemanticExecutionAddress::InstantiatedProofTerm { instance, module, proof: name, .. }
                    if instance == self.selected && module == &member.module && name == &proof.name));
                assert!(matches!(eval.flow(&concrete), SemanticLookup::Found(_)));
                self.seen.push(row.activation);
            }
        }

        let source = SourceIdentity::new("project".into(), "fixture".into(), "ordinary.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool() other = fn { false };
            proof other_law for other() -> (out) ensures (!out) {}
            bool() entry = fn { true };
            proof entry_law for entry() -> (out) ensures (out) {}
            unit(bool) policy = fn(outcome) {
                core.require(outcome, {.stdout = ""; .stderr = "entry failed"; .code = 1; .files = [];});
            };
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let module = SemanticModuleId::from(&source);
        let select = |name: &str| {
            let id = SemanticBodyId { module: module.clone(), name: name.into() };
            let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed {name}"); };
            body.template_id().unwrap().instance(vec![]).unwrap()
        };
        let entry = select("entry");
        let policy = select("policy");
        let mut eval = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(graph) = eval.flow(&SemanticExecutionAddress::Callable(policy.template.clone()))
            else { panic!("prepared policy"); };
        let require_ordinal = graph.edges.iter().find_map(|edge| match edge.from {
            SemanticFlowPoint::AnalysisGate { occurrence, .. } => Some(occurrence), _ => None,
        }).expect("authored final require");
        let mut observer = Observe { selected: &entry, seen: Vec::new() };
        let SemanticLookup::Found(run) = eval.run_selected_check(&module, RootCoverage::MainFlowOnly, "Fixture",
            TargetMainSelection::Lowered { entry: &entry, final_policy: Some(TargetFinalPolicy {
                instance: &policy, require_ordinal,
            }) }, &mut observer).expect("target check") else { panic!("selected target"); };
        let [ctx] = run.roots.target_main.as_ref().expect("target flow").entry.as_slice() else { panic!("one entry"); };
        let SemanticLookup::Found(part) = &ctx.execution else { panic!("entry executed"); };
        assert_eq!(observer.seen.as_slice(), std::slice::from_ref(part.root_call.as_ref().unwrap().activation.id()));
        assert!(run.roots.is_closed());
        assert!(run.verdict.is_none(), "observing the prepared term does not verify an obligation");
    }

    #[test]
    fn target_policies_receive_only_the_return_of_their_selected_prepared_producer() {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "target.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            u8 status_seed = 19;
            unit(unit) base_policy = fn(_) {
                core.require(status_seed == 20, {.stdout = ""; .stderr = "base completion"; .code = 1; .files = [];});
            };
            unit(unit) dead_policy = fn(_) {
                if (status_seed == 20) {
                    core.require(true, {.stdout = ""; .stderr = "must be reached"; .code = 1; .files = [];});
                };
            };
            unit(unit) live_policy = fn(_) {
                core.require(status_seed == 19, {.stdout = ""; .stderr = "must be reached"; .code = 1; .files = [];});
            };
            bool() lowered_main = fn { status_seed == 20 };
            unit(bool) lowered_policy = fn(outcome) {
                core.require(outcome, {.stdout = ""; .stderr = "lowered completion"; .code = 1; .files = [];});
            };
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let module = SemanticModuleId::from(&source);
        let select = |name: &str| {
            let id = SemanticBodyId { module: module.clone(), name: name.into() };
            let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed {name}"); };
            body.template_id().unwrap().instance(vec![]).unwrap()
        };
        let base_policy = select("base_policy");
        let lowered_entry = select("lowered_main");
        let lowered_policy = select("lowered_policy");
        let mut observation = PreparedExecution::new(&prepared);
        let mut selected_policy = |instance: &SemanticInstanceId| {
            let root = SemanticExecutionAddress::Callable(instance.template.clone());
            let SemanticLookup::Found(graph) = observation.flow(&root) else { panic!("policy graph"); };
            graph.edges.iter().find_map(|edge| match edge.from {
                SemanticFlowPoint::AnalysisGate { occurrence, .. } => Some(occurrence), _ => None,
            }).expect("final typed require occurrence")
        };
        let base_require = selected_policy(&base_policy);
        let lowered_require = selected_policy(&lowered_policy);
        let cases = [
            (TargetMainSelection::BaseProcedure { final_policy: Some(TargetFinalPolicy {
                instance: &base_policy, require_ordinal: base_require,
            }) }, false, "base completion"),
            (TargetMainSelection::Lowered { entry: &lowered_entry, final_policy: Some(TargetFinalPolicy {
                instance: &lowered_policy, require_ordinal: lowered_require,
            }) }, true, "lowered completion"),
        ];
        for (selection, lowered, message) in cases {
            let mut interpreter = PreparedExecution::new(&prepared);
            let SemanticLookup::Found(result) = interpreter.run_selected_check(
                &module, RootCoverage::MainFlowOnly, "Fixture", selection, &mut NoDemands,
            ).expect("authored Check output") else { panic!("selected target"); };
            let flow = result.roots.target_main.expect("authenticated target flow");
            assert_eq!(!flow.entry.is_empty(), lowered);
            assert_eq!(&*flow.artifact, "Fixture");
            let [final_path] = flow.completion.as_slice() else { panic!("one real completion"); };
            let SemanticLookup::Found(final_execution) = &final_path.execution else { panic!("policy ABI"); };
            let [violation] = final_execution.contract_failures.as_slice() else { panic!("policy obligation"); };
            assert!(violation.trace.newest_first().any(|step| matches!(step, TraceStep::TargetCompletion { .. })));
            assert_eq!(violation.trace.newest_first().any(|step| matches!(step, TraceStep::TargetEntry { .. })), lowered);
            let Some(CheckVerdict::Failure(CheckFailure::Authored(output))) = result.verdict
                else { panic!("selected stage publishes its authored failure"); };
            assert_eq!(output.stderr, message);
        }

        let dead = select("dead_policy");
        let live = select("live_policy");
        let dead_ordinal = selected_policy(&dead);
        let live_ordinal = selected_policy(&live);
        for (final_policy, closed) in [
            (None, false),
            (Some(TargetFinalPolicy { instance: &dead, require_ordinal: dead_ordinal }), false),
            (Some(TargetFinalPolicy { instance: &live, require_ordinal: live_ordinal }), true),
        ] {
            let mut interpreter = PreparedExecution::new(&prepared);
            let SemanticLookup::Found(result) = interpreter.run_selected_check(
                &module, RootCoverage::MainFlowOnly, "Fixture",
                TargetMainSelection::BaseProcedure { final_policy }, &mut NoDemands,
            ).expect("compiled target output") else { panic!("target"); };
            assert_eq!(result.roots.is_closed(), closed);
            if closed { assert_eq!(result.verdict, Some(CheckVerdict::Success)); }
            else { assert!(result.verdict.is_none()); }
        }
    }
}
