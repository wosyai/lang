//! Root selection for Check. This is not an alternate typechecker or a
//! Build validation. Incomplete working partitions are not checker verdicts.

use super::{AuthoredCheckOutput, AuthoredOutputError, ContractFailure, EvaluationIds,
    ClosedReturn, ExecutionPartition, PreparedExecution, RegionInputs};
use super::super::{
    CoreOperationId, SemanticBodyId, SemanticClosureSite, SemanticExecutionAddress, SemanticFlowPoint, SemanticInvocationTarget,
    SemanticNode, SemanticOperation, SemanticStorageFact, SemanticSymbolKind,
    SemanticLookup, SemanticModuleId, SemanticSymbolId, SemanticTemplateId, SemanticType,
};
use std::collections::{BTreeMap, BTreeSet};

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

pub struct CheckRoots {
    pub main: SemanticLookup<ExecutionPartition>,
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
    fn root_contexts(&self) -> impl Iterator<Item = &RootContext> {
        self.additional.iter().flat_map(|work| &work.contexts)
            .chain(self.additional_bindings.iter().flat_map(|work| &work.contexts))
    }

    pub fn is_closed(&self) -> bool {
        self.missing_templates.is_empty()
            && !self.violations().any(|row| uses_unexpanded_summary(row))
            && matches!(&self.main, SemanticLookup::Found(main) if main.pending.is_empty() && !main.is_proof_conditioned())
            && self.root_contexts().all(|context|
                matches!(&context.execution, SemanticLookup::Found(run) if run.pending.is_empty() && !run.is_proof_conditioned()))
    }

    fn belongs_to(&self, prepared: &super::super::PreparedScalarProject) -> bool {
        matches!(&self.main, SemanticLookup::Found(main) if main.matches_prepared(prepared))
            && self.root_contexts().all(|context|
                matches!(&context.execution, SemanticLookup::Found(run) if run.matches_prepared(prepared)))
    }

    fn partitions(&self) -> impl Iterator<Item = &ExecutionPartition> {
        let main = match &self.main { SemanticLookup::Found(run) => Some(run), _ => None };
        let additional = self.root_contexts().filter_map(|context| match &context.execution {
            SemanticLookup::Found(run) => Some(run), _ => None,
        });
        main.into_iter().chain(additional)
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

    fn ready_witness(&self) -> Option<(&ExecutionPartition, &ContractFailure)> {
        self.partitions().filter(|execution| !execution.contract_failures.is_empty() && !self.has_missing_sibling(execution))
            .find_map(|execution| execution.contract_failures.iter().find(|witness|
            !uses_unexpanded_summary(witness)
                && structural_counts(witness).is_some()
                && !self.partitions().filter(|other| execution.same_structural_root(other)).any(|sibling|
                    sibling.pending.iter().any(|open| open.trace.could_extend_to(&witness.trace))))
            .map(|witness| (execution, witness)))
    }

}

fn uses_unexpanded_summary(witness: &ContractFailure) -> bool {
    witness.trace.repetitions().any(|step| step.is_none())
}

fn repeated_corridors(trace: &super::PathTrace) -> Option<Vec<(&super::Term, u8)>> {
    let mut terms = trace.repetitions().collect::<Option<Vec<_>>>()?;
    terms.reverse();
    Some(terms)
}

/// Choosing the exact counts materializes one structural path without
/// forcing arbitrary concrete values for the requested output state.
fn structural_counts(row: &ContractFailure) -> Option<Vec<num_bigint::BigInt>> {
    let mut path = row.path.clone();
    let mut counts = Vec::new();
    for (extent, minimum) in repeated_corridors(&row.trace)? {
        let count = path.integers().bounds(extent).low?;
        if count < minimum.into() { return None; }
        path = path.constrain_integer(extent, count.clone(), count.clone())?;
        counts.push(count);
    }
    Some(counts)
}

impl PreparedExecution<'_> {
    /// Use the same resolver for evaluation, evidence refinement and
    /// diagnostics. A resolver from another run cannot certify these roots.
    pub(crate) fn run_check(
        &mut self, root: &SemanticModuleId, coverage: RootCoverage, resolver: &mut dyn RegionInputs,
    ) -> Result<SemanticLookup<CheckRun>, AuthoredOutputError> {
        self.use_check_policy_scope();
        let roots = match self.check_roots(root, coverage, resolver) {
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
        if let Some((execution, first)) = roots.ready_witness() {
            let output = self.output_for_structural_path(roots, execution, first)?;
            let span = match self.location(&first.root, first.occurrence) {
                SemanticLookup::Found(span) => Some(span), _ => None,
            };
            return Ok((Some(CheckVerdict::Failure(CheckFailure::Authored(output))), span));
        }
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

    fn output_for_structural_path(&mut self, roots: &CheckRoots, execution: &ExecutionPartition, first: &ContractFailure)
        -> Result<AuthoredCheckOutput, AuthoredOutputError>
    {
        let counts = structural_counts(first).ok_or(AuthoredOutputError::StateNotRefined)?;
        let same = roots.partitions().filter(|other| execution.same_structural_root(other))
            .flat_map(|other| &other.contract_failures).filter(|other|
            other.root == first.root && other.occurrence == first.occurrence && other.kind == first.kind
            && other.trace.same_structure(&first.trace));
        if counts.is_empty() {
            return self.materialize_authored_output(&same.collect::<Vec<_>>());
        }
        let rows = same.filter_map(|other| {
            let mut path = other.path.clone();
            let extents = repeated_corridors(&other.trace)?;
            if counts.len() != extents.len() { return None; }
            for ((extent, minimum), count) in extents.into_iter().zip(&counts) {
                if count < &minimum.into() { return None; }
                path = path.constrain_integer(extent, count.clone(), count.clone())?;
            }
            Some(ContractFailure { root: other.root.clone(), occurrence: other.occurrence, kind: other.kind,
                path, trace: other.trace.clone(), output: other.output.clone() })
        }).collect::<Vec<_>>();
        self.materialize_authored_output(&rows.iter().collect::<Vec<_>>())
    }

    /// The orchestration layer calls this after a complete work partition.
    /// `None` is internal work, not a third public semantic result.
    pub fn finish_closed_contracts(&mut self, roots: &CheckRoots)
        -> Result<Option<ClosedContracts>, AuthoredOutputError>
    {
        if !roots.is_closed() { return Ok(None); }
        if !roots.belongs_to(self.prepared) { return Err(AuthoredOutputError::MismatchedPreparedSnapshot); }
        let Some((execution, first)) = roots.ready_witness() else {
            return Ok(if roots.violations().next().is_some() { None } else { Some(ClosedContracts::NoViolation) });
        };
        self.output_for_structural_path(roots, execution, first).map(|output| Some(ClosedContracts::FirstViolation(output)))
    }

    pub fn check_roots(
        &mut self, root: &SemanticModuleId, coverage: RootCoverage, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<CheckRoots> {
        self.use_check_policy_scope();
        let mut ids = EvaluationIds::default();
        let main = self.partition_target_with_ids(root, &mut ids, resolver);
        let mut result = CheckRoots { main, additional: Vec::new(), additional_bindings: Vec::new(), missing_templates: Vec::new() };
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
        let mut used = main.into_iter().flat_map(ExecutionPartition::used_templates)
            .cloned().collect::<BTreeSet<_>>();
        let mut used_bindings = main.into_iter().flat_map(ExecutionPartition::used_callable_bindings)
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
        let SemanticLookup::Found(flow) = self.flow(&root) else { return false; };
        let mut seen = std::collections::HashSet::new();
        flow.edges.iter().flat_map(|edge| [edge.from, edge.to]).chain([flow.entry, flow.completion])
            .filter(|point| seen.insert(*point)).all(|point| match point {
            SemanticFlowPoint::Enter(_) | SemanticFlowPoint::Leave(_) | SemanticFlowPoint::Item { .. }
            | SemanticFlowPoint::Terminal => true,
            SemanticFlowPoint::SelectInvocation { occurrence } =>
                matches!(self.invocation(&root, occurrence), SemanticLookup::Found(invocation)
                    if matches!(invocation.target, SemanticInvocationTarget::Core(CoreOperationId::SizeOf | CoreOperationId::AlignOf))),
            SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal)) =>
                matches!(self.operation(&root, ordinal), SemanticLookup::Found(operation)
                    if !matches!(operation.operation, SemanticOperation::Assign(_)
                            | SemanticOperation::ConstructCallable | SemanticOperation::GenerateArray)
                        && !matches!(operation.operation, SemanticOperation::Binary(operator)
                            if crate::scalar::integer_mode_policy::binary_policy(operator).is_some())),
            _ => false,
        })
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
                let SemanticLookup::Found(flow) = self.flow(&root) else { continue; };
                let mut seen = std::collections::HashSet::new();
                for point in flow.edges.iter().flat_map(|edge| [edge.from, edge.to])
                    .filter(|point| seen.insert(*point))
                {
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
