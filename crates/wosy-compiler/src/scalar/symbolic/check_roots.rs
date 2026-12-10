//! Root selection for Check. This is not an alternate typechecker or a
//! Build validation. Incomplete working partitions are not checker verdicts.

use super::{AuthoredCheckOutput, AuthoredOutputError, ContractFailure, EvaluationIds,
    ExecutionPartition, PreparedExecution, RegionInputs};
use super::super::{
    SemanticBodyId, SemanticClosureSite, SemanticExecutionAddress, SemanticFlowPoint, SemanticInvocationTarget,
    SemanticNode, SemanticOperation, SemanticStorageFact, SemanticSymbolKind,
    SemanticLookup, SemanticModuleId, SemanticTemplateId,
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

pub struct RootContext {
    pub startup_outcome: Option<usize>,
    pub execution: SemanticLookup<ExecutionPartition>,
}

pub struct CheckRoots {
    pub main: SemanticLookup<ExecutionPartition>,
    pub additional: Vec<AdditionalRoot>,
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
    pub fn is_closed(&self) -> bool {
        self.missing_templates.is_empty()
            && !self.violations().any(|row| uses_unexpanded_summary(row))
            && matches!(&self.main, SemanticLookup::Found(main) if main.pending.is_empty() && !main.is_proof_conditioned())
            && self.additional.iter().flat_map(|work| &work.contexts).all(|context|
                matches!(&context.execution, SemanticLookup::Found(run) if run.pending.is_empty() && !run.is_proof_conditioned()))
    }

    fn belongs_to(&self, prepared: &super::super::PreparedScalarProject) -> bool {
        matches!(&self.main, SemanticLookup::Found(main) if main.matches_prepared(prepared))
            && self.additional.iter().flat_map(|work| &work.contexts).all(|context|
                matches!(&context.execution, SemanticLookup::Found(run) if run.matches_prepared(prepared)))
    }

    fn partitions(&self) -> impl Iterator<Item = &ExecutionPartition> {
        let main = match &self.main { SemanticLookup::Found(run) => Some(run), _ => None };
        let additional = self.additional.iter().flat_map(|work| &work.contexts).filter_map(|context| match &context.execution {
            SemanticLookup::Found(run) => Some(run), _ => None,
        });
        main.into_iter().chain(additional)
    }

    fn violations(&self) -> impl Iterator<Item = &ContractFailure> {
        self.partitions().flat_map(|execution| &execution.contract_failures)
    }

    fn ready_witness(&self) -> Option<&ContractFailure> {
        self.partitions().find_map(|execution| execution.contract_failures.iter().find(|witness|
            !uses_unexpanded_summary(witness)
                && generator_counts(witness).is_some()
                && !execution.pending.iter().any(|open| open.trace.could_extend_to(&witness.trace))))
    }

}

fn uses_unexpanded_summary(witness: &ContractFailure) -> bool {
    witness.trace.steps().iter().any(|step| matches!(step, super::TraceStep::ExactInduction { .. }))
}

fn generator_extents(trace: &super::PathTrace) -> Vec<super::Term> {
    trace.steps().into_iter().filter_map(|step| match step {
        super::TraceStep::ExactGenerator { extent, .. } => Some(extent.clone()),
        _ => None,
    }).collect()
}

/// Selecting an actual iteration count chooses a structural path, not
/// concrete values for the otherwise unconstrained selected state. Each
/// subsequent family is constrained in the already narrowed feasible cell.
fn generator_counts(row: &ContractFailure) -> Option<Vec<num_bigint::BigInt>> {
    let mut path = row.path.clone();
    let mut counts = Vec::new();
    for extent in generator_extents(&row.trace) {
        let count = path.integers().bounds(&extent).low?;
        if count <= num_bigint::BigInt::ZERO { return None; }
        path = path.constrain_integer(&extent, count.clone(), count.clone())?;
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
        let _prior_session = self.take_reads();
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
        // Each diagnostic here is already a refuted proof obligation.
        // Open unrelated proofs cannot turn this counterexample into success.
        if let Some(first) = resolver.check_diagnostics().iter()
            .find(|row| row.severity == crate::DiagnosticSeverity::Error)
        {
            let span = first.labels.iter().find(|label| label.kind == crate::DiagnosticLabelKind::Primary)
                .map(|label| label.span.clone());
            return Ok((Some(CheckVerdict::Failure(CheckFailure::Diagnostic(first.clone()))), span));
        }
        // Similarly, a concrete check failure does not need to finish an
        // unrelated call. Wait if unfinished work can still affect the
        // precision of this same structural report.
        if let Some(first) = roots.ready_witness() {
            let output = self.output_for_structural_path(roots, first)?;
            let span = match self.location(&first.root, first.occurrence) {
                SemanticLookup::Found(span) => Some(span), _ => None,
            };
            return Ok((Some(CheckVerdict::Failure(CheckFailure::Authored(output))), span));
        }
        if !roots.is_closed() || resolver.has_open_check_obligations() { return Ok((None, None)); }
        if !roots.belongs_to(self.prepared) { return Err(AuthoredOutputError::MismatchedPreparedSnapshot); }
        Ok((Some(CheckVerdict::Success), None))
    }

    fn output_for_structural_path(&mut self, roots: &CheckRoots, first: &ContractFailure)
        -> Result<AuthoredCheckOutput, AuthoredOutputError>
    {
        let counts = generator_counts(first).ok_or(AuthoredOutputError::StateNotRefined)?;
        let same = roots.violations().filter(|other|
            other.root == first.root && other.occurrence == first.occurrence && other.kind == first.kind
            && other.trace.same_structure(&first.trace));
        if counts.is_empty() {
            return self.materialize_authored_output(&same.collect::<Vec<_>>());
        }
        let rows = same.filter_map(|other| {
            let mut path = other.path.clone();
            let extents = generator_extents(&other.trace);
            if counts.len() != extents.len() { return None; }
            for (extent, count) in extents.into_iter().zip(&counts) {
                path = path.constrain_integer(&extent, count.clone(), count.clone())?;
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
        let Some(first) = roots.violations().next() else { return Ok(Some(ClosedContracts::NoViolation)); };
        self.output_for_structural_path(roots, first).map(|output| Some(ClosedContracts::FirstViolation(output)))
    }

    pub fn check_roots(
        &mut self, root: &SemanticModuleId, coverage: RootCoverage, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<CheckRoots> {
        let mut ids = EvaluationIds::default();
        let main = self.partition_target_with_ids(root, &mut ids, resolver);
        let mut result = CheckRoots { main, additional: Vec::new(), missing_templates: Vec::new() };
        if coverage == RootCoverage::MainFlowOnly { return SemanticLookup::Found(result); }

        let SemanticLookup::Found(callables) = self.package_callables(root) else {
            return SemanticLookup::Unavailable;
        };
        let main = match &result.main { SemanticLookup::Found(main) => Some(main), _ => None };
        let mut used = main.into_iter().flat_map(|run| &run.calls)
            .filter_map(|call| Some(call.activation.target.nominal()?.template.clone())).collect::<BTreeSet<_>>();
        let startup = main.map_or(&[][..], |run| run.returns.as_slice());
        let mut candidates = BTreeSet::new();
        for body in callables {
            let SemanticLookup::Found(templates) = self.callable_templates(body.clone()) else {
                result.missing_templates.push(body);
                continue;
            };
            candidates.extend(templates.into_iter().filter(|template| !used.contains(template)));
        }
        let dependency_order = self.root_order(&candidates);
        for template in dependency_order {
            if used.contains(&template) { continue; }
            let mut contexts = Vec::new();
            for (start, snapshot) in startup.iter().enumerate().map(|(index, value)| (Some(index), Some(value)))
                .chain(startup.is_empty().then_some((None, None)))
            {
                let executions = self.partition_symbolic_domains_from(&template, snapshot, &mut ids, resolver);
                match executions {
                    SemanticLookup::Found(executions) => contexts.extend(executions.into_iter().map(|execution|
                        RootContext { startup_outcome: start, execution: SemanticLookup::Found(execution) })),
                    SemanticLookup::Absent => contexts.push(RootContext { startup_outcome: start, execution: SemanticLookup::Absent }),
                    SemanticLookup::Unavailable => contexts.push(RootContext { startup_outcome: start, execution: SemanticLookup::Unavailable }),
                    SemanticLookup::AmbiguousModule => contexts.push(RootContext { startup_outcome: start, execution: SemanticLookup::AmbiguousModule }),
                }
            }
            // A static edge informs order only. Only an actual reachable,
            // selected invocation can remove a candidate's arbitrary root.
            used.extend(contexts.iter().filter_map(|ctx| match &ctx.execution {
                SemanticLookup::Found(run) => Some(&run.calls), _ => None,
            }).flatten().filter_map(|call| Some(call.activation.target.nominal()?.template.clone())));
            result.additional.push(AdditionalRoot { template, contexts });
        }
        SemanticLookup::Found(result)
    }

    fn root_order(&mut self, available: &BTreeSet<SemanticTemplateId>) -> Vec<SemanticTemplateId> {
        let mut graph = BTreeMap::new();
        for caller in available {
            let mut targets = BTreeSet::new();
            let mut lexical_regions = vec![SemanticExecutionAddress::Callable(caller.clone())];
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
                            let template = match call.target {
                                SemanticInvocationTarget::Instance(target) => target.template,
                                SemanticInvocationTarget::Template { target, .. } => target,
                                _ => continue,
                            };
                            if available.contains(&template) { targets.insert(template); }
                        }
                        SemanticFlowPoint::Execute(SemanticNode::Expression(occurrence)) => {
                            let SemanticLookup::Found(op) = self.operation(&root, occurrence) else { continue; };
                            if op.operation == SemanticOperation::ConstructCallable {
                                lexical_regions.extend(super::prepared::closure_address(&root,
                                    SemanticClosureSite::Literal { occurrence }));
                            } else if matches!(op.operation, SemanticOperation::ReadName | SemanticOperation::ReadMember) {
                                let SemanticLookup::Found(SemanticStorageFact::Module(symbol)) =
                                    self.storage(&root, occurrence) else { continue; };
                                if symbol.kind != SemanticSymbolKind::Function { continue; }
                                let nominal = SemanticBodyId { module: symbol.module, name: symbol.name };
                                let SemanticLookup::Found(templates) = self.callable_templates(nominal) else { continue; };
                                targets.extend(templates.into_iter().filter(|template| available.contains(template)));
                            }
                        }
                        SemanticFlowPoint::Item { block, item } if matches!(
                            self.local_closure_binding(&root, block, item), SemanticLookup::Found(_)
                        ) => lexical_regions.extend(super::prepared::closure_address(&root,
                            SemanticClosureSite::LocalFunction { block, item })),
                        _ => {},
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
