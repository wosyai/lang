//! Root selection for Check. This is not an alternate typechecker or a
//! Build validation. Incomplete working partitions are not checker verdicts.

use super::{AuthoredCheckOutput, AuthoredOutputError, ContractFailure, EvaluationIds,
    ExecutionPartition, PreparedExecution, RegionInputs};
use super::super::{SemanticBodyId, SemanticLookup, SemanticModuleId, SemanticTemplateId};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RootCoverage {
    MainFlowOnly,
    Package,
}

pub struct AdditionalRoot {
    pub template: SemanticTemplateId,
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

impl CheckRoots {
    pub fn is_closed(&self) -> bool {
        self.missing_templates.is_empty()
            && matches!(&self.main, SemanticLookup::Found(main) if main.pending.is_empty())
            && self.additional.iter().all(|work|
                matches!(&work.execution, SemanticLookup::Found(run) if run.pending.is_empty()))
    }

    fn belongs_to(&self, prepared: &super::super::PreparedScalarProject) -> bool {
        matches!(&self.main, SemanticLookup::Found(main) if main.matches_prepared(prepared))
            && self.additional.iter().all(|work|
                matches!(&work.execution, SemanticLookup::Found(run) if run.matches_prepared(prepared)))
    }

    fn violations(&self) -> impl Iterator<Item = &ContractFailure> {
        let main = match &self.main { SemanticLookup::Found(run) => Some(run), _ => None };
        let additional = self.additional.iter().filter_map(|work| match &work.execution {
            SemanticLookup::Found(run) => Some(run), _ => None,
        });
        main.into_iter().chain(additional).flat_map(|execution| &execution.contract_failures)
    }
}

impl PreparedExecution<'_> {
    /// Read the one available Check verdict at a fully closed checkpoint.
    /// A missing verdict remains work for the kernel, never a public
    /// "inconclusive" result or permission to report success.
    pub fn finish_check(&mut self, roots: &CheckRoots, resolver: &dyn RegionInputs)
        -> Result<Option<CheckVerdict>, AuthoredOutputError>
    {
        if !roots.is_closed() || resolver.has_open_check_obligations() { return Ok(None); }
        if !roots.belongs_to(self.prepared) { return Err(AuthoredOutputError::MismatchedPreparedSnapshot); }
        if let Some(first) = resolver.check_diagnostics().iter()
            .find(|row| row.severity == crate::DiagnosticSeverity::Error)
        {
            return Ok(Some(CheckVerdict::Failure(CheckFailure::Diagnostic(first.clone()))));
        }
        Ok(self.finish_closed_contracts(roots)?.map(|result| match result {
            ClosedContracts::NoViolation => CheckVerdict::Success,
            ClosedContracts::FirstViolation(output) => CheckVerdict::Failure(CheckFailure::Authored(output)),
        }))
    }

    /// The orchestration layer calls this after a complete work partition.
    /// `None` is internal work, not a third public semantic result.
    pub fn finish_closed_contracts(&mut self, roots: &CheckRoots)
        -> Result<Option<ClosedContracts>, AuthoredOutputError>
    {
        if !roots.is_closed() { return Ok(None); }
        if !roots.belongs_to(self.prepared) { return Err(AuthoredOutputError::MismatchedPreparedSnapshot); }
        let mut failures = roots.violations();
        let Some(first) = failures.next() else { return Ok(Some(ClosedContracts::NoViolation)); };
        let trace = first.trace.steps();
        let same = std::iter::once(first).chain(failures.filter(|other|
            other.root == first.root && other.occurrence == first.occurrence && other.kind == first.kind
            && other.trace.steps() == trace)).collect::<Vec<_>>();
        self.materialize_authored_output(&same).map(|output| Some(ClosedContracts::FirstViolation(output)))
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
        // Only concrete invocations from the distributed main cover a
        // callable's real contexts. An additional root does not make a
        // neighboring unused function disappear from the root inventory.
        let used: BTreeSet<_> = main.into_iter().flat_map(|run| &run.calls)
            .map(|call| call.activation.target.template.clone()).collect();
        let startup = main.map_or(&[][..], |run| run.returns.as_slice());
        for body in callables {
            let SemanticLookup::Found(templates) = self.callable_templates(body.clone()) else {
                result.missing_templates.push(body);
                continue;
            };
            for template in templates {
                if used.contains(&template) { continue; }
                if startup.is_empty() {
                    let execution = self.partition_symbolic_from(&template, None, &mut ids, resolver);
                    result.additional.push(AdditionalRoot { template, startup_outcome: None, execution });
                } else {
                    for (position, snapshot) in startup.iter().enumerate() {
                        let execution = self.partition_symbolic_from(&template, Some(snapshot), &mut ids, resolver);
                        result.additional.push(AdditionalRoot {
                            template: template.clone(), startup_outcome: Some(position), execution,
                        });
                    }
                }
            }
        }
        SemanticLookup::Found(result)
    }
}
