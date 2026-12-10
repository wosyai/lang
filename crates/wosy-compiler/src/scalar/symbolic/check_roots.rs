//! Root selection for Check. This is not an alternate typechecker or a
//! Build validation. Incomplete working partitions are not checker verdicts.

use super::{EvaluationIds, ExecutionPartition, PreparedExecution, RegionInputs};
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

impl PreparedExecution<'_> {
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
