//! Structural provenance for refinement. Concrete/symbolic values and
//! activation IDs do not enter this key, and it is not a replay file.

use super::super::{SemanticExecutionAddress, SemanticFlowEdge, SemanticInstanceId, SemanticModuleId, SemanticSymbolId, SemanticType};
use std::sync::Arc;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TraceStep {
    ProvenNonReturn { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticInstanceId },
    ExactInduction { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticInstanceId },
    ConditionalReturn { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticInstanceId },
    Contract { root: SemanticExecutionAddress, occurrence: usize, kind: super::Contract },
    Dispatch { from: SemanticModuleId, item: usize, into: SemanticModuleId },
    Branch { root: SemanticExecutionAddress, edge: SemanticFlowEdge },
    Call { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticInstanceId },
    External { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticSymbolId },
    LexicalCall { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticExecutionAddress,
        type_arguments: Arc<[SemanticType]> },
    Return { caller: SemanticExecutionAddress, occurrence: usize },
}

#[derive(Clone, Default)]
pub struct PathTrace(Option<Arc<TraceNode>>);

struct TraceNode {
    prior: Option<Arc<TraceNode>>,
    step: TraceStep,
}

impl PathTrace {
    pub(crate) fn push(&mut self, step: TraceStep) {
        self.0 = Some(Arc::new(TraceNode { prior: self.0.take(), step }));
    }

    pub(super) fn could_extend_to(&self, later: &Self) -> bool {
        let before = self.steps();
        let after = later.steps();
        after.starts_with(&before)
    }

    pub fn steps(&self) -> Vec<&TraceStep> {
        let mut reversed = Vec::new();
        let mut next = self.0.as_deref();
        while let Some(node) = next {
            reversed.push(&node.step);
            next = node.prior.as_deref();
        }
        reversed.reverse();
        reversed
    }
}

impl Drop for PathTrace {
    fn drop(&mut self) {
        // Long unique traces must not recurse through Rust's call stack on
        // destruction. A shared tail remains owned by another branch.
        let mut next = self.0.take();
        while let Some(link) = next {
            match Arc::try_unwrap(link) {
                Ok(node) => next = node.prior,
                Err(_) => break,
            }
        }
    }
}
