//! Structural provenance for refinement. Concrete/symbolic values and
//! activation IDs do not enter this key, and it is not a replay file.

use super::Term;
use super::super::{SemanticExecutionAddress, SemanticFlowEdge, SemanticInstanceId, SemanticModuleId, SemanticSymbolId, SemanticType};
use std::sync::Arc;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TraceStep {
    ProvenNonReturn { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticInstanceId },
    /// Compact receipt for the same deterministic call/return corridor
    /// repeated at each index. Extent is not a concrete structural choice
    /// until the report selects and constrains one exact call count.
    ExactGenerator { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticInstanceId, extent: Term },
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

impl TraceStep {
    fn same_structure(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::ExactGenerator { caller: left, occurrence: a, target: first, .. },
             Self::ExactGenerator { caller: right, occurrence: b, target: second, .. }) =>
                left == right && a == b && first == second,
            _ => self == other,
        }
    }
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
        before.len() <= after.len() && before.iter().zip(&after).all(|(a, b)| a.same_structure(b))
    }

    pub(super) fn same_structure(&self, other: &Self) -> bool {
        let a = self.steps();
        let b = other.steps();
        a.len() == b.len() && a.iter().zip(&b).all(|(a, b)| a.same_structure(b))
    }

    pub(super) fn newest_first(&self) -> impl Iterator<Item = &TraceStep> {
        std::iter::successors(self.0.as_deref(), |node| node.prior.as_deref()).map(|node| &node.step)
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
