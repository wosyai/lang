//! Structural provenance for refinement. Concrete/symbolic values and
//! activation IDs do not enter this key, and it is not a replay file.

use super::{ArrayIndex, Condition, Difference, PathCondition, Relation, Term};
use num_bigint::BigInt;
use super::super::{SemanticAssignmentSite, SemanticExecutionAddress, SemanticFlowEdge, SemanticInstanceId, SemanticModuleId, SemanticSymbolId, SemanticTemplateId, SemanticType};
use std::sync::Arc;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TraceStep {
    ProvenNonReturn { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticInstanceId },
    ParametricNonReturn { caller: SemanticExecutionAddress, occurrence: usize, template: SemanticTemplateId,
        type_arguments: Arc<[SemanticType]> },
    /// Compact receipt for the same deterministic call/return corridor
    /// repeated at each index. Extent is not a concrete structural choice
    /// until the report selects and constrains one exact call count.
    ExactGenerator { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticInstanceId, extent: ArrayIndex },
    ExactInduction { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticInstanceId, repeat_count: Option<Term> },
    ConditionalReturn { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticInstanceId },
    Contract { root: SemanticExecutionAddress, occurrence: usize, kind: super::Contract },
    TargetEntry { startup: SemanticModuleId, target: SemanticInstanceId },
    TargetCompletion { producer: SemanticExecutionAddress, policy: SemanticInstanceId },
    TargetRequirementSatisfied { root: SemanticExecutionAddress, occurrence: usize },
    Dispatch { from: SemanticModuleId, item: usize, into: SemanticModuleId },
    Branch { root: SemanticExecutionAddress, edge: SemanticFlowEdge },
    Call { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticInstanceId },
    ParametricCall { caller: SemanticExecutionAddress, occurrence: usize, template: SemanticTemplateId,
        type_arguments: Arc<[SemanticType]> },
    CompoundCall { caller: SemanticExecutionAddress, site: SemanticAssignmentSite, lane: usize, target: SemanticInstanceId },
    CompoundReturn { caller: SemanticExecutionAddress, site: SemanticAssignmentSite, lane: usize },
    AllocationCall { caller: SemanticExecutionAddress, block: usize, item: usize,
        target: SemanticExecutionAddress, type_arguments: Arc<[SemanticType]> },
    AllocationReturn { caller: SemanticExecutionAddress, block: usize, item: usize },
    FieldAllocationCall { caller: SemanticExecutionAddress, literal: usize, position: usize, operand: usize,
        target: SemanticExecutionAddress, type_arguments: Arc<[SemanticType]> },
    FieldAllocationReturn { caller: SemanticExecutionAddress, literal: usize, position: usize, operand: usize },
    CheckedAccessCall { caller: SemanticExecutionAddress, occurrence: usize, target: SemanticInstanceId },
    CheckedAccessReturn { caller: SemanticExecutionAddress, occurrence: usize },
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
            (Self::ExactInduction { caller: left, occurrence: a, target: first, repeat_count: Some(_) },
             Self::ExactInduction { caller: right, occurrence: b, target: second, repeat_count: Some(_) }) =>
                left == right && a == b && first == second,
            _ => self == other,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum TraceCount<'a> {
    Generated(&'a ArrayIndex),
    Inductive(&'a Term),
}

impl TraceCount<'_> {
    pub(super) fn bounds(self, path: &PathCondition) -> super::IntegerBounds {
        match self {
            Self::Generated(extent) => extent.bounds(path),
            Self::Inductive(extent) => path.integers().bounds(extent),
        }
    }

    pub(super) fn refine(self, path: &PathCondition, relation: Relation, count: &BigInt)
        -> Option<Vec<PathCondition>>
    {
        let bounds = self.bounds(path);
        let delta = super::IntegerBounds {
            low: bounds.low.map(|low| low - count),
            high: bounds.high.map(|high| high - count),
        };
        if let Some(truth) = delta.decide_zero(relation) {
            return Some(if truth { vec![path.clone()] } else { Vec::new() });
        }
        let condition = match self {
            Self::Generated(extent) => extent.against_constant(path, count, relation)?,
            Self::Inductive(extent) => Condition::Compare(
                Difference::new(extent.clone(), Term::constant(count.clone())), relation),
        };
        Some(path.refine(&condition, true))
    }
}

#[derive(Clone, Default)]
pub struct PathTrace(Option<Arc<TraceNode>>);

struct TraceNode {
    prior: Option<Arc<TraceNode>>,
    step: TraceStep,
    depth: usize,
}

impl PathTrace {
    pub(crate) fn push(&mut self, step: TraceStep) {
        let depth = self.0.as_ref().map_or(1, |node| node.depth + 1);
        self.0 = Some(Arc::new(TraceNode { prior: self.0.take(), step, depth }));
    }

    pub(super) fn could_extend_to(&self, later: &Self) -> bool {
        let Some(prefix) = self.0.as_deref() else { return true; };
        let Some(end) = later.0.as_deref() else { return false; };
        let Some(suffix) = end.depth.checked_sub(prefix.depth) else { return false; };
        let right = ancestors(Some(end)).nth(suffix);
        same_prefix(Some(prefix), right)
    }

    pub(super) fn same_structure(&self, other: &Self) -> bool {
        same_prefix(self.0.as_deref(), other.0.as_deref())
    }

    pub(super) fn newest_first(&self) -> impl Iterator<Item = &TraceStep> {
        ancestors(self.0.as_deref()).map(|node| &node.step)
    }

    /// Exact repeated corridors in newest-first order. None is a
    /// summary whose concrete execution shape has not been established.
    pub(super) fn repetitions(&self) -> impl Iterator<Item = Option<(TraceCount<'_>, u8)>> {
        self.newest_first().filter_map(|step| match step {
            TraceStep::ExactGenerator { extent, .. } => Some(Some((TraceCount::Generated(extent), 1))),
            TraceStep::ExactInduction { repeat_count, .. } => Some(repeat_count.as_ref().map(|count| (TraceCount::Inductive(count), 0))),
            _ => None,
        })
    }

    pub(super) fn proves_repetition_counts(&self, path: &PathCondition, chosen: &[BigInt]) -> bool {
        let mut chosen = chosen.iter().rev();
        self.repetitions().all(|item| {
            let (Some((extent, minimum)), Some(count)) = (item, chosen.next()) else { return false; };
            count >= &minimum.into()
                && extent.refine(path, Relation::Ne, count).is_some_and(|rows| rows.is_empty())
        }) && chosen.next().is_none()
    }

    /// A report's path identity contains exact corridor counts, not the
    /// incidental symbolic names used to establish those counts.
    pub(super) fn exact_repetition_counts(&self, path: &super::PathCondition)
        -> Option<Vec<num_bigint::BigInt>>
    {
        self.repetitions().map(|item| {
            let (term, minimum) = item?;
            let bounds = term.bounds(path);
            let number = bounds.low?;
            (number >= minimum.into() && bounds.high.as_ref() == Some(&number)).then_some(number)
        }).collect()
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

fn ancestors(node: Option<&TraceNode>) -> impl Iterator<Item = &TraceNode> {
    std::iter::successors(node, |node| node.prior.as_deref())
}

fn same_prefix(mut left: Option<&TraceNode>, mut right: Option<&TraceNode>) -> bool {
    loop {
        match (left, right) {
            (None, None) => return true,
            (Some(a), Some(b)) if std::ptr::eq(a, b) => return true,
            (Some(a), Some(b)) if a.depth == b.depth && a.step.same_structure(&b.step) => {
                left = a.prior.as_deref();
                right = b.prior.as_deref();
            }
            _ => return false,
        }
    }
}

impl Drop for PathTrace {
    fn drop(&mut self) {
        // Long unique traces must not recurse through Rust's call stack on
        // destruction. A shared tail remains owned by another branch.
        let mut next = self.0.take();
        while let Some(link) = next {
            // Every Drop follows this path. If another thread is releasing
            // the same shared tail, exactly one of their into_inner calls
            // obtains the next node and keeps draining iteratively.
            let Some(node) = Arc::into_inner(link) else { break; };
            next = node.prior;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::{PathCondition, Variable};
    use crate::{SemanticBodyId, SemanticTemplateId};
    use wosy_syntax::SourceIdentity;

    #[test]
    fn equal_report_counts_do_not_require_the_same_symbolic_term() {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "generator.w".into(), "r1".into());
        let module = SemanticModuleId::from(&source);
        let template = SemanticTemplateId {
            function: SemanticBodyId { module: module.clone(), name: "factory".into() },
            generic_arity: 0,
            signature: SemanticType::Callable { outputs: Vec::new(), parameters: Vec::new() },
        };
        let target = template.instance(vec![]).unwrap();
        let make = |extent: Term| {
            let mut trace = PathTrace::default();
            trace.push(TraceStep::ExactGenerator { caller: SemanticExecutionAddress::ModuleInitialization(module.clone()),
                occurrence: 7, target: target.clone(), extent: extent.into() });
            trace
        };
        let first = Term::variable(Variable(101));
        let second = Term::variable(Variable(102));
        let a = make(first.clone());
        let b = make(second.clone());
        assert!(a.same_structure(&b));
        assert_ne!(a.steps(), b.steps());
        let domain = PathCondition::default();
        let a_counts = a.exact_repetition_counts(&domain.constrain_integer(&first, 5, 5).unwrap());
        assert_eq!(a_counts, b.exact_repetition_counts(&domain.constrain_integer(&second, 5, 5).unwrap()));
        assert_ne!(a_counts, b.exact_repetition_counts(&domain.constrain_integer(&second, 6, 6).unwrap()));
        assert!(b.exact_repetition_counts(&domain.constrain_integer(&second, 5, 6).unwrap()).is_none());
    }
}
