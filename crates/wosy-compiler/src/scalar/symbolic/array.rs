//! Pure value projection of a fully initialized array literal. General array
//! storage is separate from this immutable authored input.

use super::{ArrayCells, ArrayInstance, Condition, Difference, PathCondition, Relation, Term, Value};
use super::cells::{ArrayInitial, WriteHistory};
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct InitializedArray { elements: Arc<[Value]>, writes: WriteHistory }

/// Array storage with authored runtime extent. No vector of that extent is
/// allocated by the checker. Contents are read from the sparse write history.
#[derive(Clone, Debug)]
pub struct SparseArray {
    pub extent: Term,
    pub cells: ArrayCells,
}

impl SparseArray {
    pub fn unwritten(instance: ArrayInstance, element: super::super::SemanticType, extent: Term) -> Self {
        Self { extent, cells: ArrayCells::unwritten(instance, element) }
    }

    pub(super) fn complete_input(instance: ArrayInstance, element: super::super::SemanticType, extent: Term) -> Self {
        Self { extent, cells: ArrayCells::with_initial(instance, element, ArrayInitial::CompleteInput) }
    }
}

pub(crate) fn within_length(index: &Term, length: Term) -> Condition {
    Condition::And(
        Box::new(Condition::Compare(
            Difference::new(index.clone(), Term::constant(0)), Relation::Ge,
        )),
        Box::new(Condition::Compare(
            Difference::new(index.clone(), length), Relation::Lt,
        )),
    )
}

#[derive(Default)]
pub struct ArrayProjection {
    pub values: Vec<(PathCondition, Value)>,
    /// The actual checked stdlib operation/requirement owns the policy on
    /// these states. Projection itself does not synthesize a user verdict.
    pub outside: Vec<PathCondition>,
}

impl InitializedArray {
    pub fn from_values(elements: Vec<Value>) -> Self { Self { elements: elements.into(), writes: WriteHistory::default() } }
    pub(super) fn authored_length(&self) -> usize { self.elements.len() }
    pub fn length(&self) -> Term { Term::constant(self.elements.len()) }

    pub(super) fn same_snapshot(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.elements, &other.elements) && self.writes.same_snapshot(&other.writes)
    }

    pub(crate) fn written(&self, index: Term, value: Value) -> Self {
        Self { elements: Arc::clone(&self.elements), writes: self.writes.written(index, value) }
    }

    /// Split a symbolic index on the authored, initialized positions. This
    /// examines the extent of actual input data, not the integer type domain.
    pub fn project(&self, path: &PathCondition, index: &Term) -> ArrayProjection {
        let inside = within_length(index, self.length());
        let mut result = ArrayProjection {
            values: Vec::new(),
            outside: path.refine(&inside, false),
        };
        for within in path.refine(&inside, true) {
            let (written, initial) = self.writes.read(&within, index);
            result.values.extend(written);
            for path in initial {
                // Inspect only authored positions inside the proved arrival
                // interval. Narrowed selectors do not scan unrelated lanes.
                let bounds = path.integers().bounds(index);
                let extent = self.elements.len();
                let first = bounds.low.as_ref().and_then(|bound| usize::try_from(bound).ok())
                    .unwrap_or(0).min(extent);
                let limit = bounds.high.as_ref().and_then(|bound| usize::try_from(bound).ok())
                    .and_then(|last| last.checked_add(1)).unwrap_or(extent).min(extent);
                let Some(candidates) = self.elements.get(first..limit) else { continue; };
                if let [only] = candidates {
                    result.values.push((path, only.clone()));
                    continue;
                }
                for (position, value) in (first..limit).zip(candidates) {
                    let equals = Condition::Compare(
                        Difference::new(index.clone(), Term::constant(position)), Relation::Eq,
                    );
                    result.values.extend(path.refine(&equals, true).into_iter().map(|path| (path, value.clone())));
                }
            }
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::{ConditionFact, Variable};

    #[test]
    fn an_overlaid_write_does_not_modify_the_initial_snapshot() {
        let index = Term::variable(Variable(4));
        let path = PathCondition::default().constrain_integer(&index, 0, 1).unwrap();
        let input = InitializedArray::from_values(vec![Value::Integer(Term::constant(11)), Value::Integer(Term::constant(22))]);
        let written = input.written(index.clone(), Value::Integer(Term::constant(31)));
        let result = written.project(&path, &index);
        assert!(result.outside.is_empty());
        assert!(matches!(&result.values[..], [(_, Value::Integer(n))] if n == &Term::constant(31)));
        assert_eq!(input.project(&path, &index).values.len(), 2);
    }

    #[test]
    fn symbolic_index_projects_the_corresponding_authored_value_only() {
        let input = InitializedArray::from_values(vec![
            Value::Integer(Term::constant(11)),
            Value::Integer(Term::constant(22)),
        ]);
        let index = Term::variable(Variable(2));
        let paths = input.project(&PathCondition::default(), &index);
        assert_eq!(paths.values.len(), 2);
        assert_eq!(paths.outside.len(), 2);
        let (first, value) = &paths.values[0];
        assert!(matches!(value, Value::Integer(number) if number == &Term::constant(11)));
        let selected = Condition::Compare(Difference::new(index, Term::constant(0)), Relation::Eq);
        assert_eq!(first.fact(&selected), ConditionFact::AlwaysTrue);
    }
}
