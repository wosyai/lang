//! Pure value projection of a fully initialized array literal. General array
//! storage is separate from this immutable authored input.

use super::{ArrayCells, ArrayIndex, ArrayInstance, PathCondition, Relation, Term, Value};
use super::cells::{ArrayInitial, HistoryRead, WriteHistory};
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct InitializedArray {
    elements: Arc<[Value]>,
    window: std::ops::Range<usize>,
    writes: WriteHistory,
}

/// Array storage with authored runtime extent. No vector of that extent is
/// allocated by the checker. Contents are read from the sparse write history.
#[derive(Clone, Debug)]
pub struct SparseArray {
    pub extent: ArrayIndex,
    pub cells: ArrayCells,
}

impl SparseArray {
    pub fn unwritten(instance: ArrayInstance, element: super::super::SemanticType, extent: impl Into<ArrayIndex>) -> Self {
        Self { extent: extent.into(), cells: ArrayCells::unwritten(instance, element) }
    }

    pub(super) fn complete_input(instance: ArrayInstance, element: super::super::SemanticType, extent: Term) -> Self {
        Self { extent: extent.into(), cells: ArrayCells::with_initial(instance, element, ArrayInitial::CompleteInput) }
    }
}

#[derive(Default)]
pub struct ArrayProjection {
    pub values: Vec<(PathCondition, Value)>,
    /// The actual checked stdlib operation/requirement owns the policy on
    /// these states. Projection itself does not synthesize a user verdict.
    pub outside: Vec<PathCondition>,
    /// Exact states on which a required comparison did not close.
    pub unresolved: Vec<PathCondition>,
}

impl InitializedArray {
    pub fn from_values(elements: Vec<Value>) -> Self {
        Self { window: 0..elements.len(), elements: elements.into(), writes: WriteHistory::default() }
    }
    pub(super) fn authored_length(&self) -> usize { self.window.len() }
    pub fn length(&self) -> Term { Term::constant(self.authored_length()) }

    /// Only a previously authored dense image can provide this window.
    /// The source lanes are shared, and the only analytic work is
    /// rebasing observable memory writes that have reached known slots.
    pub(super) fn subview(&self, path: &PathCondition, start: usize, count: usize) -> Option<Self> {
        let end = start.checked_add(count)?;
        if end > self.authored_length() { return None; }
        if start == 0 && end == self.authored_length() { return Some(self.clone()); }
        let window = (self.window.start + start)..(self.window.start + end);
        let writes = self.writes.rebased_at(path, start, end)?;
        Some(Self { elements: Arc::clone(&self.elements), window, writes })
    }

    pub(super) fn same_snapshot(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.elements, &other.elements) && self.window == other.window
            && self.writes.same_snapshot(&other.writes)
    }

    pub(crate) fn written(&self, index: impl Into<ArrayIndex>, value: Value) -> Self {
        Self { elements: Arc::clone(&self.elements), window: self.window.clone(), writes: self.writes.written(index, value) }
    }

    /// Split a symbolic index on the authored, initialized positions. This
    /// examines the extent of actual input data, not the integer type domain.
    pub fn project(&self, path: &PathCondition, index: &Term) -> ArrayProjection {
        self.project_index(path, &index.clone().into())
    }

    pub(super) fn project_index(&self, path: &PathCondition, index: &ArrayIndex) -> ArrayProjection {
        let Some(inside) = index.within(path, &self.length()) else {
            return ArrayProjection { unresolved: vec![path.clone()], ..ArrayProjection::default() };
        };
        let mut result = ArrayProjection {
            values: Vec::new(),
            outside: path.refine(&inside, false),
            unresolved: Vec::new(),
        };
        for within in path.refine(&inside, true) {
            let HistoryRead { values, remaining, unresolved } = self.writes.read(&within, index);
            result.values.extend(values);
            result.unresolved.extend(unresolved);
            for path in remaining {
                // Inspect only authored positions inside the proved arrival
                // interval. Narrowed selectors do not scan unrelated lanes.
                let bounds = index.bounds(&path);
                let extent = self.authored_length();
                let first = bounds.low.as_ref().and_then(|bound| usize::try_from(bound).ok())
                    .unwrap_or(0).min(extent);
                let limit = bounds.high.as_ref().and_then(|bound| usize::try_from(bound).ok())
                    .and_then(|last| last.checked_add(1)).unwrap_or(extent).min(extent);
                let Some(candidates) = self.elements[self.window.clone()].get(first..limit) else { continue; };
                if let [only] = candidates {
                    result.values.push((path, only.clone()));
                    continue;
                }
                if matches!(index, ArrayIndex::Modular(_)) {
                    // A periodic selector may not supply an ordinary
                    // path predicate for each lane. A uniform *observed
                    // value* needs no lane predicate at all, after newer
                    // writes have been accounted for by the history.
                    if let Some((first, rest)) = candidates.split_first() {
                        if rest.iter().all(|value| path.same_observed_value(first, value)) {
                            result.values.push((path, first.clone()));
                            continue;
                        }
                    }
                }
                let mut open = false;
                for (position, value) in (first..limit).zip(candidates) {
                    let Some(equals) = index.against_constant(&path, &position.into(), Relation::Eq) else {
                        open = true;
                        continue;
                    };
                    result.values.extend(path.refine(&equals, true).into_iter().map(|path| (path, value.clone())));
                }
                if open { result.unresolved.push(path); }
            }
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::{Condition, ConditionFact, Difference, Variable};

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
