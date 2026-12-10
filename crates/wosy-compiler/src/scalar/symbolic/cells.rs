//! Read-over-write partitions for typed array instances. Unwritten is a
//! value-domain request, distinct from an out-of-extent access.

use super::{ArrayInstance, Condition, EvaluationIds, Difference, PathCondition, Relation, Term, Value};
use super::super::SemanticType;
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct ArrayCells {
    pub instance: ArrayInstance,
    pub element: SemanticType,
    history: WriteHistory,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct WriteHistory(Option<Arc<Write>>);

impl Drop for WriteHistory {
    fn drop(&mut self) {
        let mut remaining = self.0.take();
        while let Some(node) = remaining.take() {
            if let Some(mut owned) = Arc::into_inner(node) {
                remaining = owned.before.take();
            }
        }
    }
}

#[derive(Debug)]
struct Write {
    index: Term,
    value: Value,
    before: Option<Arc<Write>>,
}

#[derive(Clone, Debug)]
pub enum CellContent {
    Known(Value),
    /// Query the initial symbolic cell of this instance/index. The caller
    /// must preserve identical unwritten cells, rather than assume zero or
    /// create unrelated fresh variables on each read.
    Unwritten { instance: ArrayInstance, element: SemanticType, index: Term },
}

impl ArrayCells {
    pub fn unwritten(instance: ArrayInstance, element: SemanticType) -> Self {
        Self { instance, element, history: WriteHistory::default() }
    }

    pub(super) fn same_snapshot(&self, other: &Self) -> bool {
        self.instance == other.instance && self.element == other.element
            && self.history.same_snapshot(&other.history)
    }

    /// The caller establishes the range on the same prepared extent before
    /// recording a write. ArrayCells does not define an unchecked policy.
    pub fn written(&self, index: Term, value: Value) -> Self {
        Self {
            instance: self.instance.clone(),
            element: self.element.clone(),
            history: self.history.written(index, value),
        }
    }

    /// Follow equality of symbolic indices, not equality of provenance or a
    /// syntactic SSA name. Reads use the nearest write on every surviving
    /// path, without enumerating the array or numeric domain.
    pub fn read(&self, path: &PathCondition, index: &Term) -> Vec<(PathCondition, CellContent)> {
        let (results, remaining) = self.history.read(path, index);
        let mut contents: Vec<_> = results.into_iter().map(|(path, value)| (path, CellContent::Known(value))).collect();
        contents.extend(remaining.into_iter().map(|path| (path, CellContent::Unwritten {
            instance: self.instance.clone(), element: self.element.clone(), index: index.clone(),
        })));
        contents
    }
}

impl WriteHistory {
    pub(super) fn same_snapshot(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            (None, None) => true,
            _ => false,
        }
    }

    pub(crate) fn written(&self, index: Term, value: Value) -> Self {
        Self(Some(Arc::new(Write { index, value, before: self.0.clone() })))
    }

    fn descended_from(&self, entry: &Self) -> bool {
        let mut write = self.0.as_deref();
        loop {
            match (write, entry.0.as_deref()) {
                (_, None) => return true,
                (None, Some(_)) => return false,
                (Some(newer), Some(older)) if std::ptr::eq(newer, older) => return true,
                (Some(newer), _) => write = newer.before.as_deref(),
            }
        }
    }

    pub(crate) fn read(&self, path: &PathCondition, index: &Term)
        -> (Vec<(PathCondition, Value)>, Vec<PathCondition>)
    {
        let mut remaining = vec![path.clone()];
        let mut writing = self.0.as_deref();
        let mut results = Vec::new();
        while let Some(write) = writing {
            let equals = Condition::Compare(Difference::new(index.clone(), write.index.clone()), Relation::Eq);
            let mut negative = Vec::new();
            for state in remaining {
                results.extend(state.refine(&equals, true).into_iter().map(
                    |path| (path, write.value.clone())));
                negative.extend(state.refine(&equals, false));
            }
            if negative.is_empty() { return (results, negative); }
            remaining = negative;
            writing = write.before.as_deref();
        }
        (results, remaining)
    }
}

/// Allocation-time data is observed lazily, then remembered in its analysis
/// path. These observations are not language writes or effects.
#[derive(Clone, Debug)]
pub struct InitialCells { memo: ArrayCells }

/// An observed initial cell at a pre-existing array/index. The value may
/// have received a fresh symbol on the first read; this receipt is not
/// authority to existentially erase that symbol.
pub struct InitialRead<'a> {
    pub instance: &'a ArrayInstance,
    pub element: &'a SemanticType,
    pub index: &'a Term,
    pub value: &'a Value,
}

pub struct InitialCellOutcome {
    pub state: InitialCells,
    pub path: PathCondition,
    pub value: Value,
}

impl InitialCells {
    pub fn empty(instance: ArrayInstance, element: SemanticType) -> Self {
        Self { memo: ArrayCells::unwritten(instance, element) }
    }

    pub(super) fn reads(&self) -> impl Iterator<Item = InitialRead<'_>> {
        std::iter::successors(self.memo.history.0.as_deref(), |write| write.before.as_deref())
            .map(|write| InitialRead { instance: &self.memo.instance, element: &self.memo.element,
                index: &write.index, value: &write.value })
    }

    pub(super) fn independent_reads<'a>(
        &'a self, boundary: &'a super::InputBoundary,
    ) -> impl Iterator<Item = InitialRead<'a>> + 'a {
        let existing = boundary.predates(&self.memo.instance.0);
        std::iter::successors(self.memo.history.0.as_deref(), |write| write.before.as_deref())
            .filter(move |write| existing && write.index.uses_preexisting_inputs(boundary))
            .map(|write| InitialRead { instance: &self.memo.instance, element: &self.memo.element,
                index: &write.index, value: &write.value })
    }

    pub(super) fn independent_additions<'a>(
        &'a self, earlier: Option<&Self>, boundary: &super::InputBoundary,
    ) -> Option<Vec<InitialRead<'a>>> {
        if !self.extends_independently(earlier, boundary) { return None; }
        if earlier.is_some_and(|earlier| earlier.memo.history.descended_from(&self.memo.history)) {
            return Some(vec![]);
        }
        let boundary = earlier.and_then(|memo| memo.memo.history.0.as_deref());
        let mut write = self.memo.history.0.as_deref();
        let mut additions = vec![];
        while let Some(row) = write {
            if boundary.is_some_and(|before| std::ptr::eq(row, before)) { break; }
            additions.push(InitialRead { instance: &self.memo.instance, element: &self.memo.element,
                index: &row.index, value: &row.value });
            write = row.before.as_deref();
        }
        additions.reverse();
        Some(additions)
    }

    pub(super) fn extends_independently(&self, earlier: Option<&Self>, boundary: &super::InputBoundary) -> bool {
        if let Some(earlier) = earlier {
            if self.memo.instance != earlier.memo.instance || self.memo.element != earlier.memo.element {
                return false;
            }
            if earlier.memo.history.descended_from(&self.memo.history) { return true; }
        }
        let base = earlier.and_then(|memo| memo.memo.history.0.as_deref());
        let mut write = self.memo.history.0.as_deref();
        loop {
            match (write, base) {
                (None, None) => return true,
                (None, Some(_)) => return false,
                (Some(found), Some(saved)) if std::ptr::eq(found, saved) => return true,
                (Some(found), _) if (earlier.is_some() || boundary.predates(&self.memo.instance.0))
                    && found.index.uses_preexisting_inputs(boundary) => write = found.before.as_deref(),
                _ => return false,
            }
        }
    }

    pub(super) fn merge_ancestral(&self, other: &Self) -> Option<Self> {
        if self.memo.instance != other.memo.instance || self.memo.element != other.memo.element { return None; }
        if self.memo.history.descended_from(&other.memo.history) { Some(self.clone()) }
        else if other.memo.history.descended_from(&self.memo.history) { Some(other.clone()) }
        else { None }
    }

    /// Returns all compatible observations. On a previously unseen cell,
    /// obtains the complete type domain and remembers its symbolic input.
    pub fn observe(&self, ids: &mut EvaluationIds, path: &PathCondition, index: &Term)
        -> Option<Vec<InitialCellOutcome>>
    {
        self.observe_with(ids, path, index, |ty, path, ids|
            Some(vec![super::evaluate::fresh_typed(ty, path, ids)?]))
    }

    pub(super) fn observe_with(
        &self, ids: &mut EvaluationIds, path: &PathCondition, index: &Term,
        mut complete: impl FnMut(&SemanticType, &PathCondition, &mut EvaluationIds) -> Option<Vec<(PathCondition, Value)>>,
    ) -> Option<Vec<InitialCellOutcome>> {
        let mut outcomes = Vec::new();
        for (path, read) in self.memo.read(path, index) {
            match read {
                CellContent::Known(value) => outcomes.push(InitialCellOutcome { state: self.clone(), path, value }),
                CellContent::Unwritten { element, index, .. } => {
                    for (path, value) in complete(&element, &path, ids)? {
                        let state = Self { memo: self.memo.written(index.clone(), value.clone()) };
                        outcomes.push(InitialCellOutcome { state, path, value });
                    }
                }
            }
        }
        Some(outcomes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{SemanticPrimitive, symbolic::Variable};

    #[test]
    fn ordinary_unwritten_cells_get_full_u8_domain_and_reuse_the_same_input() {
        let index = Term::variable(Variable(0));
        let mut ids = EvaluationIds::default();
        let instance = ids.array_instance();
        let cells = InitialCells::empty(instance, SemanticType::Primitive(SemanticPrimitive::U8));
        let first = cells.observe(&mut ids, &PathCondition::default(), &index).unwrap().remove(0);
        let Value::Integer(value) = first.value else { panic!("integer domain"); };
        let equals_zero = Condition::Compare(Difference::new(value.clone(), Term::constant(0)), Relation::Eq);
        assert_eq!(first.path.fact(&equals_zero), super::super::ConditionFact::BothPossible);
        let second = first.state.observe(&mut ids, &first.path, &index).unwrap();
        assert!(matches!(&second[..], [x] if matches!(&x.value, Value::Integer(observed) if observed == &value)));
    }

    #[test]
    fn read_implications_follow_same_index_and_preserve_the_unwritten_domain() {
        let path = PathCondition::default();
        let i = Term::variable(Variable(1));
        let j = Term::variable(Variable(2));
        let instance = EvaluationIds::default().array_instance();
        let initial = ArrayCells::unwritten(instance, SemanticType::Primitive(SemanticPrimitive::U8));
        let updated = initial.written(i.clone(), Value::Integer(Term::constant(7)));
        let result = updated.read(&path, &i);
        assert!(matches!(&result[..], [(_, CellContent::Known(Value::Integer(term)))] if term == &Term::constant(7)));
        let result = updated.read(&path, &j);
        assert_eq!(result.iter().filter(|(_, value)| matches!(value, CellContent::Known(_))).count(), 1);
        assert_eq!(result.iter().filter(|(_, value)| matches!(value, CellContent::Unwritten { .. })).count(), 2);
        assert!(matches!(&initial.read(&path, &i)[..], [(_, CellContent::Unwritten { .. })]));
    }
}
