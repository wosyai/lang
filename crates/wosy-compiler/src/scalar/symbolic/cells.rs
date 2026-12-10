//! Read-over-write partitions for typed array instances. Unwritten is a
//! value-domain request, distinct from an out-of-extent access.

use super::{ArrayIndex, ArrayInstance, EvaluationIds, PathCondition, Relation, Term, Value};
use super::super::SemanticType;
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct ArrayCells {
    pub instance: ArrayInstance,
    pub element: SemanticType,
    history: WriteHistory,
    initial: ArrayInitial,
}

#[derive(Clone, Debug, Default)]
pub(super) enum ArrayInitial {
    #[default]
    Arbitrary,
    /// Already-constructed array admitted at a typed input boundary.
    CompleteInput,
    Constant(Arc<Value>),
    Index,
    IndexQuotient(std::num::NonZeroU64),
}

impl ArrayInitial {
    fn same_origin(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Arbitrary, Self::Arbitrary) | (Self::CompleteInput, Self::CompleteInput)
            | (Self::Index, Self::Index) => true,
            (Self::Constant(left), Self::Constant(right)) => Arc::ptr_eq(left, right),
            (Self::IndexQuotient(left), Self::IndexQuotient(right)) => left == right,
            _ => false,
        }
    }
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
    index: ArrayIndex,
    value: Value,
    before: Option<Arc<Write>>,
}

#[derive(Clone, Debug)]
pub enum CellContent {
    Known(Value),
    Unresolved,
    /// Query the initial symbolic cell of this instance/index. The caller
    /// must preserve identical unwritten cells, rather than assume zero or
    /// create unrelated fresh variables on each read.
    Unwritten { instance: ArrayInstance, element: SemanticType, index: ArrayIndex },
}

impl ArrayCells {
    pub fn unwritten(instance: ArrayInstance, element: SemanticType) -> Self {
        Self::with_initial(instance, element, ArrayInitial::Arbitrary)
    }

    pub(super) fn with_initial(instance: ArrayInstance, element: SemanticType, initial: ArrayInitial) -> Self {
        Self { instance, element, history: WriteHistory::default(), initial }
    }

    pub(super) fn has_complete_input(&self) -> bool { matches!(self.initial, ArrayInitial::CompleteInput) }

    pub(super) fn same_snapshot(&self, other: &Self) -> bool {
        self.instance == other.instance && self.element == other.element
            && self.initial.same_origin(&other.initial) && self.history.same_snapshot(&other.history)
    }

    pub(super) fn generated_baseline(&self) -> Option<&ArrayInitial> {
        matches!(self.initial, ArrayInitial::Index | ArrayInitial::Constant(_) | ArrayInitial::IndexQuotient(_))
            .then_some(&self.initial)
    }

    pub(super) fn has_unwritten_baseline(&self) -> bool {
        matches!(self.initial, ArrayInitial::Arbitrary)
    }

    /// Newest first. Only callers that retain the original coordinate and
    /// its bounds may reinterpret these as published array contents.
    pub(super) fn writes(&self) -> impl Iterator<Item = (&ArrayIndex, &Value)> {
        std::iter::successors(self.history.0.as_deref(), |node| node.before.as_deref())
            .map(|node| (&node.index, &node.value))
    }

    /// The caller establishes the range on the same prepared extent before
    /// recording a write. ArrayCells does not define an unchecked policy.
    pub fn written(&self, index: impl Into<ArrayIndex>, value: Value) -> Self {
        Self {
            instance: self.instance.clone(),
            element: self.element.clone(),
            history: self.history.written(index, value),
            initial: self.initial.clone(),
        }
    }

    /// Follow equality of symbolic indices, not equality of provenance or a
    /// syntactic SSA name. Reads use the nearest write on every surviving
    /// path, without enumerating the array or numeric domain.
    pub fn read(&self, path: &PathCondition, index: &Term) -> Vec<(PathCondition, CellContent)> {
        self.read_index(path, &index.clone().into())
    }

    pub(super) fn read_index(&self, path: &PathCondition, index: &ArrayIndex) -> Vec<(PathCondition, CellContent)> {
        let HistoryRead { values: results, remaining, unresolved } = self.history.read(path, index);
        let mut contents: Vec<_> = results.into_iter().map(|(path, value)| (path, CellContent::Known(value))).collect();
        for path in remaining {
            let initial = match &self.initial {
                ArrayInitial::Arbitrary | ArrayInitial::CompleteInput => CellContent::Unwritten {
                    instance: self.instance.clone(), element: self.element.clone(), index: index.clone(),
                },
                ArrayInitial::Constant(value) => CellContent::Known(value.as_ref().clone()),
                ArrayInitial::Index => CellContent::Known(index.value()),
                ArrayInitial::IndexQuotient(divisor) => {
                    let ty = super::IntegerType::from_primitive(super::super::SemanticPrimitive::U64)
                        .expect("u64 quotient operation");
                    if let Some(rows) = super::PureOp::DivTrunc(ty).transfer(&path, &[
                        index.value(), Value::Integer(Term::constant(divisor.get())),
                    ]) {
                        contents.extend(rows.values.into_iter().map(|(path, value)| (path, CellContent::Known(value))));
                        contents.extend(rows.arithmetic_violation.into_iter().map(|path| (path, CellContent::Unresolved)));
                        continue;
                    }
                    CellContent::Unresolved
                }
            };
            contents.push((path, initial));
        }
        contents.extend(unresolved.into_iter().map(|path| (path, CellContent::Unresolved)));
        contents
    }
}

pub(super) struct HistoryRead {
    pub values: Vec<(PathCondition, Value)>,
    pub remaining: Vec<PathCondition>,
    pub unresolved: Vec<PathCondition>,
}

impl WriteHistory {
    pub(super) fn rebased_at(&self, path: &PathCondition, start: usize, end: usize) -> Option<Self> {
        let start = num_bigint::BigInt::from(start);
        let end = num_bigint::BigInt::from(end);
        let mut reverse = Vec::new();
        for write in std::iter::successors(self.0.as_deref(), |node| node.before.as_deref()) {
            let bounds = write.index.bounds(path);
            if bounds.high.as_ref().is_some_and(|high| high < &start)
                || bounds.low.as_ref().is_some_and(|low| low >= &end)
            { continue; }
            let exact = write.index.singleton(path)?;
            if exact < start || exact >= end { continue; }
            reverse.push((ArrayIndex::from(Term::constant(exact - &start)), write.value.clone()));
        }
        Some(reverse.into_iter().rev().fold(Self::default(), |history, (index, value)| history.written(index, value)))
    }

    pub(super) fn same_snapshot(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            (None, None) => true,
            _ => false,
        }
    }

    pub(crate) fn written(&self, index: impl Into<ArrayIndex>, value: Value) -> Self {
        Self(Some(Arc::new(Write { index: index.into(), value, before: self.0.clone() })))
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

    pub(super) fn read(&self, path: &PathCondition, index: &ArrayIndex) -> HistoryRead
    {
        let mut remaining = vec![path.clone()];
        let mut writing = self.0.as_deref();
        let mut results = Vec::new();
        let mut unresolved = Vec::new();
        while let Some(write) = writing {
            let mut negative = Vec::new();
            for state in remaining {
                let Some(equals) = index.condition(&state, &write.index, Relation::Eq) else {
                    unresolved.push(state);
                    continue;
                };
                results.extend(state.refine(&equals, true).into_iter().map(
                    |path| (path, write.value.clone())));
                negative.extend(state.refine(&equals, false));
            }
            if negative.is_empty() { return HistoryRead { values: results, remaining: negative, unresolved }; }
            remaining = negative;
            writing = write.before.as_deref();
        }
        HistoryRead { values: results, remaining, unresolved }
    }
}

/// Allocation-time data is observed lazily, then remembered in its analysis
/// path. These observations are not language writes or effects.
#[derive(Clone, Debug)]
pub struct InitialCells { memo: ArrayCells, entries: usize }

/// An observed initial cell at a pre-existing array/index. The value may
/// have received a fresh symbol on the first read; this receipt is not
/// authority to existentially erase that symbol.
pub struct InitialRead<'a> {
    pub instance: &'a ArrayInstance,
    pub element: &'a SemanticType,
    pub index: &'a ArrayIndex,
    pub value: &'a Value,
    origin: (&'a ArrayCells, &'a Write),
}

impl InitialRead<'_> {
    /// Restore this actual memo's domain, not the domain of another
    /// value with the same representation. Raw addresses themselves
    /// still carry no pointee or storage to compare or dereference.
    pub fn restore_domain(&self, path: &PathCondition) -> Option<PathCondition> {
        let (memo, write) = self.origin;
        if !std::ptr::eq(self.instance, &memo.instance) || !std::ptr::eq(self.element, &memo.element)
            || !std::ptr::eq(self.index, &write.index) || !std::ptr::eq(self.value, &write.value)
        {
            return None;
        }
        match (self.element, self.value) {
            (SemanticType::RawPointer(_), Value::OpaqueRawPointer(_)) => Some(path.clone()),
            (ty, value) => path.with_typed_observed_domain(ty, value),
        }
    }
}


pub struct InitialCellOutcome {
    pub state: InitialCells,
    pub path: PathCondition,
    pub value: Value,
}

impl InitialCells {
    pub fn empty(instance: ArrayInstance, element: SemanticType) -> Self {
        Self { memo: ArrayCells::unwritten(instance, element), entries: 0 }
    }

    /// Only replay an initial element that this immutable snapshot already
    /// observed; do not intern an index or materialize the input's type.
    pub(super) fn known_index(&self, path: &PathCondition, instance: &ArrayInstance,
        element: &SemanticType, index: &ArrayIndex) -> Option<Value>
    {
        if &self.memo.instance != instance || &self.memo.element != element { return None; }
        let HistoryRead { mut values, remaining, unresolved } = self.memo.history.read(path, index);
        if !remaining.is_empty() || !unresolved.is_empty() || values.len() != 1 { return None; }
        let (covered, value) = values.pop()?;
        covered.covers(path).then_some(value)
    }

    pub(super) fn reads(&self) -> impl Iterator<Item = InitialRead<'_>> {
        std::iter::successors(self.memo.history.0.as_deref(), |write| write.before.as_deref())
            .map(|write| InitialRead { instance: &self.memo.instance, element: &self.memo.element,
                index: &write.index, value: &write.value, origin: (&self.memo, write) })
    }

    pub(super) fn independent_reads<'a>(
        &'a self, boundary: &'a super::InputBoundary,
    ) -> impl Iterator<Item = InitialRead<'a>> + 'a {
        let existing = boundary.predates(&self.memo.instance.0);
        std::iter::successors(self.memo.history.0.as_deref(), |write| write.before.as_deref())
            .filter(move |write| existing && write.index.uses_preexisting_inputs(boundary))
            .map(|write| InitialRead { instance: &self.memo.instance, element: &self.memo.element,
                index: &write.index, value: &write.value, origin: (&self.memo, write) })
    }

    pub(super) fn independent_additions<'a>(
        &'a self, earlier: Option<&Self>, boundary: &super::InputBoundary,
    ) -> Option<Vec<InitialRead<'a>>> {
        if earlier.is_some_and(|earlier| earlier.observationally_extends(self)) { return Some(vec![]); }
        if let Some(earlier) = earlier {
            if !self.observationally_extends(earlier) { return None; }
        }
        let count = self.entries - earlier.map_or(0, |memo| memo.entries);
        if count > 0 && earlier.is_none() && !boundary.predates(&self.memo.instance.0) {
            return None;
        }
        let mut additions = self.reads().take(count).collect::<Vec<_>>();
        if additions.iter().any(|read| !read.index.uses_preexisting_inputs(boundary)) { return None; }
        additions.reverse();
        Some(additions)
    }

    pub(super) fn extends_independently(&self, earlier: Option<&Self>, boundary: &super::InputBoundary) -> bool {
        self.independent_additions(earlier, boundary).is_some()
    }

    /// An initial-cell memo is not a runtime write history. Two sibling
    /// reads may independently append the exact same canonical cell name.
    /// Compare only exact lane identities at structurally identical keys,
    /// never a path-specific equality or a cast of another typed cell.
    fn observationally_extends(&self, earlier: &Self) -> bool {
        if self.memo.instance != earlier.memo.instance || self.memo.element != earlier.memo.element
            || self.entries < earlier.entries { return false; }
        if self.memo.history.descended_from(&earlier.memo.history) { return true; }
        self.reads().skip(self.entries - earlier.entries).zip(earlier.reads()).all(|(left, right)| {
            left.index == right.index && (std::ptr::eq(left.value, right.value) || match (left.value, right.value) {
                (Value::Integer(left), Value::Integer(right)) => left == right,
                (Value::Bool(left), Value::Bool(right)) => left == right,
                (Value::OrderedScalar { order: left, rank: a }, Value::OrderedScalar { order: right, rank: b }) =>
                    left == right && a == b,
                (Value::OpaqueCheckedReference(a), Value::OpaqueCheckedReference(b)) =>
                    a.ty() == b.ty() && a.origin() == b.origin(),
                (Value::OpaqueRawPointer(a), Value::OpaqueRawPointer(b)) => a == b,
                (Value::Unit, Value::Unit) => true,
                _ => false,
            })
        })
    }

    pub(super) fn same_snapshot(&self, other: &Self) -> bool {
        self.entries == other.entries && self.memo.same_snapshot(&other.memo)
    }

    pub(super) fn merge_ancestral(&self, other: &Self) -> Option<Self> {
        if self.observationally_extends(other) { Some(self.clone()) }
        else if other.observationally_extends(self) { Some(other.clone()) }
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
        complete: impl FnMut(&SemanticType, &PathCondition, &mut EvaluationIds) -> Option<Vec<(PathCondition, Value)>>,
    ) -> Option<Vec<InitialCellOutcome>> {
        let (values, unresolved) = self.observe_index_with(ids, path, &index.clone().into(), complete);
        unresolved.is_empty().then_some(values)
    }

    pub(super) fn observe_index_with(
        &self, ids: &mut EvaluationIds, path: &PathCondition, index: &ArrayIndex,
        mut complete: impl FnMut(&SemanticType, &PathCondition, &mut EvaluationIds) -> Option<Vec<(PathCondition, Value)>>,
    ) -> (Vec<InitialCellOutcome>, Vec<PathCondition>) {
        let mut outcomes = Vec::new();
        let mut unresolved = Vec::new();
        // A constrained symbolic spelling can be the exact same known
        // address as a literal from another path. Use the proven singleton,
        // never a preferred representative of a non-singleton domain.
        let fixed;
        let key = if index.as_term().and_then(Term::exact_constant).is_some() { index } else {
            let bounds = index.bounds(path);
            match (bounds.low, bounds.high) {
                (Some(low), Some(high)) if low == high => {
                    fixed = ArrayIndex::Direct(Term::constant(low));
                    &fixed
                }
                _ => index,
            }
        };
        for (path, read) in self.memo.read_index(path, key) {
            match read {
                CellContent::Unresolved => unresolved.push(path),
                CellContent::Known(value) => outcomes.push(InitialCellOutcome { state: self.clone(), path, value }),
                CellContent::Unwritten { instance, element, index } => {
                    let values = (|| Some(match &element {
                        SemanticType::Primitive(primitive) => vec![super::evaluate::bind_scalar(
                            *primitive, &path, || ids.initial_scalar_symbol(&instance, &index, *primitive),
                        )?],
                        SemanticType::CheckedReference { .. } => vec![(path.clone(),
                            Value::OpaqueCheckedReference(Arc::new(super::OpaqueCheckedReference::new(
                                &element, ids.initial_checked_symbol(&instance, &index))?)))],
                        SemanticType::RawPointer(_) => vec![(path.clone(),
                            Value::OpaqueRawPointer(ids.initial_raw_pointer_symbol(&instance, &index)))],
                        _ => complete(&element, &path, ids)?,
                    }))();
                    let Some(values) = values else { unresolved.push(path); continue; };
                    for (path, value) in values {
                        let state = Self { memo: self.memo.written(index.clone(), value.clone()), entries: self.entries + 1 };
                        outcomes.push(InitialCellOutcome { state, path, value });
                    }
                }
            }
        }
        (outcomes, unresolved)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{SemanticPrimitive, symbolic::{Condition, Difference, Variable}};

    #[test]
    fn sibling_reads_rejoin_the_same_initial_scalar_cell() {
        let mut ids = EvaluationIds::default();
        let array = ids.array_instance();
        let empty = InitialCells::empty(array, SemanticType::Primitive(SemanticPrimitive::U8));
        let path = PathCondition::default();
        let key = Term::constant(5);
        let left = empty.observe(&mut ids, &path, &key).unwrap().pop().unwrap();
        let right = empty.observe(&mut ids.share_source(), &path, &key).unwrap().pop().unwrap();
        assert!(left.state.merge_ancestral(&right.state).is_some());
        assert!(path.same_observed_value(&left.value, &right.value));
        let index = Term::variable(Variable(123));
        let singleton = path.constrain_integer(&index, 5, 5).unwrap();
        let equal = empty.observe(&mut ids, &singleton, &index).unwrap().pop().unwrap();
        assert!(left.state.merge_ancestral(&equal.state).is_some());
        assert!(singleton.same_observed_value(&left.value, &equal.value));
        let other = empty.observe(&mut ids, &path, &Term::constant(6)).unwrap().pop().unwrap();
        assert!(left.state.merge_ancestral(&other.state).is_none());
    }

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
