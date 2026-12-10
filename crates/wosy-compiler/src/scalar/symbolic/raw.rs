//! Raw allocation identity and byte ranges. Allocation choices and writes
//! occur in the uninterrupted interpreter, not in proof observations.

use super::{Condition, Difference, IntegerType, PathCondition, Relation, Term, Value};
use super::super::{ScalarLayout, SemanticPrimitive, SemanticType};
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct RawAllocation {
    pub(super) extent: Term,
    alignment: u64,
    history: RawHistory,
}

#[derive(Clone, Debug, Default)]
struct RawHistory(Option<Arc<RawWrite>>);

#[derive(Debug)]
struct RawWrite {
    offset: Term,
    ty: SemanticType,
    width: u64,
    value: Value,
    prior: Option<Arc<RawWrite>>,
}

impl Drop for RawHistory {
    fn drop(&mut self) {
        let mut next = self.0.take();
        while let Some(write) = next.take() {
            if let Some(mut owned) = Arc::into_inner(write) { next = owned.prior.take(); }
        }
    }
}

impl RawAllocation {
    pub(super) fn allocate(extent: Term, alignment: u64) -> Self {
        Self { extent, alignment, history: RawHistory::default() }
    }

    fn span(&self, path: &PathCondition, offset: &Term, layout: &ScalarLayout) -> Option<Condition> {
        if layout.alignment == 0 || self.alignment < layout.alignment { return None; }
        let bounds = path.integers().bounds(offset);
        let low = bounds.low?;
        if layout.alignment > 1 && (bounds.high? != low || (&low % layout.alignment) != 0.into()) {
            return None;
        }
        Some(Condition::And(
            Box::new(compare(offset.clone(), Term::constant(0), Relation::Ge)),
            Box::new(compare(offset.translate(layout.size), self.extent.clone(), Relation::Le)),
        ))
    }

    pub(super) fn written(
        &self, path: &PathCondition, offset: &Term, ty: &SemanticType, layout: &ScalarLayout, value: &Value,
    ) -> Option<(Vec<(PathCondition, Self)>, Vec<PathCondition>)> {
        let inside = self.span(path, offset, layout)?;
        let store = Self {
            extent: self.extent.clone(), alignment: self.alignment,
            history: RawHistory(Some(Arc::new(RawWrite {
                offset: offset.clone(), ty: ty.clone(), width: layout.size,
                value: value.clone(), prior: self.history.0.clone(),
            }))),
        };
        Some((path.refine(&inside, true).into_iter().map(|path| (path, store.clone())).collect(),
            path.refine(&inside, false)))
    }

    pub(super) fn read(
        &self, path: &PathCondition, offset: &Term, ty: &SemanticType, layout: &ScalarLayout,
    ) -> Option<(Vec<(PathCondition, Value)>, Vec<PathCondition>)> {
        let inside = self.span(path, offset, layout)?;
        let mut remaining = path.refine(&inside, true);
        let mut open = path.refine(&inside, false);
        let mut exact = Vec::new();
        let mut node = self.history.0.as_deref();
        while let Some(write) = node {
            if remaining.is_empty() { break; }
            let same = compare(offset.clone(), write.offset.clone(), Relation::Eq);
            let disjoint = Condition::Or(
                Box::new(compare(offset.translate(layout.size), write.offset.clone(), Relation::Le)),
                Box::new(compare(write.offset.translate(write.width), offset.clone(), Relation::Le)),
            );
            let mut older = Vec::new();
            for state in remaining {
                let unknown = if write.width == layout.size {
                    for path in state.refine(&same, true) {
                        if &write.ty == ty {
                            exact.push((path, write.value.clone()));
                        } else if let Some(value) =
                            super::machine_scalar::bitcast_numeric(&path, &write.ty, ty, &write.value)
                        {
                            exact.push((path, value));
                        } else {
                            open.push(path);
                        }
                    }
                    state.refine(&same, false)
                } else { vec![state] };
                for state in unknown {
                    older.extend(state.refine(&disjoint, true));
                    open.extend(state.refine(&disjoint, false));
                }
            }
            remaining = older;
            node = write.prior.as_deref();
        }
        // Uninitialized bytes or a partially overwritten representation are
        // not a guessed value or a new implicit requirement.
        open.extend(remaining);
        Some((exact, open))
    }
}

pub(super) fn allocation_requests(path: &PathCondition, extent: &Term, align: &Value)
    -> Option<Vec<(PathCondition, u64)>>
{
    let ty = IntegerType::from_primitive(SemanticPrimitive::U64).expect("typed byte extent");
    let valid_size = Condition::And(
        Box::new(compare(extent.clone(), Term::constant(0), Relation::Ge)),
        Box::new(compare(extent.clone(), Term::constant(u64::from(u32::MAX)), Relation::Le)),
    );
    let mut outcomes = Vec::new();
    for state in path.refine(&valid_size, true) {
        let bounds = super::pure::integer_bounds(&state, align)?;
        for exponent in 0..=31 {
            let value = 1_u64 << exponent;
            let n = num_bigint::BigInt::from(value);
            if n < *ty.low() || n > *ty.high()
                || bounds.low.as_ref().is_some_and(|low| &n < low)
                || bounds.high.as_ref().is_some_and(|high| &n > high) { continue; }
            let datum = Value::Integer(Term::constant(value));
            let equality = state.observed_equality_condition(align, &datum)?;
            outcomes.extend(state.refine(&equality, true).into_iter().map(|path| (path, value)));
        }
    }
    Some(outcomes)
}

pub(super) fn relative_offset(
    path: &PathCondition, base: &Term, index: &Value, width: u64,
) -> Option<Term> {
    if width == 0 { return Some(base.clone()); }
    if let Some(count) = super::pure::exact_integer_value(path, index) {
        return Some(base.translate(count * width));
    }
    if let Value::Integer(index) = index {
        if width == 1 {
            return Some(index.translate(super::pure::exact_integer_value(path, &Value::Integer(base.clone()))?));
        }
    }
    None
}

pub(super) fn compare(left: Term, right: Term, relation: Relation) -> Condition {
    Condition::Compare(Difference::new(left, right), relation)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn raw_byte_store_keeps_exact_typed_reads_separate_from_unknown_data() {
        let path = PathCondition::default();
        let root = RawAllocation::allocate(Term::constant(16), 4);
        let word = ScalarLayout { size: 4, alignment: 4 };
        let byte = ScalarLayout { size: 1, alignment: 1 };
        let u32_ty = SemanticType::Primitive(SemanticPrimitive::U32);
        let u8_ty = SemanticType::Primitive(SemanticPrimitive::U8);
        let at = Term::constant(0);
        let answer = Value::Integer(Term::constant(257));
        let (mut stored, outside) = root.written(&path, &at, &u32_ty, &word, &answer).unwrap();
        assert!(outside.is_empty());
        let (path, stored) = stored.remove(0);
        let (read, outside) = stored.read(&path, &at, &u32_ty, &word).unwrap();
        assert!(outside.is_empty());
        assert!(matches!(&read[..], [(_, Value::Integer(n))] if n == &Term::constant(257)));
        let (mut overlay, outside) = stored.written(&path, &Term::constant(1), &u8_ty, &byte,
            &Value::Integer(Term::constant(0))).unwrap();
        assert!(outside.is_empty());
        let (path, overlay) = overlay.remove(0);
        let (read, outside) = overlay.read(&path, &at, &u32_ty, &word).unwrap();
        assert!(read.is_empty() && !outside.is_empty(), "unmodeled byte composition cannot invent a value");
    }

    #[test]
    fn raw_allocation_partitions_legal_alignments_without_address_guessing() {
        let path = PathCondition::default();
        let size = Term::constant(u32::MAX);
        let n = |number| Value::Integer(Term::constant(number));
        assert!(allocation_requests(&path, &size, &n(3)).unwrap().is_empty());
        assert!(allocation_requests(&path, &size.translate(1), &n(8)).unwrap().is_empty());
        assert_eq!(allocation_requests(&path, &size, &n(8)).unwrap()[0].1, 8);
    }
}
