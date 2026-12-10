//! Monotone finite IEEE operations over an existing rank coordinate.
//! The projection never creates a second input or approximates either zero.

use super::{Condition, FiniteOrder, PathCondition, Relation, Term, Value};
use super::super::CoreOperationId;
use num_bigint::BigInt;
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct FloatProjection {
    source_rank: Arc<Value>,
    source: FiniteOrder,
    result: FiniteOrder,
    operation: CoreOperationId,
}

impl FloatProjection {
    pub(super) fn new(path: &PathCondition, input: &Value, operation: CoreOperationId,
                      result: FiniteOrder) -> Option<Self> {
        let (source, source_rank) = FiniteOrder::rank_expression(input)?;
        use CoreOperationId::*;
        let valid = match operation {
            FloatTrunc => (source, result) == (FiniteOrder::F64, FiniteOrder::F32),
            FloatExtend => (source, result) == (FiniteOrder::F32, FiniteOrder::F64),
            FloatFloor | FloatCeil | FloatRoundNearest =>
                source == result && matches!(source, FiniteOrder::F32 | FiniteOrder::F64),
            _ => false,
        };
        if !valid { return None; }
        let image = Self { source_rank: Arc::new(source_rank), source, result, operation };
        image.rank_bounds(path)?;
        Some(image)
    }

    pub(super) fn order(&self) -> FiniteOrder { self.result }
    pub(super) fn is_integral_round(&self) -> bool {
        matches!(self.operation, CoreOperationId::FloatFloor | CoreOperationId::FloatCeil | CoreOperationId::FloatRoundNearest)
    }

    pub(super) fn widened_f32_bounds(&self, path: &PathCondition) -> Option<super::IntegerBounds> {
        if self.operation != CoreOperationId::FloatExtend { return None; }
        super::pure::integer_bounds(path, self.coordinate())
    }

    /// An IEEE F32 value is represented exactly by its F64 embedding,
    /// including signed zeros and subnormals. Narrowing that exact
    /// embedding gives back the original rank, not a new input.
    pub(super) fn restored_f32(&self, path: &PathCondition) -> Option<Value> {
        if self.operation != CoreOperationId::FloatExtend { return None; }
        FiniteOrder::F32.from_rank_difference(path, &super::pure::as_difference(self.coordinate())?)
    }

    pub(super) fn coordinate(&self) -> &Value { &self.source_rank }

    pub(super) fn same_mapping(&self, other: &Self) -> bool {
        (self.source, self.result, self.operation) == (other.source, other.result, other.operation)
    }

    pub(super) fn observe_rank(&self, rank: &BigInt) -> Option<Value> {
        let input = self.source.value_at(u64::try_from(rank).ok()?)?;
        super::machine_scalar::finite_float_operation(self.operation, self.result, &input)
    }

    fn at(&self, rank: &BigInt) -> Option<u64> {
        let (_, rank) = FiniteOrder::observe(&self.observe_rank(rank)?)?;
        u64::try_from(rank.exact_constant()?).ok()
    }

    /// Exact extremal ranks. Narrowing attains all intervening ranks,
    /// while integral-rounding images have a sparse central band.
    pub(super) fn rank_bounds(&self, path: &PathCondition) -> Option<(u64, u64)> {
        let source = super::pure::integer_bounds(path, &self.source_rank)?;
        Some((self.at(&source.low?)?, self.at(&source.high?)?))
    }

    pub(super) fn exact(&self, path: &PathCondition) -> Option<Value> {
        let (lo, hi) = self.rank_bounds(path)?;
        if lo != hi { return None; }
        self.result.value_at(lo)
    }

    fn cut(&self, path: &PathCondition, rank: u64, strict: bool) -> Option<BigInt> {
        super::scalar_order::first_monotone_cut(path, &self.source_rank, |source| {
            let actual = self.at(source)?;
            Some(if strict { actual > rank } else { actual >= rank })
        })
    }

    pub(super) fn compare(path: &PathCondition, left: &Value, right: &Value,
                         relation: Relation, representation: bool) -> Option<Condition> {
        let (image, other, relation) = match (left, right) {
            (Value::FloatProjection(a), Value::FloatProjection(b))
                if a.same_mapping(b) => {
                if a.operation == CoreOperationId::FloatExtend {
                    let left = a.restored_f32(path)?;
                    let right = b.restored_f32(path)?;
                    return if representation { FiniteOrder::same_representation(path, &left, &right) }
                        else { FiniteOrder::compare(path, &left, &right, relation) };
                }
                if super::pure::integer_comparison(path, &a.source_rank, &b.source_rank, Relation::Eq)
                    .is_some_and(|condition| path.fact(&condition) == super::ConditionFact::AlwaysTrue)
                {
                    return Some(Condition::Constant(matches!(relation, Relation::Eq | Relation::Le | Relation::Ge)));
                }
                if !representation {
                    if let Some(verdict) = super::scalar_order::monotone_comparison(
                        path, &a.source_rank, &b.source_rank, relation)
                    { return Some(Condition::Constant(verdict)); }
                }
                if let Some(endpoint) = b.exact(path) {
                    return Self::compare(path, left, &endpoint, relation, representation);
                }
                return Self::compare(path, &a.exact(path)?, right, relation, representation);
            }
            (Value::FloatProjection(image), other) => (image, other, relation),
            (other, Value::FloatProjection(image)) => (image, other, super::scalar_order::reverse_relation(relation)),
            _ => return None,
        };
        if let Some(exact) = image.exact(path) {
            return if representation { FiniteOrder::same_representation(path, &exact, other) }
                else { FiniteOrder::compare(path, &exact, other, relation) };
        }
        let value = super::machine_scalar::exact_scalar(path, other)?;
        let (order, rank) = FiniteOrder::observe(&value)?;
        if order != image.result { return None; }
        let rank = u64::try_from(rank.exact_constant()?).ok()?;
        let minus = order.negative_zero_rank()?;
        let (lo, hi) = if !representation && (rank == minus || rank == minus + 1) {
            (minus, minus + 1)
        } else { (rank, rank) };
        let cmp = |target, strict, relation| super::pure::integer_comparison(path, &image.source_rank,
            &Value::Integer(Term::constant(image.cut(path, target, strict)?)), relation);
        super::scalar_order::compare_monotone_cuts(relation,
            |strict, relation| cmp(if strict { hi } else { lo }, strict, relation))
    }
}
