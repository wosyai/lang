//! Monotone finite F64 → F32 rounding over an existing rank coordinate.
//! The projection never creates a second input or approximates either zero.

use super::{Condition, FiniteOrder, PathCondition, Relation, Term, Value};
use num_bigint::BigInt;
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct FloatNarrowing {
    source_rank: Arc<Value>,
}

impl FloatNarrowing {
    pub(super) fn new(path: &PathCondition, input: &Value) -> Option<Self> {
        let (order, source_rank) = FiniteOrder::rank_expression(input)?;
        if order != FiniteOrder::F64 { return None; }
        let image = Self { source_rank: Arc::new(source_rank) };
        image.rank_bounds(path)?;
        Some(image)
    }

    fn at(rank: &BigInt) -> Option<u64> {
        let Value::Float64(bits) = FiniteOrder::F64.value_at(u64::try_from(rank).ok()?)? else { return None; };
        let value = Value::Float32((f64::from_bits(bits) as f32).to_bits());
        let (_, rank) = FiniteOrder::observe(&value)?;
        u64::try_from(rank.exact_constant()?).ok()
    }

    /// Contiguous F64 rank ranges attain every intervening F32 rank:
    /// each finite F32 value has an exact F64 representation. This also
    /// holds for the two adjacent zero representations.
    pub(super) fn rank_bounds(&self, path: &PathCondition) -> Option<(u64, u64)> {
        let source = super::pure::integer_bounds(path, &self.source_rank)?;
        Some((Self::at(&source.low?)?, Self::at(&source.high?)?))
    }

    pub(super) fn exact(&self, path: &PathCondition) -> Option<Value> {
        let (lo, hi) = self.rank_bounds(path)?;
        if lo != hi { return None; }
        FiniteOrder::F32.value_at(lo)
    }

    fn cut(&self, path: &PathCondition, rank: u64, strict: bool) -> Option<BigInt> {
        super::scalar_order::first_monotone_cut(path, &self.source_rank, |source| {
            let actual = Self::at(source)?;
            Some(if strict { actual > rank } else { actual >= rank })
        })
    }

    pub(super) fn compare(path: &PathCondition, left: &Value, right: &Value,
                         relation: Relation, representation: bool) -> Option<Condition> {
        let (image, other, relation) = match (left, right) {
            (Value::FloatNarrowing(a), Value::FloatNarrowing(b)) => {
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
            (Value::FloatNarrowing(image), other) => (image, other, relation),
            (other, Value::FloatNarrowing(image)) => (image, other, super::scalar_order::reverse_relation(relation)),
            _ => return None,
        };
        if let Some(exact) = image.exact(path) {
            return if representation { FiniteOrder::same_representation(path, &exact, other) }
                else { FiniteOrder::compare(path, &exact, other, relation) };
        }
        let value = super::machine_scalar::exact_scalar(path, other)?;
        let (FiniteOrder::F32, rank) = FiniteOrder::observe(&value)? else { return None; };
        let rank = u64::try_from(rank.exact_constant()?).ok()?;
        let minus = FiniteOrder::F32.negative_zero_rank()?;
        let (lo, hi) = if !representation && (rank == minus || rank == minus + 1) {
            (minus, minus + 1)
        } else { (rank, rank) };
        let cmp = |target, strict, relation| super::pure::integer_comparison(path, &image.source_rank,
            &Value::Integer(Term::constant(image.cut(path, target, strict)?)), relation);
        super::scalar_order::compare_monotone_cuts(relation,
            |strict, relation| cmp(if strict { hi } else { lo }, strict, relation))
    }
}
