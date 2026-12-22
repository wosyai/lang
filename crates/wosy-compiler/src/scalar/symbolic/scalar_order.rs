//! Lossless finite orders for Unicode scalar values and IEEE finite floats.
//! Every representable value has an ordered rank; there is no enumeration,
//! and the two IEEE zeros keep distinct bits but compare equal.

use super::{Condition, Difference, GeneratedSymbol, PathCondition, Relation, Term, Value};
use super::integer_float::{compare_integer_float, compare_rounded_integer};
use num_bigint::BigInt;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FiniteOrder { Char, F32, F64 }

impl FiniteOrder {
    pub(super) fn for_primitive(primitive: super::super::SemanticPrimitive) -> Option<Self> {
        use super::super::SemanticPrimitive;
        Some(match primitive {
            SemanticPrimitive::Char => Self::Char,
            SemanticPrimitive::F32 => Self::F32,
            SemanticPrimitive::F64 => Self::F64,
            _ => return None,
        })
    }

    pub fn of(value: &Value) -> Option<Self> {
        match value {
            Value::Char(_) => Some(Self::Char),
            Value::Float32(bits) if f32::from_bits(*bits).is_finite() => Some(Self::F32),
            Value::Float64(bits) if f64::from_bits(*bits).is_finite() => Some(Self::F64),
            Value::OrderedScalar { order, .. } | Value::ReflectedFloat { order, .. } => Some(*order),
            Value::IntegerFloat(image) => Some(image.order()),
            Value::RoundedIntegerFloat(image) => Some(image.order()),
            Value::FloatProjection(image) => Some(image.order()),
            _ => None,
        }
    }

    pub(super) fn domain(self) -> (u64, u64) {
        match self {
            Self::Char => (0, 0x10_f7ff),
            Self::F32 => (0x0080_0000, 0xff7f_ffff),
            Self::F64 => (0x0010_0000_0000_0000, 0xffef_ffff_ffff_ffff),
        }
    }

    pub(super) fn bind(self, path: &PathCondition, symbol: GeneratedSymbol) -> Option<(PathCondition, Value)> {
        let term = Term::generated(symbol);
        let (low, high) = self.domain();
        Some((path.constrain_integer(&term, low, high)?, Value::OrderedScalar { order: self, rank: term }))
    }

    pub(super) fn observe(value: &Value) -> Option<(Self, Term)> {
        let (order, rank) = match value {
            Value::OrderedScalar { order, rank } => return Some((*order, rank.clone())),
            Value::Char(ch) => {
                let bits = *ch as u32;
                (Self::Char, u64::from(if bits > 0xdfff { bits - 0x800 } else { bits }))
            },
            Value::Float32(bits) if f32::from_bits(*bits).is_finite() => (Self::F32,
                u64::from(if bits & 0x8000_0000 == 0 { bits ^ 0x8000_0000 } else { !bits })),
            Value::Float64(bits) if f64::from_bits(*bits).is_finite() => (Self::F64,
                if bits & 0x8000_0000_0000_0000 == 0 { bits ^ 0x8000_0000_0000_0000 } else { !bits }),
            _ => return None,
        };
        Some((order, Term::constant(rank)))
    }

    pub(super) fn negative_zero_rank(self) -> Option<u64> {
        match self {
            Self::F32 => Some(0x7fff_ffff),
            Self::F64 => Some(0x7fff_ffff_ffff_ffff),
            Self::Char => None,
        }
    }

    // Flipping the IEEE sign bit exchanges the ascending positive and
    // descending negative encodings: rank(-x) is mask - rank(x).
    // In particular the adjacent zero ranks are exchanged, not merged.
    fn reflection_center(self) -> Option<u64> {
        match self { Self::F32 => Some(u64::from(u32::MAX)), Self::F64 => Some(u64::MAX), Self::Char => None }
    }

    pub(super) fn constrain_origin(self, value: &Value) -> Option<Term> {
        match value {
            Value::ReflectedFloat { order, original_rank } if *order == self =>
                self.reflection_center().map(|_| original_rank.clone()),
            _ => {
                let (actual, rank) = Self::observe(value)?;
                (actual == self).then_some(rank)
            }
        }
    }

    pub(super) fn rank_expression(value: &Value) -> Option<(Self, Value)> {
        match value {
            Value::ReflectedFloat { order, original_rank } => Some((*order, Value::IntegerDifference(
                Difference::new(Term::constant(order.reflection_center()?), original_rank.clone())))),
            _ => {
                let (order, rank) = Self::observe(value)?;
                Some((order, Value::Integer(rank)))
            }
        }
    }

    // A typed conversion must first establish that every possible
    // rank lies in its target domain. Recover the exact affine orientation.
    pub(super) fn from_rank_difference(self, path: &PathCondition, rank: &Difference) -> Option<Value> {
        match super::pure::difference_value(path, rank) {
            Value::Integer(rank) => Some(Value::OrderedScalar { order: self, rank }),
            Value::IntegerDifference(rank) => {
                let center = num_bigint::BigInt::from(self.reflection_center()?);
                let shift = center - rank.left.exact_constant()?;
                Some(Value::ReflectedFloat { order: self, original_rank: rank.right.translate(shift) })
            }
            _ => None,
        }
    }

    pub(super) fn reflect(path: &PathCondition, value: &Value) -> Option<Value> {
        if let Some(exact) = super::machine_scalar::exact_scalar(path, value) {
            return match exact {
                Value::Float32(bits) => Some(Value::Float32(bits ^ (1 << 31))),
                Value::Float64(bits) => Some(Value::Float64(bits ^ (1 << 63))),
                _ => None,
            };
        }
        match value {
            Value::IntegerFloat(image) => Some(Value::IntegerFloat(image.negated(path)?)),
            Value::RoundedIntegerFloat(image) => Some(Value::RoundedIntegerFloat(image.reflected(path)?)),
            Value::FloatProjection(image) => Some(Value::FloatProjection(image.reflected(path)?)),
            Value::OrderedScalar { order, rank } if order.reflection_center().is_some() =>
                Some(Value::ReflectedFloat { order: *order, original_rank: rank.clone() }),
            Value::ReflectedFloat { order, original_rank } if order.reflection_center().is_some() =>
                Some(Value::OrderedScalar { order: *order, rank: original_rank.clone() }),
            _ => None,
        }
    }

    fn enclosing_ranks(path: &PathCondition, value: &Value) -> Option<(Self, (u64, u64))> {
        let rank = |value| u64::try_from(Self::observe(&value)?.1.exact_constant()?).ok();
        match value {
            Value::FloatProjection(image) => Some((image.order(), image.rank_bounds(path)?)),
            Value::IntegerFloat(image) => {
                let bounds = super::pure::integer_bounds(path, image.integer())?;
                Some((image.order(), (rank(image.at(&bounds.low?)?)?, rank(image.at(&bounds.high?)?)?)))
            }
            Value::RoundedIntegerFloat(image) => {
                let bounds = super::pure::integer_bounds(path, image.integer())?;
                Some((image.order(), (rank(image.at(&bounds.low?)?)?, rank(image.at(&bounds.high?)?)?)))
            }
            ordinary => {
                let (order, rank) = Self::rank_expression(ordinary)?;
                let bounds = super::pure::integer_bounds(path, &rank)?;
                Some((order, (u64::try_from(bounds.low?).ok()?, u64::try_from(bounds.high?).ok()?)))
            }
        }
    }

    /// An exact decision when all values of the two rank enclosures
    /// agree on the relation. Numeric order coalesces the two zeros;
    /// representation order keeps them separate.
    fn rank_bounds_fact(path: &PathCondition, left: &Value, right: &Value,
                        relation: Relation, representation: bool) -> Option<Condition> {
        let (order, (a_lo, a_hi)) = Self::enclosing_ranks(path, left)?;
        let (other, (b_lo, b_hi)) = Self::enclosing_ranks(path, right)?;
        if order != other { return None; }
        let zero = if representation { None } else { order.negative_zero_rank() };
        let normalized = |rank| BigInt::from(rank - u64::from(zero.is_some_and(|zero| rank > zero)));
        super::IntegerBounds {
            low: Some(normalized(a_lo) - normalized(b_hi)),
            high: Some(normalized(a_hi) - normalized(b_lo)),
        }.decide_zero(relation).map(Condition::Constant)
    }

    pub(super) fn same_representation(path: &PathCondition, left: &Value, right: &Value) -> Option<Condition> {
        if matches!(left, Value::FloatProjection(_)) || matches!(right, Value::FloatProjection(_)) {
            return super::FloatProjection::compare(path, left, right, Relation::Eq, true)
                .or_else(|| Self::rank_bounds_fact(path, left, right, Relation::Eq, true));
        }
        if matches!(left, Value::RoundedIntegerFloat(_)) || matches!(right, Value::RoundedIntegerFloat(_)) {
            return compare_rounded_integer(path, left, right, Relation::Eq, true)
                .or_else(|| Self::rank_bounds_fact(path, left, right, Relation::Eq, true));
        }
        if matches!(left, Value::IntegerFloat(_)) || matches!(right, Value::IntegerFloat(_)) {
            return compare_integer_float(path, left, right, Relation::Eq, true)
                .or_else(|| Self::rank_bounds_fact(path, left, right, Relation::Eq, true));
        }
        let (order, left) = Self::rank_expression(left)?;
        let (right_order, right) = Self::rank_expression(right)?;
        if order != right_order { return None; }
        super::pure::integer_comparison(path, &left, &right, Relation::Eq)
    }

    pub(super) fn value_at(self, rank: u64) -> Option<Value> {
        let (first, last) = self.domain();
        if rank < first || rank > last { return None; }
        Some(match self {
            Self::Char => {
                let rank = u32::try_from(rank).ok()?;
                Value::Char(char::from_u32(if rank >= 0xd800 { rank + 0x800 } else { rank })?)
            }
            Self::F32 => {
                let rank = u32::try_from(rank).ok()?;
                Value::Float32(if rank & 0x8000_0000 != 0 { rank ^ 0x8000_0000 } else { !rank })
            }
            Self::F64 =>
                Value::Float64(if rank & 0x8000_0000_0000_0000 != 0 { rank ^ 0x8000_0000_0000_0000 } else { !rank }),
        })
    }

    pub(super) fn compare(path: &PathCondition, left: &Value, right: &Value, relation: Relation) -> Option<Condition> {
        if matches!(left, Value::FloatProjection(_)) || matches!(right, Value::FloatProjection(_)) {
            return super::FloatProjection::compare(path, left, right, relation, false)
                .or_else(|| Self::rank_bounds_fact(path, left, right, relation, false));
        }
        if matches!(left, Value::RoundedIntegerFloat(_)) || matches!(right, Value::RoundedIntegerFloat(_)) {
            return compare_rounded_integer(path, left, right, relation, false)
                .or_else(|| Self::rank_bounds_fact(path, left, right, relation, false));
        }
        if matches!(left, Value::IntegerFloat(_)) || matches!(right, Value::IntegerFloat(_)) {
            return compare_integer_float(path, left, right, relation, false)
                .or_else(|| Self::rank_bounds_fact(path, left, right, relation, false));
        }
        let (order, left) = Self::rank_expression(left)?;
        let (right_order, right) = Self::rank_expression(right)?;
        if order != right_order { return None; }
        let cmp = |a: &Value, b: &Value, relation| super::pure::integer_comparison(path, a, b, relation);
        let raw = cmp(&left, &right, relation)?;
        let zero = match order {
            Self::Char => return Some(raw),
            Self::F32 => 0x8000_0000_u64,
            Self::F64 => 0x8000_0000_0000_0000_u64,
        };
        let and = |a, b| Condition::And(Box::new(a), Box::new(b));
        let or = |a, b| Condition::Or(Box::new(a), Box::new(b));
        let lower = Value::Integer(Term::constant(zero - 1));
        let upper = Value::Integer(Term::constant(zero));
        let is_zero = |value: &Value| Some(and(cmp(value, &lower, Relation::Ge)?, cmp(value, &upper, Relation::Le)?));
        let both_zero = and(is_zero(&left)?, is_zero(&right)?);
        Some(match relation {
            Relation::Eq => or(raw, both_zero),
            Relation::Ne | Relation::Lt | Relation::Gt =>
                and(raw, Condition::Not(Box::new(both_zero))),
            Relation::Le | Relation::Ge => or(raw, both_zero),
        })
    }

}

pub(super) fn reverse_relation(relation: Relation) -> Relation {
    match relation {
        Relation::Lt => Relation::Gt, Relation::Le => Relation::Ge,
        Relation::Gt => Relation::Lt, Relation::Ge => Relation::Le,
        same => same,
    }
}

pub(super) fn first_monotone_cut(path: &PathCondition, source: &Value,
    predicate: impl Fn(&BigInt) -> Option<bool>) -> Option<BigInt>
{
    let bounds = super::pure::integer_bounds(path, source)?;
    let mut lo = bounds.low?;
    let mut hi = bounds.high? + 1_u8;
    // The exclusive endpoint also represents never reaching the cut.
    while lo < hi {
        let mid = &lo + ((&hi - &lo) >> 1_u8);
        if predicate(&mid)? { hi = mid; } else { lo = mid + 1_u8; }
    }
    Some(lo)
}

pub(super) fn compare_monotone_cuts(relation: Relation,
    cut: impl Fn(bool, Relation) -> Option<Condition>) -> Option<Condition>
{
    match relation {
        Relation::Eq | Relation::Ne => {
            let at_least = cut(false, Relation::Ge)?;
            let before_greater = cut(true, Relation::Lt)?;
            let equal = match (at_least, before_greater) {
                (a, b) if a.complements(&b) => Condition::Constant(false),
                (Condition::Constant(false), _) | (_, Condition::Constant(false)) => Condition::Constant(false),
                (Condition::Constant(true), other) | (other, Condition::Constant(true)) => other,
                (at_least, before_greater) => Condition::And(Box::new(at_least), Box::new(before_greater)),
            };
            // An omitted rank has an empty inverse fibre. Keep only the
            // original row when testing inequality to that rank; there
            // is no authored alternative to refine or publish.
            Some(if relation == Relation::Ne {
                match equal { Condition::Constant(value) => Condition::Constant(!value), _ => Condition::Not(Box::new(equal)) }
            } else { equal })
        }
        Relation::Lt => cut(false, Relation::Lt),
        Relation::Le => cut(true, Relation::Lt),
        Relation::Gt => cut(true, Relation::Ge),
        Relation::Ge => cut(false, Relation::Ge),
    }
}

/// Monotonicity alone may forget strictness, but never creates it.
pub(super) fn monotone_comparison(path: &PathCondition, left: &Value, right: &Value,
     relation: Relation) -> Option<bool>
{
    let (required, verdict) = match relation {
        Relation::Le => (Relation::Le, true),
        Relation::Ge => (Relation::Ge, true),
        Relation::Gt => (Relation::Le, false),
        Relation::Lt => (Relation::Ge, false),
        _ => return None,
    };
    let condition = super::pure::integer_comparison(path, left, right, required)?;
    (path.fact(&condition) == super::ConditionFact::AlwaysTrue).then_some(verdict)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::EvaluationIds;
    use crate::symbolic::ConditionFact;

    #[test]
    fn comparison_refines_but_does_not_destroy_signed_zero_bits() {
        let mut ids = EvaluationIds::default();
        let (base, value) = FiniteOrder::F64.bind(&PathCondition::default(), ids.next()).unwrap();
        let negative_zero = Value::Float64((-0.0f64).to_bits());
        let positive_zero = Value::Float64(0.0f64.to_bits());
        assert_eq!(base.fact(&FiniteOrder::compare(&base, &negative_zero, &positive_zero, Relation::Eq).unwrap()),
            ConditionFact::AlwaysTrue);
        let equal = FiniteOrder::compare(&base, &value, &positive_zero, Relation::Eq).unwrap();
        let left = FiniteOrder::compare(&base, &value, &negative_zero, Relation::Lt).unwrap();
        let (_, rank) = FiniteOrder::observe(&value).unwrap();
        let zero_ranks = base.refine(&equal, true).into_iter().map(|path| {
            assert_eq!(path.fact(&left), ConditionFact::AlwaysFalse);
            let bounds = path.integers().bounds(&rank);
            (u64::try_from(bounds.low.unwrap()).unwrap(), u64::try_from(bounds.high.unwrap()).unwrap())
        }).collect::<Vec<_>>();
        let minus = 0x7fff_ffff_ffff_ffff;
        let plus = 0x8000_0000_0000_0000;
        assert!(zero_ranks.iter().any(|(a,b)| *a <= minus && minus <= *b));
        assert!(zero_ranks.iter().any(|(a,b)| *a <= plus && plus <= *b));
        assert!(matches!(FiniteOrder::F64.value_at(minus), Some(Value::Float64(bits)) if bits != 0));
        assert!(matches!(FiniteOrder::F64.value_at(plus), Some(Value::Float64(0))));
    }

    #[test]
    fn ordered_scalar_witness_can_be_projected_without_leaving_a_rank_input() {
        let mut ids = EvaluationIds::default();
        let before = ids.input_boundary();
        let (path, witness) = FiniteOrder::F32.bind(&PathCondition::default(), ids.next()).unwrap();
        let bounds = FiniteOrder::compare(&path, &witness, &Value::Float32(2.0f32.to_bits()), Relation::Gt).unwrap();
        let paths = path.refine(&bounds, true);
        assert!(!paths.is_empty());
        for path in paths {
            let projected = path.project_input_out(&witness).unwrap();
            assert!(!projected.mentions_input_since(&before));
        }
    }

    #[test]
    fn char_rank_has_no_surrogate_values() {
        assert!(matches!(FiniteOrder::Char.value_at(0xd7ff), Some(Value::Char('\u{d7ff}'))));
        assert!(matches!(FiniteOrder::Char.value_at(0xd800), Some(Value::Char('\u{e000}'))));
        assert!(matches!(FiniteOrder::Char.value_at(0x10_f7ff), Some(Value::Char('\u{10ffff}'))));
        assert!(FiniteOrder::Char.value_at(0x10_f800).is_none());
    }
}
