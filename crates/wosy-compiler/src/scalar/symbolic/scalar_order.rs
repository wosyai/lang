//! Lossless finite orders for Unicode scalar values and IEEE finite floats.
//! Every representable value has an ordered rank; there is no enumeration,
//! and the two IEEE zeros keep distinct bits but compare equal.

use super::{Condition, Difference, GeneratedSymbol, PathCondition, Relation, Term, Value};
use std::sync::Arc;
use num_bigint::BigInt;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FiniteOrder { Char, F32, F64 }

/// The injective image of an integer expression in an IEEE format.
/// No rank is invented: all integer operands are exactly representable.
#[derive(Clone, Debug)]
pub struct IntegerFloat {
    order: FiniteOrder,
    integer: Arc<Value>,
    negative_zero: bool,
}

impl IntegerFloat {
    pub(super) fn new(order: FiniteOrder, path: &PathCondition, integer: &Value) -> Option<Self> {
        let digits = match order { FiniteOrder::F32 => 24_usize, FiniteOrder::F64 => 53,
            FiniteOrder::Char => return None };
        let largest = BigInt::from(1) << digits;
        let bounds = super::pure::integer_bounds(path, integer)?;
        (bounds.low? >= -&largest && bounds.high? <= largest).then(|| Self {
            order, integer: Arc::new(integer.clone()), negative_zero: false,
        })
    }

    pub(super) fn order(&self) -> FiniteOrder { self.order }
    pub(super) fn integer(&self) -> &Value { &self.integer }
    pub(super) fn negative_zero(&self) -> bool { self.negative_zero }

    pub(super) fn into_format(&self, order: FiniteOrder, path: &PathCondition) -> Option<Self> {
        let mut image = Self::new(order, path, &self.integer)?;
        image.negative_zero = self.negative_zero;
        Some(image)
    }

    fn negated(&self, path: &PathCondition) -> Option<Self> {
        // An exact f32/f64 integer image fits in I64, including after negation.
        let ty = super::IntegerType::from_primitive(super::super::SemanticPrimitive::I64)?;
        let zero = Value::Integer(Term::constant(0));
        let transfer = super::PureOp::SubChecked(ty).transfer(path, &[zero, self.integer().clone()])?;
        let [(_, value)] = transfer.values.as_slice() else { return None; };
        if !transfer.arithmetic_violation.is_empty() { return None; }
        let mut image = Self::new(self.order, path, value)?;
        image.negative_zero = !self.negative_zero;
        Some(image)
    }

    pub(super) fn exact(&self, path: &PathCondition) -> Option<Value> {
        let integer = super::pure::exact_integer_value(path, &self.integer)?;
        if integer == BigInt::ZERO && self.negative_zero {
            return match self.order {
                FiniteOrder::F32 => Some(Value::Float32((-0.0f32).to_bits())),
                FiniteOrder::F64 => Some(Value::Float64((-0.0f64).to_bits())),
                FiniteOrder::Char => None,
            };
        }
        float_from_integer(self.order, &integer)
    }
}

/// A finite integer conversion that can round. Its input relation stays
/// live; comparison to a concrete IEEE value uses an exact monotone cut.
#[derive(Clone, Debug)]
pub struct RoundedIntegerFloat {
    order: FiniteOrder,
    integer: Arc<Value>,
}

impl RoundedIntegerFloat {
    pub(super) fn new(order: FiniteOrder, path: &PathCondition, integer: &Value) -> Option<Self> {
        let bounds = super::pure::integer_bounds(path, integer)?;
        float_from_integer(order, &bounds.low?)?;
        float_from_integer(order, &bounds.high?)?;
        Some(Self { order, integer: Arc::new(integer.clone()) })
    }

    pub(super) fn order(&self) -> FiniteOrder { self.order }
    pub(super) fn integer(&self) -> &Value { &self.integer }

    pub(super) fn exact(&self, path: &PathCondition) -> Option<Value> {
        let bounds = super::pure::integer_bounds(path, &self.integer)?;
        let first = float_from_integer(self.order, &bounds.low?)?;
        let last = float_from_integer(self.order, &bounds.high?)?;
        match (&first, &last) {
            (Value::Float32(a), Value::Float32(b)) if a == b => Some(first),
            (Value::Float64(a), Value::Float64(b)) if a == b => Some(first),
            _ => None,
        }
    }

    fn first_at(&self, path: &PathCondition, target: f64, strict: bool) -> Option<BigInt> {
        let bounds = super::pure::integer_bounds(path, &self.integer)?;
        let mut lo = bounds.low?;
        let mut hi = bounds.high? + 1_u8;
        // The upper endpoint is exclusive, even when the cast never
        // reaches target. Each iteration halves an exact integer interval.
        while lo < hi {
            let mid = &lo + ((&hi - &lo) >> 1_u8);
            let number = match float_from_integer(self.order, &mid)? {
                Value::Float32(bits) => f64::from(f32::from_bits(bits)),
                Value::Float64(bits) => f64::from_bits(bits),
                _ => return None,
            };
            if if strict { number > target } else { number >= target } { hi = mid; }
            else { lo = mid + 1_u8; }
        }
        Some(lo)
    }
}

pub(super) fn float_from_integer(order: FiniteOrder, integer: &BigInt) -> Option<Value> {
    // A positive signed input and the same unsigned magnitude have the
    // same IEEE nearest-even conversion; negative input stays signed.
    if integer < &BigInt::ZERO {
        let n = i128::try_from(integer).ok()?;
        return match order {
            FiniteOrder::F32 => {
                let converted = n as f32;
                converted.is_finite().then(|| Value::Float32(converted.to_bits()))
            },
            FiniteOrder::F64 => Some(Value::Float64((n as f64).to_bits())),
            FiniteOrder::Char => None,
        };
    }
    let n = u128::try_from(integer).ok()?;
    match order {
        FiniteOrder::F32 => {
                let converted = n as f32;
                converted.is_finite().then(|| Value::Float32(converted.to_bits()))
            },
        FiniteOrder::F64 => Some(Value::Float64((n as f64).to_bits())),
        FiniteOrder::Char => None,
    }
}

impl FiniteOrder {
    pub fn of(value: &Value) -> Option<Self> {
        match value {
            Value::Char(_) => Some(Self::Char),
            Value::Float32(bits) if f32::from_bits(*bits).is_finite() => Some(Self::F32),
            Value::Float64(bits) if f64::from_bits(*bits).is_finite() => Some(Self::F64),
            Value::OrderedScalar { order, .. } | Value::ReflectedFloat { order, .. } => Some(*order),
            Value::IntegerFloat(image) => Some(image.order()),
            Value::RoundedIntegerFloat(image) => Some(image.order),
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
            Value::OrderedScalar { order, rank } if order.reflection_center().is_some() =>
                Some(Value::ReflectedFloat { order: *order, original_rank: rank.clone() }),
            Value::ReflectedFloat { order, original_rank } if order.reflection_center().is_some() =>
                Some(Value::OrderedScalar { order: *order, rank: original_rank.clone() }),
            _ => None,
        }
    }

    pub(super) fn same_representation(path: &PathCondition, left: &Value, right: &Value) -> Option<Condition> {
        if matches!(left, Value::RoundedIntegerFloat(_)) || matches!(right, Value::RoundedIntegerFloat(_)) {
            return compare_rounded_integer(path, left, right, Relation::Eq, true);
        }
        if matches!(left, Value::IntegerFloat(_)) || matches!(right, Value::IntegerFloat(_)) {
            return compare_integer_float(path, left, right, Relation::Eq, true);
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
        if matches!(left, Value::RoundedIntegerFloat(_)) || matches!(right, Value::RoundedIntegerFloat(_)) {
            return compare_rounded_integer(path, left, right, relation, false);
        }
        if matches!(left, Value::IntegerFloat(_)) || matches!(right, Value::IntegerFloat(_)) {
            return compare_integer_float(path, left, right, relation, false);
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

/// Compare exact integer images in their original order. A finite
/// fractional endpoint is a strict cut between floor and ceil; signed
/// zero remains separate only for observed representation identity.
fn compare_integer_float(
    path: &PathCondition, left: &Value, right: &Value, relation: Relation, representation: bool,
) -> Option<Condition> {
    let (image, other, relation) = match (left, right) {
        (Value::IntegerFloat(a), Value::IntegerFloat(b)) => {
            if a.order != b.order { return None; }
            let numeric = super::pure::integer_comparison(path, a.integer(), b.integer(), relation)?;
            if !representation || a.negative_zero == b.negative_zero { return Some(numeric); }
            let zero = Value::Integer(Term::constant(0));
            let nonzero = super::pure::integer_comparison(path, a.integer(), &zero, Relation::Ne)?;
            return Some(Condition::And(Box::new(numeric), Box::new(nonzero)));
        }
        (Value::IntegerFloat(a), other) => (a, other, relation),
        (other, Value::IntegerFloat(b)) => (b, other, reverse_relation(relation)),
        _ => return None,
    };
    // Once the integer coordinate is fixed, this is an ordinary exact
    // IEEE value even if the other operand still has the whole rank domain.
    if let Some(bits) = image.exact(path) {
        return if representation { FiniteOrder::same_representation(path, &bits, other) }
            else { FiniteOrder::compare(path, &bits, other, relation) };
    }
    let number = match (image.order, super::machine_scalar::exact_scalar(path, other)?) {
        (FiniteOrder::F32, Value::Float32(bits)) => f64::from(f32::from_bits(bits)),
        (FiniteOrder::F64, Value::Float64(bits)) => f64::from_bits(bits),
        _ => return None,
    };
    if representation && number == 0.0 && number.is_sign_negative() != image.negative_zero() {
        return Some(Condition::Constant(false));
    }
    let (cut, relation) = if number.fract() == 0.0 { (number, relation) } else {
        match relation {
            Relation::Eq => return Some(Condition::Constant(false)),
            Relation::Ne => return Some(Condition::Constant(true)),
            Relation::Lt | Relation::Le => (number.floor(), Relation::Le),
            Relation::Gt | Relation::Ge => (number.ceil(), Relation::Ge),
        }
    };
    let cut = Value::Integer(Term::constant(super::machine_scalar::trunc_integer(cut)));
    super::pure::integer_comparison(path, image.integer(), &cut, relation)
}

fn reverse_relation(relation: Relation) -> Relation {
    match relation {
        Relation::Lt => Relation::Gt, Relation::Le => Relation::Ge,
        Relation::Gt => Relation::Lt, Relation::Ge => Relation::Le,
        same => same,
    }
}

fn compare_rounded_integer(
    path: &PathCondition, left: &Value, right: &Value, relation: Relation, representation: bool,
) -> Option<Condition> {
    let (image, other, relation) = match (left, right) {
        (Value::RoundedIntegerFloat(a), Value::RoundedIntegerFloat(b)) if a.order == b.order => {
            if super::pure::integer_comparison(path, &a.integer, &b.integer, Relation::Eq)
                .is_some_and(|equal| path.fact(&equal) == super::ConditionFact::AlwaysTrue)
            {
                return Some(Condition::Constant(matches!(relation, Relation::Eq | Relation::Le | Relation::Ge)));
            }
            // A collapsed image may serve as the concrete endpoint.
            if let Some(endpoint) = b.exact(path) {
                return compare_rounded_integer(path, left, &endpoint, relation, representation);
            }
            let endpoint = a.exact(path)?;
            return compare_rounded_integer(path, &endpoint, right, relation, representation);
        }
        (Value::RoundedIntegerFloat(image), other) => (image, other, relation),
        (other, Value::RoundedIntegerFloat(image)) => (image, other, reverse_relation(relation)),
        _ => return None,
    };
    if let Some(exact) = image.exact(path) {
        return if representation { FiniteOrder::same_representation(path, &exact, other) }
            else { FiniteOrder::compare(path, &exact, other, relation) };
    }
    let number = match (image.order, super::machine_scalar::exact_scalar(path, other)?) {
        (FiniteOrder::F32, Value::Float32(bits)) => f64::from(f32::from_bits(bits)),
        (FiniteOrder::F64, Value::Float64(bits)) => f64::from_bits(bits),
        _ => return None,
    };
    if representation && number == 0.0 && number.is_sign_negative() {
        return Some(Condition::Constant(false));
    }
    let cmp = |strict, relation| {
        let cut = Value::Integer(Term::constant(image.first_at(path, number, strict)?));
        super::pure::integer_comparison(path, &image.integer, &cut, relation)
    };
    match relation {
        Relation::Eq | Relation::Ne => {
            let condition = Condition::And(Box::new(cmp(false, Relation::Ge)?),
                Box::new(cmp(true, Relation::Lt)?));
            Some(if relation == Relation::Ne { Condition::Not(Box::new(condition)) } else { condition })
        }
        Relation::Lt => cmp(false, Relation::Lt),
        Relation::Le => cmp(true, Relation::Lt),
        Relation::Gt => cmp(true, Relation::Ge),
        Relation::Ge => cmp(false, Relation::Ge),
    }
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
