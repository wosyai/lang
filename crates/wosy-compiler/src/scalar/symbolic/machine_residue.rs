//! Exact multi-band wrapping of one original affine integer coordinate.
//! A compact residue is not a fresh integer with interval bounds: it
//! keeps the input coordinate, the machine period, and its exact phase.

use super::{Condition, IntegerBounds, IntegerType, PathCondition, Relation, ScaledInteger, Value};
use num_bigint::BigInt;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MachineResidue {
    input: ScaledInteger,
    low: BigInt,
    high: BigInt,
    modulus: BigInt,
}

fn residue(value: &BigInt, modulus: &BigInt) -> BigInt {
    ((value % modulus) + modulus) % modulus
}

fn gcd(mut left: BigInt, mut right: BigInt) -> BigInt {
    while right != BigInt::ZERO {
        let next = &left % &right;
        left = right;
        right = next;
    }
    left
}

impl MachineResidue {
    pub(super) fn new(ty: &IntegerType, input: ScaledInteger) -> Self {
        let low = ty.low().clone();
        let high = ty.high().clone();
        let modulus = &high - &low + 1_u8;
        Self { input, low, high, modulus }
    }

    pub(super) fn same_type(&self, ty: &IntegerType) -> bool {
        &self.low == ty.low() && &self.high == ty.high()
    }

    pub(super) fn cast(&self, ty: &IntegerType) -> Option<Self> {
        let target_period = ty.high() - ty.low() + 1_u8;
        (&self.modulus % target_period == BigInt::ZERO).then(|| Self::new(ty, self.input.clone()))
    }

    pub(super) fn combine(&self, other: &Self, subtract: bool) -> Option<Self> {
        if self.low != other.low || self.high != other.high || self.input.term != other.input.term {
            return None;
        }
        let sign = if subtract { -1_i8 } else { 1_i8 };
        let input = ScaledInteger { term: self.input.term.clone(),
            scale: &self.input.scale + &other.input.scale * sign,
            bias: &self.input.bias + &other.input.bias * sign };
        Some(Self { input, ..self.clone() })
    }

    pub(super) fn translated(&self, adjustment: BigInt) -> Self {
        Self { input: self.input.translated(adjustment), ..self.clone() }
    }

    pub(super) fn scaled(&self, factor: &BigInt) -> Self {
        let input = ScaledInteger { term: self.input.term.clone(),
            scale: &self.input.scale * factor, bias: &self.input.bias * factor };
        Self { input, ..self.clone() }
    }

    pub(super) fn wrapping_step(&self) -> BigInt {
        gcd(self.modulus.clone(), BigInt::from(self.input.scale.magnitude().clone()))
    }

    pub(super) fn phase(&self) -> &BigInt {
        &self.input.bias
    }

    pub(super) fn bounds(&self, path: &PathCondition) -> IntegerBounds {
        let base = path.integers().difference_bounds(&self.input.term);
        if let (Some(lo), Some(hi)) = (&base.low, &base.high) {
            if lo == hi {
                let value = self.at(lo);
                return IntegerBounds { low: Some(value.clone()), high: Some(value) };
            }
        }
        let step = self.wrapping_step();
        IntegerBounds {
            low: Some(&self.low + residue(&(&self.input.bias - &self.low), &step)),
            high: Some(&self.high - residue(&(&self.high - &self.input.bias), &step)),
        }
    }

    fn at(&self, base: &BigInt) -> BigInt {
        let unwrapped = base * &self.input.scale + &self.input.bias;
        &self.low + residue(&(unwrapped - &self.low), &self.modulus)
    }

    /// A complete period contains every member of this progression.
    /// Shorter source intervals must not publish unobserved middle states.
    pub(super) fn complete_progression(&self, path: &PathCondition) -> Option<(IntegerBounds, BigInt)> {
        let source = path.integers().difference_bounds(&self.input.term);
        let step = self.wrapping_step();
        let period = &self.modulus / &step;
        (source.high? - source.low? + 1_u8 >= period).then(|| (self.bounds(path), step))
    }

    /// Invert one equality without enumerating the wraps of the machine
    /// period. The inverse is a congruence of the *original* coordinate.
    /// A single arriving representative is already expressible in DBM;
    /// several representatives remain a genuinely periodic relation.
    fn equal_constant(&self, path: &PathCondition, point: &BigInt) -> Option<Condition> {
        if point < &self.low || point > &self.high { return Some(Condition::Constant(false)); }
        let delta = point - &self.input.bias;
        let step = self.wrapping_step();
        if &delta % &step != BigInt::ZERO { return Some(Condition::Constant(false)); }
        let period = &self.modulus / &step;
        if period == BigInt::from(1) { return Some(Condition::Constant(true)); }
        let inverse = modular_inverse(residue(&(&self.input.scale / &step), &period), period.clone())?;
        let solution = residue(&((delta / step) * inverse), &period);
        let bounds = path.integers().difference_bounds(&self.input.term);
        let (low, high) = (bounds.low?, bounds.high?);
        let first = &low + residue(&(solution - &low), &period);
        if first > high { return Some(Condition::Constant(false)); }
        if &first + period <= high { return None; }
        Some(Condition::Compare(self.input.term.translate(-first), Relation::Eq))
    }

    pub(super) fn compare(path: &PathCondition, left: &Value, right: &Value, relation: Relation)
        -> Option<Condition>
    {
        use Relation::*;
        if let (Value::MachineResidue(a), Value::MachineResidue(b)) = (left, right) {
            if a.low == b.low && a.high == b.high && a.input.term == b.input.term
                && (&a.input.scale - &b.input.scale) % &a.modulus == BigInt::ZERO
                && (&a.input.bias - &b.input.bias) % &a.modulus == BigInt::ZERO
            {
                return Some(Condition::Constant(matches!(relation, Eq | Le | Ge)));
            }
            if matches!(relation, Eq | Ne) {
                if let Some(equals) = a.combine(b, true)
                    .and_then(|delta| delta.equal_constant(path, &BigInt::ZERO))
                {
                    return Some(if relation == Ne { Condition::Not(Box::new(equals)) } else { equals });
                }
                let common = gcd(a.wrapping_step(), b.wrapping_step());
                if (&a.input.bias - &b.input.bias) % common != BigInt::ZERO {
                    return Some(Condition::Constant(relation == Ne));
                }
            }
        }
        if matches!(relation, Eq | Ne) {
            for (image, other) in [(left, right), (right, left)] {
                let Value::MachineResidue(image) = image else { continue; };
                if let Some(point) = super::pure::exact_integer_value(path, other) {
                    let equals = image.equal_constant(path, &point)?;
                    return Some(if relation == Ne { Condition::Not(Box::new(equals)) } else { equals });
                }
            }
        }
        let left = super::pure::integer_bounds(path, left)?;
        let right = super::pure::integer_bounds(path, right)?;
        IntegerBounds {
            low: left.low.zip(right.high).map(|(a, b)| a - b),
            high: left.high.zip(right.low).map(|(a, b)| a - b),
        }.decide_zero(relation).map(Condition::Constant)
    }
}

fn modular_inverse(value: BigInt, modulus: BigInt) -> Option<BigInt> {
    let (mut r, mut next_r) = (modulus, value);
    let (mut coefficient, mut next_coefficient) = (BigInt::ZERO, BigInt::from(1));
    while next_r != BigInt::ZERO {
        let quotient = &r / &next_r;
        (r, next_r) = (next_r.clone(), r - &quotient * next_r);
        (coefficient, next_coefficient) =
            (next_coefficient.clone(), coefficient - &quotient * next_coefficient);
    }
    (r == BigInt::from(1)).then_some(coefficient)
}
