//! Exact integer-to-IEEE images. Both represented cases use the original
//! integer relation. Rounded images invert concrete floating comparisons
//! through monotone cuts rather than inventing lattice ranks.

use super::{Condition, FiniteOrder, PathCondition, Relation, Term, Value};
use super::scalar_order::{compare_monotone_cuts, first_monotone_cut, monotone_comparison, reverse_relation};
use num_bigint::BigInt;
use std::sync::Arc;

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

    pub(super) fn into_format(&self, order: FiniteOrder, path: &PathCondition) -> Option<Value> {
        if let Some(mut image) = Self::new(order, path, &self.integer) {
            image.negative_zero = self.negative_zero;
            return Some(Value::IntegerFloat(image));
        }
        // Our source IEEE observation represents the original integer
        // exactly. Rounding it for the first time at the target width
        // is the same finite numeric operation as converting that
        // integer, including its independently observed zero sign.
        let mut image = RoundedIntegerFloat::new(order, path, &self.integer)?;
        image.negative_zero = self.negative_zero;
        Some(Value::RoundedIntegerFloat(image))
    }

    pub(super) fn negated(&self, path: &PathCondition) -> Option<Self> {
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
        self.at(&integer)
    }

    pub(super) fn at(&self, integer: &BigInt) -> Option<Value> {
        if integer == &BigInt::ZERO && self.negative_zero {
            return match self.order {
                FiniteOrder::F32 => Some(Value::Float32((-0.0f32).to_bits())),
                FiniteOrder::F64 => Some(Value::Float64((-0.0f64).to_bits())),
                FiniteOrder::Char => None,
            };
        }
        float_from_integer(self.order, integer)
    }
}

/// A finite integer conversion that can round. Its input relation stays
/// live; comparison to a concrete IEEE value uses an exact monotone cut.
#[derive(Clone, Debug)]
pub struct RoundedIntegerFloat {
    order: FiniteOrder,
    rounding: IntegerRounding,
    integer: Arc<Value>,
    negative_zero: bool,
}

/// After any F32 rounding, widening to F64 and truncating back cannot
/// lose more precision. A prior F64 rounding before the first F32
/// conversion, on the other hand, must not be simplified away.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IntegerRounding { F32, F64, F64ThenF32 }

impl RoundedIntegerFloat {
    pub(super) fn new(order: FiniteOrder, path: &PathCondition, integer: &Value) -> Option<Self> {
        let rounding = match order { FiniteOrder::F32 => IntegerRounding::F32,
            FiniteOrder::F64 => IntegerRounding::F64, FiniteOrder::Char => return None };
        let image = Self { order, rounding, integer: Arc::new(integer.clone()), negative_zero: false };
        image.finite_on(path).then_some(image)
    }

    pub(super) fn same_rounding(&self, other: &Self) -> bool { self.rounding == other.rounding }

    pub(super) fn order(&self) -> FiniteOrder { self.order }
    pub(super) fn integer(&self) -> &Value { &self.integer }

    pub(super) fn lattice(&self) -> FiniteOrder {
        match self.rounding {
            IntegerRounding::F32 | IntegerRounding::F64ThenF32 => FiniteOrder::F32,
            IntegerRounding::F64 => FiniteOrder::F64,
        }
    }

    pub(super) fn into_format(&self, order: FiniteOrder, path: &PathCondition) -> Option<Self> {
        if order == FiniteOrder::Char { return None; }
        let rounding = if self.rounding == IntegerRounding::F64 && order == FiniteOrder::F32 {
            IntegerRounding::F64ThenF32
        } else { self.rounding };
        let image = Self { order, rounding, integer: Arc::clone(&self.integer), negative_zero: self.negative_zero };
        image.finite_on(path).then_some(image)
    }

    pub(super) fn negative_zero(&self) -> bool { self.negative_zero }

    pub(super) fn reflected(&self, path: &PathCondition) -> Option<Self> {
        let integer = super::pure::reflected_integer_relation(path, self.integer())?;
        let image = Self { order: self.order, rounding: self.rounding, integer: Arc::new(integer),
            negative_zero: !self.negative_zero };
        image.finite_on(path).then_some(image)
    }

    pub(super) fn at_lattice(&self, integer: &BigInt) -> Option<Value> {
        if self.negative_zero && integer == &BigInt::ZERO {
            return match self.lattice() {
                FiniteOrder::F32 => Some(Value::Float32((-0.0_f32).to_bits())),
                FiniteOrder::F64 => Some(Value::Float64((-0.0_f64).to_bits())),
                FiniteOrder::Char => None,
            };
        }
        match self.rounding {
            IntegerRounding::F32 => float_from_integer(FiniteOrder::F32, integer),
            IntegerRounding::F64 => float_from_integer(FiniteOrder::F64, integer),
            IntegerRounding::F64ThenF32 => {
                let Value::Float64(bits) = float_from_integer(FiniteOrder::F64, integer)? else { return None; };
                let result = f64::from_bits(bits) as f32;
                result.is_finite().then(|| Value::Float32(result.to_bits()))
            }
        }
    }

    pub(super) fn at(&self, integer: &BigInt) -> Option<Value> {
        match (self.order, self.at_lattice(integer)?) {
            (FiniteOrder::F64, Value::Float32(bits)) =>
                Some(Value::Float64(f64::from(f32::from_bits(bits)).to_bits())),
            (FiniteOrder::F32, value @ Value::Float32(_)) | (FiniteOrder::F64, value @ Value::Float64(_)) => Some(value),
            _ => None,
        }
    }

    fn finite_on(&self, path: &PathCondition) -> bool {
        super::pure::integer_bounds(path, &self.integer).and_then(|bounds|
            Some((self.at(&bounds.low?)?, self.at(&bounds.high?)?))).is_some()
    }

    pub(super) fn exact(&self, path: &PathCondition) -> Option<Value> {
        let bounds = super::pure::integer_bounds(path, &self.integer)?;
        let first = self.at(&bounds.low?)?;
        let last = self.at(&bounds.high?)?;
        match (&first, &last) {
            (Value::Float32(a), Value::Float32(b)) if a == b => Some(first),
            (Value::Float64(a), Value::Float64(b)) if a == b => Some(first),
            _ => None,
        }
    }

    /// Bound absolute conversion error on this exact source path. For
    /// a magnitude with binary exponent e, adjacent normal values are
    /// at most 2^(e-(p-1)) apart; nearest rounding costs at most half
    /// that step. Integer inputs through 2^p are already exact.
    fn error_bound(&self, path: &PathCondition) -> Option<BigInt> {
        let bounds = super::pure::integer_bounds(path, &self.integer)?;
        let lo = bounds.low?;
        let hi = bounds.high?;
        let magnitude = lo.magnitude().max(hi.magnitude());
        match self.rounding {
            IntegerRounding::F32 => Some(integer_rounding_error(magnitude, 24)),
            IntegerRounding::F64 => Some(integer_rounding_error(magnitude, 53)),
            IntegerRounding::F64ThenF32 => {
                let first_error = integer_rounding_error(magnitude, 53);
                let rounded = |n: &BigInt| match float_from_integer(FiniteOrder::F64, n)? {
                    Value::Float64(bits) => Some(super::machine_scalar::trunc_integer(f64::from_bits(bits))),
                    _ => None,
                };
                let lo = rounded(&lo)?;
                let hi = rounded(&hi)?;
                Some(first_error + integer_rounding_error(lo.magnitude().max(hi.magnitude()), 24))
            }
        }
    }

    fn first_at(&self, path: &PathCondition, target: f64, strict: bool) -> Option<BigInt> {
        first_monotone_cut(path, &self.integer, |mid| {
            let number = match self.at(mid)? {
                Value::Float32(bits) => f64::from(f32::from_bits(bits)),
                Value::Float64(bits) => f64::from_bits(bits),
                _ => return None,
            };
            Some(if strict { number > target } else { number >= target })
        })
    }
}

fn integer_rounding_error(magnitude: &num_bigint::BigUint, precision: u64) -> BigInt {
    if magnitude <= &(num_bigint::BigUint::from(1_u8) << precision) {
        BigInt::ZERO
    } else {
        BigInt::from(1_u8) << (magnitude.bits() - 1 - precision)
    }
}

pub(super) fn float_from_integer(order: FiniteOrder, integer: &BigInt) -> Option<Value> {
    // This is a mathematical observation coordinate, not a new
    // machine integer. Mirroring an unsigned source can exceed the
    // signed range, but nearest-even conversion is odd in magnitude.
    let negative = integer < &BigInt::ZERO;
    let magnitude = u128::try_from(integer.magnitude()).ok()?;
    match order {
        FiniteOrder::F32 => {
            let value = magnitude as f32;
            let converted = if negative { -value } else { value };
            converted.is_finite().then(|| Value::Float32(converted.to_bits()))
        }
        FiniteOrder::F64 => {
            let value = magnitude as f64;
            Some(Value::Float64((if negative { -value } else { value }).to_bits()))
        }
        FiniteOrder::Char => None,
    }
}

/// Evaluate the actual IEEE arithmetic of exactly represented integer
/// operands. The mathematical result is an integer, but the machine
/// result may cross the precision boundary and need nearest rounding.
/// No nonlinear integer relation is added here: the existing integer
/// transfer must first close the mathematical operation.
pub(super) fn exact_image_arithmetic(
    path: &PathCondition, operation: super::super::BinaryOperator, order: FiniteOrder,
    left: &Value, right: &Value, left_exact: Option<&Value>, right_exact: Option<&Value>,
) -> Option<Value> {
    use super::super::BinaryOperator::{Add, Subtract, Multiply};
    if !matches!(operation, Add | Subtract | Multiply) { return None; }
    let input = |source: &Value, exact: Option<&Value>| {
        if let Value::IntegerFloat(image) = source {
            if image.order() != order || image.negative_zero() { return None; }
            return Some(image.integer().clone());
        }
        let real = match (order, exact?) {
            (FiniteOrder::F32, Value::Float32(bits)) => f64::from(f32::from_bits(*bits)),
            (FiniteOrder::F64, Value::Float64(bits)) => f64::from_bits(*bits),
            _ => return None,
        };
        if real.fract() != 0.0 || (real == 0.0 && real.is_sign_negative()) { return None; }
        let integer = Value::Integer(Term::constant(super::machine_scalar::trunc_integer(real)));
        IntegerFloat::new(order, path, &integer).map(|_| integer)
    };
    let left = input(left, left_exact)?;
    let right = input(right, right_exact)?;
    if operation == Multiply {
        let a = super::pure::integer_bounds(path, &left)?;
        let b = super::pure::integer_bounds(path, &right)?;
        let sign = |bounds: super::IntegerBounds| {
            let low = bounds.low?;
            let high = bounds.high?;
            Some((low < BigInt::ZERO, low <= BigInt::ZERO && high >= BigInt::ZERO))
        };
        let (a_negative, a_zero) = sign(a)?;
        let (b_negative, b_zero) = sign(b)?;
        if (a_negative && b_zero) || (b_negative && a_zero) { return None; }
    }
    // The inputs are at most 53 bits of magnitude, so the true
    // product fits I128. Only the ordinary shared exact transfer is
    // used; this does not introduce general symbolic multiplication.
    let ty = super::IntegerType::from_primitive(super::super::SemanticPrimitive::I128)?;
    let op = match operation {
        Add => super::PureOp::AddChecked(ty), Subtract => super::PureOp::SubChecked(ty),
        Multiply => super::PureOp::MulWrapping(ty), _ => return None,
    };
    let transfer = op.transfer(path, &[left, right])?;
    let [(refined, value)] = transfer.values.as_slice() else { return None; };
    if !transfer.arithmetic_violation.is_empty() || !refined.covers(path) { return None; }
    if let Some(exact) = IntegerFloat::new(order, path, value) {
        return Some(Value::IntegerFloat(exact));
    }
    // The mathematical result of adding, subtracting or multiplying two
    // exactly represented integers is rounded once to the actual output
    // width. Keep that result's original integer coordinate, rather
    // than pretending every integer beyond this width is representable.
    Some(Value::RoundedIntegerFloat(RoundedIntegerFloat::new(order, path, value)?))
}

/// Compare exact integer images in their original order. A finite
/// fractional endpoint is a strict cut between floor and ceil; signed
/// zero remains separate only for observed representation identity.
pub(super) fn compare_integer_float(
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

pub(super) fn compare_rounded_integer(
    path: &PathCondition, left: &Value, right: &Value, relation: Relation, representation: bool,
) -> Option<Condition> {
    let (image, other, relation) = match (left, right) {
        (Value::RoundedIntegerFloat(a), Value::RoundedIntegerFloat(b))
            if a.order == b.order && a.rounding == b.rounding => {
            if super::pure::integer_comparison(path, &a.integer, &b.integer, Relation::Eq)
                .is_some_and(|equal| path.fact(&equal) == super::ConditionFact::AlwaysTrue)
            {
                if representation && a.negative_zero != b.negative_zero {
                    return super::pure::integer_comparison(path, a.integer(),
                        &Value::Integer(Term::constant(0)), Relation::Ne);
                }
                return Some(Condition::Constant(matches!(relation, Relation::Eq | Relation::Le | Relation::Ge)));
            }
            // Errors bound the widest possible shared rounding cell.
            // Strictness requires actual relational separation, not
            // independently rounded minima/maxima or merely x < y.
            if let (Some(a_error), Some(b_error), Some(delta)) = (a.error_bound(path), b.error_bound(path),
                super::pure::integer_separation(path, &a.integer, &b.integer))
            {
                let error = a_error + b_error;
                let positive = delta.low.is_some_and(|lo| lo > error);
                let negative = delta.high.is_some_and(|hi| hi < -error);
                if positive || negative {
                    return Some(Condition::Constant(match relation {
                        Relation::Eq => false, Relation::Ne => true,
                        Relation::Lt | Relation::Le => negative,
                        Relation::Gt | Relation::Ge => positive,
                    }));
                }
            }
            if !representation {
                if let Some(verdict) = monotone_comparison(path, &a.integer, &b.integer, relation) {
                    return Some(Condition::Constant(verdict));
                }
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
    if representation && number == 0.0 && number.is_sign_negative() != image.negative_zero {
        return Some(Condition::Constant(false));
    }
    let cmp = |strict, relation| {
        let cut = Value::Integer(Term::constant(image.first_at(path, number, strict)?));
        super::pure::integer_comparison(path, &image.integer, &cut, relation)
    };
    compare_monotone_cuts(relation, cmp)
}
