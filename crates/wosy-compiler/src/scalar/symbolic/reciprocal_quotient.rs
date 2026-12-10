//! Exact truncating quotients over signed affine observations. When the
//! numerator is fixed the inverse simplifies to thresholds on the divisor.
use super::{Condition, ConditionFact, InputBoundary, IntegerBounds, IntegerType, PathCondition, Relation, ScaledInteger, Value};
use num_bigint::{BigInt, BigUint};

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct ReciprocalQuotient {
    numerator: Numerator,
    denominator: ScaledInteger,
    negative: bool,
    scale: BigInt,
    bias: BigInt,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Numerator {
    Fixed(BigInt),
    Affine(ScaledInteger),
}

impl Numerator {
    fn bounds(&self, path: &PathCondition) -> IntegerBounds {
        match self {
            Self::Fixed(value) => IntegerBounds { low: Some(value.clone()), high: Some(value.clone()) },
            Self::Affine(value) => value.bounds(path),
        }
    }

    fn exact(&self, path: &PathCondition) -> Option<BigInt> {
        let IntegerBounds { low, high } = self.bounds(path);
        let low = low?;
        (Some(&low) == high.as_ref()).then_some(low)
    }

    fn uses_preexisting_inputs(&self, boundary: &InputBoundary) -> bool {
        match self {
            Self::Fixed(_) => true,
            Self::Affine(value) => value.term.left.uses_preexisting_inputs(boundary)
                && value.term.right.uses_preexisting_inputs(boundary),
        }
    }
}

fn magnitude(path: &PathCondition, value: &Value) -> Option<(ScaledInteger, bool)> {
    let input = match value {
        Value::ScaledInteger(value) => value.clone(),
        _ => ScaledInteger { term: super::pure::as_difference(value)?, scale: 1.into(), bias: BigInt::ZERO },
    };
    let bounds = input.bounds(path);
    if bounds.low? >= BigInt::ZERO { Some((input, false)) }
    else if bounds.high? < BigInt::ZERO { Some((input.negated(), true)) }
    else { None }
}

impl ReciprocalQuotient {
    pub(super) fn observed(ty: &IntegerType, path: &PathCondition, numerator: &Value, denominator: &Value)
        -> Option<Self>
    {
        let (numerator, numerator_negative) = if let Some(exact) = super::pure::exact_integer_value(path, numerator) {
            let negative = exact < BigInt::ZERO;
            (Numerator::Fixed(BigInt::from(exact.magnitude().clone())), negative)
        } else {
            let (value, negative) = magnitude(path, numerator)?;
            (Numerator::Affine(value), negative)
        };
        let (denominator, denominator_negative) = magnitude(path, denominator)?;
        let value = Self { numerator, denominator, negative: numerator_negative != denominator_negative,
            scale: 1.into(), bias: BigInt::ZERO };
        let limits = value.bounds(path)?;
        (limits.low.as_ref()? >= ty.low() && limits.high.as_ref()? <= ty.high()).then_some(value)
    }

    pub(super) fn bounds(&self, path: &PathCondition) -> Option<IntegerBounds> {
        let IntegerBounds { low, high } = self.denominator.bounds(path);
        let (low, high) = (low?, high?);
        if low <= BigInt::ZERO { return None; }
        let numerator = self.numerator.bounds(path);
        let (min, max) = (numerator.low?, numerator.high?);
        if min < BigInt::ZERO { return None; }
        let (a, b) = (min / high, max / low);
        let (a, b) = if self.negative { (-b, -a) } else { (a, b) };
        let (a, b) = if self.scale < BigInt::ZERO { (b, a) } else { (a, b) };
        Some(IntegerBounds { low: Some(a * &self.scale + &self.bias), high: Some(b * &self.scale + &self.bias) })
    }

    fn is_basis(&self) -> bool { self.scale == BigInt::from(1_u8) && self.bias == BigInt::ZERO }

    pub(super) fn translated(&self, shift: BigInt) -> Self {
        Self { bias: &self.bias + shift, ..self.clone() }
    }

    pub(super) fn affine_image(&self, factor: &BigInt, bias: &BigInt) -> Option<Self> {
        if factor == &BigInt::ZERO { return None; }
        Some(Self { scale: &self.scale * factor, bias: &self.bias * factor + bias, ..self.clone() })
    }

    pub(super) fn combine(&self, other: &Self, subtract: bool) -> Option<Value> {
        if self.numerator != other.numerator || self.denominator != other.denominator
            || self.negative != other.negative
        { return None; }
        let sign = if subtract { -1_i8 } else { 1_i8 };
        let scale = &self.scale + &other.scale * sign;
        let bias = &self.bias + &other.bias * sign;
        if scale == BigInt::ZERO {
            return Some(Value::Integer(super::Term::constant(bias)));
        }
        Some(Value::ReciprocalQuotient(std::sync::Arc::new(Self { scale, bias, ..self.clone() })))
    }

    pub(super) fn affine_parts(value: &std::sync::Arc<Self>) -> (std::sync::Arc<Self>, &BigInt, &BigInt) {
        let basis = if value.is_basis() { std::sync::Arc::clone(value) }
            else { std::sync::Arc::new(Self { scale: 1.into(), bias: BigInt::ZERO, ..value.as_ref().clone() }) };
        (basis, &value.scale, &value.bias)
    }

    /// Invert factor-vs-quotient when the factor is the *same* live
    /// divisor up to the shared sign. A bound on two unrelated inputs
    /// cannot establish this relation.
    pub(super) fn compare_matching_factor(&self, path: &PathCondition, factor: &Value, relation: Relation)
        -> Option<Condition>
    {
        if !self.is_basis() || !matches!(factor, Value::Integer(_) | Value::IntegerDifference(_) | Value::ScaledInteger(_))
            || self.denominator.bounds(path).low? <= BigInt::ZERO
        { return None; }
        let (expected, relation) = if self.negative {
            (self.denominator.negated(), super::scalar_order::reverse_relation(relation))
        } else { (self.denominator.clone(), relation) };
        let equal = super::pure::integer_comparison(path, factor, &Value::ScaledInteger(expected), Relation::Eq)?;
        if path.fact(&equal) != ConditionFact::AlwaysTrue { return None; }
        let numerator = self.numerator.exact(path)?;
        // d <= floor(n/d) iff d² <= n, and
        // d >= floor(n/d) iff d(d+1) > n, for positive integer d.
        let le = || {
            let bound = square_root(&numerator);
            self.denominator.compare_to(&bound, Relation::Le)
        };
        let ge = || {
            let limit = (square_root(&(&numerator * 4_u8 + 1_u8)) - 1_u8) / 2_u8;
            self.denominator.compare_to(&limit, Relation::Gt)
        };
        Some(match relation {
            Relation::Le => le(),
            Relation::Gt => Condition::Not(Box::new(le())),
            Relation::Ge => ge(),
            Relation::Lt => Condition::Not(Box::new(ge())),
            Relation::Eq | Relation::Ne => {
                let equality = Condition::And(Box::new(le()), Box::new(ge()));
                if relation == Relation::Eq { equality } else { Condition::Not(Box::new(equality)) }
            }
        })
    }

    pub(super) fn compare_related(&self, path: &PathCondition, other: &Self, relation: Relation) -> Option<Condition> {
        if self.numerator != other.numerator || self.negative != other.negative { return None; }
        if self.denominator.bounds(path).low? <= BigInt::ZERO
            || other.denominator.bounds(path).low? <= BigInt::ZERO || self.numerator.bounds(path).low? < BigInt::ZERO
        { return None; }
        let compare_divisors = |relation| {
            super::pure::integer_comparison(path, &Value::ScaledInteger(self.denominator.clone()),
                &Value::ScaledInteger(other.denominator.clone()), relation)
                .is_some_and(|test| path.fact(&test) == ConditionFact::AlwaysTrue)
        };
        if compare_divisors(Relation::Eq) {
            let bias = &self.bias - &other.bias;
            let scale = &self.scale - &other.scale;
            if scale == BigInt::ZERO {
                let delta = IntegerBounds { low: Some(bias.clone()), high: Some(bias) };
                return delta.decide_zero(relation).map(Condition::Constant);
            }
            let basis = Self { scale: 1.into(), bias: BigInt::ZERO, ..self.clone() };
            return basis.compare_scaled_zero(path, &scale, &bias, relation);
        }
        if self.bias != other.bias || self.scale != other.scale { return None; }
        let relation = if self.scale < BigInt::ZERO { super::scalar_order::reverse_relation(relation) } else { relation };
        // Positive reciprocal quotients reverse nonstrict denominator
        // order. A negative quotient reverses it once more. A strict
        // divisor relation cannot rule out an integer-quotient plateau.
        let denominator = match relation {
            Relation::Le | Relation::Gt => Relation::Ge,
            Relation::Ge | Relation::Lt => Relation::Le,
            Relation::Eq | Relation::Ne => return None,
        };
        let denominator = if self.negative { super::scalar_order::reverse_relation(denominator) } else { denominator };
        compare_divisors(denominator).then_some(Condition::Constant(matches!(relation, Relation::Le | Relation::Ge)))
    }

    pub(super) fn uses_preexisting_inputs(&self, boundary: &InputBoundary) -> bool {
        self.numerator.uses_preexisting_inputs(boundary)
            && self.denominator.term.left.uses_preexisting_inputs(boundary)
            && self.denominator.term.right.uses_preexisting_inputs(boundary)
    }

    pub(super) fn compare_scaled_zero(&self, path: &PathCondition, scale: &BigInt, bias: &BigInt, relation: Relation)
        -> Option<Condition>
    {
        if scale == &BigInt::ZERO { return None; }
        let (scale, bias) = (&self.scale * scale, &self.bias * scale + bias);
        let (scale, bias, relation) = if scale < BigInt::ZERO {
            (-scale, -bias, super::scalar_order::reverse_relation(relation))
        } else { (scale, bias, relation) };
        let ceiling = -bias;
        let le = |bound| self.compare_basis(path, &super::scaled_integer::floor_quotient(bound, &scale), Relation::Le);
        match relation {
            Relation::Le => le(ceiling),
            Relation::Lt => le(ceiling - 1_u8),
            Relation::Ge => Some(Condition::Not(Box::new(le(ceiling - 1_u8)?))),
            Relation::Gt => Some(Condition::Not(Box::new(le(ceiling)?))),
            Relation::Eq | Relation::Ne if &ceiling % &scale != BigInt::ZERO =>
                Some(Condition::Constant(relation == Relation::Ne)),
            Relation::Eq | Relation::Ne => self.compare_basis(path, &(ceiling / scale), relation),
        }
    }

    pub(super) fn compare_constant(&self, path: &PathCondition, point: &BigInt, relation: Relation) -> Option<Condition> {
        if self.is_basis() { return self.compare_basis(path, point, relation); }
        self.compare_scaled_zero(path, &BigInt::from(1_u8), &-point, relation)
    }

    fn compare_basis(&self, path: &PathCondition, point: &BigInt, relation: Relation) -> Option<Condition> {
        if self.denominator.bounds(path).low? <= BigInt::ZERO || self.numerator.bounds(path).low? < BigInt::ZERO {
            return None;
        }
        let (point, relation) = if self.negative {
            (-point, super::scalar_order::reverse_relation(relation))
        } else { (point.clone(), relation) };
        // For an integer d > 0:
        //   floor(n/d) <= k  iff  d > floor(n/(k+1))  (k >= 0)
        //   floor(n/d) >= k  iff  d <= floor(n/k)      (k > 0)
        let compare = |numerator: &ScaledInteger, factor: &BigInt, relation| {
            let deadline = ScaledInteger { term: self.denominator.term.clone(),
                scale: &self.denominator.scale * factor, bias: &self.denominator.bias * factor };
            super::pure::integer_comparison(path, &Value::ScaledInteger(numerator.clone()),
                &Value::ScaledInteger(deadline), relation)
        };
        let at_most = |bound: &BigInt| {
            if bound < &BigInt::ZERO { return Some(Condition::Constant(false)); }
            let next = bound + 1_u8;
            match &self.numerator {
                Numerator::Fixed(n) => Some(self.denominator.compare_to(&(n / next), Relation::Gt)),
                Numerator::Affine(n) => compare(n, &next, Relation::Lt),
            }
        };
        let at_least = |bound: &BigInt| {
            if bound <= &BigInt::ZERO { return Some(Condition::Constant(true)); }
            match &self.numerator {
                Numerator::Fixed(n) => Some(self.denominator.compare_to(&(n / bound), Relation::Le)),
                Numerator::Affine(n) => compare(n, bound, Relation::Ge),
            }
        };
        Some(match relation {
            Relation::Le => at_most(&point)?,
            Relation::Lt => at_most(&(point - 1_u8))?,
            Relation::Ge => at_least(&point)?,
            Relation::Gt => at_least(&(point + 1_u8))?,
            Relation::Eq | Relation::Ne => {
                let equals = Condition::And(Box::new(at_most(&point)?), Box::new(at_least(&point)?));
                if relation == Relation::Eq { equals } else { Condition::Not(Box::new(equals)) }
            }
        })
    }
}


// Integer Newton iteration from a power-of-two upper bound. Work is
// determined by the actual numerator width, not its number of values.
fn square_root(value: &BigInt) -> BigInt {
    let value = value.magnitude();
    if value == &BigUint::ZERO { return BigInt::ZERO; }
    let mut bound = BigUint::from(1_u8) << value.bits().div_ceil(2);
    loop {
        let next = (&bound + value / &bound) >> 1_u8;
        if next >= bound { return BigInt::from(bound); }
        bound = next;
    }
}
