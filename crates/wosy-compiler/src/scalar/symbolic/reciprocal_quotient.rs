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
    fn same_magnitude(&self, other: &Self, path: &PathCondition) -> bool {
        if self == other { return true; }
        let value = |term: &Self| match term {
            Self::Fixed(value) => Value::Integer(super::Term::constant(value.clone())),
            Self::Affine(value) => Value::ScaledInteger(value.clone()),
        };
        observed_equal(path, &value(self), &value(other))
    }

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

fn observed_equal(path: &PathCondition, left: &Value, right: &Value) -> bool {
    super::pure::integer_comparison(path, left, right, Relation::Eq)
        .is_some_and(|comparison| path.fact(&comparison) == ConditionFact::AlwaysTrue)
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

    fn matching_denominator(&self, other: &Self, path: &PathCondition, relation: Relation) -> bool {
        super::pure::integer_comparison(path, &Value::ScaledInteger(self.denominator.clone()),
            &Value::ScaledInteger(other.denominator.clone()), relation)
            .is_some_and(|test| path.fact(&test) == ConditionFact::AlwaysTrue)
    }

    /// Reduction is used solely to recognize equal mathematical quotients.
    /// The recorded dividend and divisor are never rewritten: a remainder,
    /// allocation extent or a later raw observation still owns those inputs.
    fn reduced_parts(&self) -> Option<(Numerator, ScaledInteger)> {
        fn common(scale: &BigInt, bias: &BigInt) -> BigInt {
            super::integer::nonnegative_gcd(
                BigInt::from(scale.magnitude().clone()), BigInt::from(bias.magnitude().clone()),
            )
        }
        let numerator_factor = match &self.numerator {
            Numerator::Fixed(value) => value.clone(),
            Numerator::Affine(value) => common(&value.scale, &value.bias),
        };
        let denominator_factor = common(&self.denominator.scale, &self.denominator.bias);
        let factor = super::integer::nonnegative_gcd(numerator_factor, denominator_factor);
        if factor <= BigInt::from(1_u8) { return None; }
        let reduce = |value: &ScaledInteger| ScaledInteger {
            term: value.term.clone(), scale: &value.scale / &factor, bias: &value.bias / &factor,
        };
        Some((match &self.numerator {
            Numerator::Fixed(value) => Numerator::Fixed(value / &factor),
            Numerator::Affine(value) => Numerator::Affine(reduce(value)),
        }, reduce(&self.denominator)))
    }

    fn matching_basis(&self, other: &Self, path: &PathCondition) -> bool {
        if self.numerator.same_magnitude(&other.numerator, path)
            && (self.denominator == other.denominator || self.matching_denominator(other, path, Relation::Eq))
        { return true; }
        let reduced_left = self.reduced_parts();
        let reduced_right = other.reduced_parts();
        if reduced_left.is_none() && reduced_right.is_none() { return false; }
        let (left_numerator, left_denominator) = reduced_left.as_ref().map(|(a, b)| (a, b))
            .unwrap_or((&self.numerator, &self.denominator));
        let (right_numerator, right_denominator) = reduced_right.as_ref().map(|(a, b)| (a, b))
            .unwrap_or((&other.numerator, &other.denominator));
        left_numerator.same_magnitude(right_numerator, path)
            && (left_denominator == right_denominator || observed_equal(path,
                &Value::ScaledInteger(left_denominator.clone()), &Value::ScaledInteger(right_denominator.clone())))
    }

    fn orientation_of(&self, other: &Self) -> i8 {
        if self.negative == other.negative { 1 } else { -1 }
    }

    pub(super) fn combine(&self, other: &Self, subtract: bool, path: &PathCondition) -> Option<Value> {
        if !self.matching_basis(other, path) { return None; }
        let sign = if subtract { -1_i8 } else { 1_i8 };
        let scale = &self.scale + &other.scale * (sign * self.orientation_of(other));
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
        if self.denominator.bounds(path).low? <= BigInt::ZERO
            || other.denominator.bounds(path).low? <= BigInt::ZERO || self.numerator.bounds(path).low? < BigInt::ZERO
        { return None; }
        if self.matching_basis(other, path) {
            let bias = &self.bias - &other.bias;
            let scale = &self.scale - &other.scale * self.orientation_of(other);
            if scale == BigInt::ZERO {
                let delta = IntegerBounds { low: Some(bias.clone()), high: Some(bias) };
                return delta.decide_zero(relation).map(Condition::Constant);
            }
            let basis = Self { scale: 1.into(), bias: BigInt::ZERO, ..self.clone() };
            return basis.compare_scaled_zero(path, &scale, &bias, relation);
        }
        if self.negative != other.negative || self.bias != other.bias || self.scale != other.scale
            || !self.numerator.same_magnitude(&other.numerator, path)
        { return None; }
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
        self.matching_denominator(other, path, denominator).then_some(Condition::Constant(matches!(relation, Relation::Le | Relation::Ge)))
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


/// Exact n - trunc(n/d)*d, with both observed operand coordinates.
/// Its enclosure is not a new independent integer or a dense image.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct DivisorRemainder {
    quotient: ReciprocalQuotient,
    numerator_negative: bool,
    divisor_negative: bool,
}

impl DivisorRemainder {
    pub(super) fn observed(ty: &IntegerType, path: &PathCondition, numerator: &Value, divisor: &Value)
        -> Option<Self>
    {
        // The mechanical operation is only modeled when the actual
        // quotient is defined, including the signed minimum case.
        let quotient = ReciprocalQuotient::observed(ty, path, numerator, divisor)?;
        let numerator_negative = super::pure::integer_bounds(path, numerator)?.high? < BigInt::ZERO;
        let divisor_negative = super::pure::integer_bounds(path, divisor)?.high? < BigInt::ZERO;
        Some(Self { quotient, numerator_negative, divisor_negative })
    }

    pub(super) fn bounds(&self, path: &PathCondition) -> Option<IntegerBounds> {
        let numerator = self.quotient.numerator.bounds(path);
        let denominator = self.quotient.denominator.bounds(path);
        if numerator.low? < BigInt::ZERO || denominator.low? <= BigInt::ZERO { return None; }
        let maximum = numerator.high?.min(denominator.high? - 1_u8);
        if self.numerator_negative {
            Some(IntegerBounds { low: Some(-maximum), high: Some(BigInt::ZERO) })
        } else {
            Some(IntegerBounds { low: Some(BigInt::ZERO), high: Some(maximum) })
        }
    }

    fn numerator_value(&self) -> Value {
        match &self.quotient.numerator {
            Numerator::Fixed(value) => Value::Integer(super::Term::constant(
                if self.numerator_negative { -value } else { value.clone() })),
            Numerator::Affine(value) => Value::ScaledInteger(
                if self.numerator_negative { value.negated() } else { value.clone() }),
        }
    }

    fn divisor_value(&self) -> Value {
        Value::ScaledInteger(if self.divisor_negative { self.quotient.denominator.negated() }
            else { self.quotient.denominator.clone() })
    }

    /// Both the remainder and q*d depend on the signed numerator and
    /// the divisor's magnitude, not its sign. Use actual typed numeric
    /// observations only, never a matching interval or an activation ID.
    pub(super) fn same_division_on(&self, other: &Self, path: &PathCondition) -> bool {
        self == other || (observed_equal(path, &self.numerator_value(), &other.numerator_value())
            && self.quotient.matching_denominator(&other.quotient, path, Relation::Eq))
    }

    fn source_bounds(&self, path: &PathCondition) -> Option<IntegerBounds> {
        let value = self.quotient.numerator.bounds(path);
        if value.low.as_ref()? < &BigInt::ZERO { return None; }
        if self.numerator_negative {
            Some(IntegerBounds { low: value.high.map(|n| -n), high: value.low.map(|n| -n) })
        } else { Some(value) }
    }

    pub(super) fn restored_numerator(&self, ty: &IntegerType, path: &PathCondition) -> Option<Value> {
        let original = self.source_bounds(path)?;
        (original.low.as_ref()? >= ty.low() && original.high.as_ref()? <= ty.high())
            .then(|| self.numerator_value())
    }

    pub(super) fn matches_numerator(&self, path: &PathCondition, value: &Value) -> bool {
        super::pure::integer_comparison(path, &self.numerator_value(), value, Relation::Eq)
            .is_some_and(|condition| path.fact(&condition) == ConditionFact::AlwaysTrue)
    }

    pub(super) fn multiple_for(ty: &IntegerType, path: &PathCondition, quotient: &ReciprocalQuotient, divisor: &Value)
        -> Option<Self>
    {
        if !quotient.is_basis() { return None; }
        let bounds = super::pure::integer_bounds(path, divisor)?;
        let divisor_negative = if bounds.low? > BigInt::ZERO { false }
            else if bounds.high? < BigInt::ZERO { true }
            else { return None; };
        let observation = Self { quotient: quotient.clone(), numerator_negative: quotient.negative != divisor_negative,
            divisor_negative };
        observation.restored_numerator(ty, path)?;
        let same = super::pure::integer_comparison(path, divisor, &observation.divisor_value(), Relation::Eq)?;
        (path.fact(&same) == ConditionFact::AlwaysTrue).then_some(observation)
    }

    fn multiple_bounds(&self, path: &PathCondition) -> Option<IntegerBounds> {
        let magnitude = self.quotient.numerator.bounds(path);
        let divisor = self.quotient.denominator.bounds(path);
        let (input_low, bound, divisor_high) = (magnitude.low?, divisor.low?, divisor.high?);
        if input_low < BigInt::ZERO || bound <= BigInt::ZERO { return None; }
        let mut smallest = &input_low / &divisor_high;
        if smallest == BigInt::ZERO {
            let nonzero = self.quotient.compare_constant(path, &BigInt::ZERO, Relation::Ne);
            if nonzero.is_some_and(|condition| path.fact(&condition) == ConditionFact::AlwaysTrue) {
                smallest = 1_u8.into();
            }
        }
        // The remainder is an integer in [0, |d|-1]; consequently
        // |q*d| is also at least |n|-|d|+1. Keep the correlation when
        // both limbs are exact affine observations of live DBM terms.
        let negative_divisor_high = -divisor_high;
        let mut lower = (smallest * bound).max(&input_low + &negative_divisor_high + 1_u8);
        if let Numerator::Affine(numerator) = &self.quotient.numerator {
            let negative_divisor = self.quotient.denominator.negated();
            if let Some(minimum) = super::scaled_integer::crossed_floor(
                path, numerator, &negative_divisor, &input_low, &negative_divisor_high,
            ) {
                lower = lower.max(minimum + 1_u8);
            }
        }
        let upper = magnitude.high?;
        Some(if self.numerator_negative { IntegerBounds { low: Some(-upper), high: Some(-lower) } }
            else { IntegerBounds { low: Some(lower), high: Some(upper) } })
    }

    /// Compare |q*d| to a fixed boundary when the live divisor range
    /// places that boundary in a single quotient band. This reduces to
    /// an exact predicate of the original q, not a sample of possible d.
    fn multiple_constant(&self, path: &PathCondition, point: &BigInt, relation: Relation) -> Option<Condition> {
        let (point, relation) = if self.numerator_negative {
            (-point, super::scalar_order::reverse_relation(relation))
        } else { (point.clone(), relation) };
        let divisor = self.quotient.denominator.bounds(path);
        let (low, high) = (divisor.low?, divisor.high?);
        if low <= BigInt::ZERO { return None; }
        let at_most = |limit: &BigInt| {
            if limit < &BigInt::ZERO { return Some(Condition::Constant(false)); }
            let band = limit / &low;
            if band != limit / &high { return None; }
            let (bound, relation) = if self.quotient.negative { (-band, Relation::Ge) }
                else { (band, Relation::Le) };
            self.quotient.compare_constant(path, &bound, relation)
        };
        let negate = |truth| Condition::Not(Box::new(truth));
        Some(match relation {
            Relation::Le => at_most(&point)?,
            Relation::Lt => at_most(&(point - 1_u8))?,
            Relation::Gt => negate(at_most(&point)?),
            Relation::Ge => negate(at_most(&(point - 1_u8))?),
            Relation::Eq | Relation::Ne => {
                let test = Condition::And(Box::new(at_most(&point)?), Box::new(negate(at_most(&(point - 1_u8))?)));
                if relation == Relation::Eq { test } else { negate(test) }
            }
        })
    }

    fn multiple_against(&self, path: &PathCondition, other: &Value, relation: Relation)
        -> Option<Condition>
    {
        self.multiple_bounds(path)?;
        if matches!(other, Value::DivisorMultiple(_) | Value::DivisorRemainder(_)) { return None; }
        let zero = Value::Integer(super::Term::constant(0));
        let quotient_boundary = if observed_equal(path, other, &zero) {
            Some(BigInt::ZERO)
        } else if observed_equal(path, other, &self.divisor_value()) {
            Some(BigInt::from(1_u8))
        } else { None };
        if let Some(point) = quotient_boundary {
            // Comparing P = q*d to 0 or the original d is a comparison
            // of the actual q with 0 or 1, reversed exactly for d < 0.
            let relation = if self.divisor_negative { super::scalar_order::reverse_relation(relation) }
                else { relation };
            return self.quotient.compare_constant(path, &point, relation);
        }
        if let Some(point) = super::pure::exact_integer_value(path, other) {
            if let Some(test) = self.multiple_constant(path, &point, relation) { return Some(test); }
        }
        if !self.matches_numerator(path, other) { return None; }
        let relation = if self.numerator_negative { super::scalar_order::reverse_relation(relation) }
            else { relation };
        // The truncated multiple never exceeds the magnitude of the
        // original dividend. Equality is not implied: d must divide n.
        match relation {
            Relation::Le => Some(Condition::Constant(true)),
            Relation::Gt => Some(Condition::Constant(false)),
            _ => None,
        }
    }

    pub(super) fn against(&self, path: &PathCondition, other: &Value, relation: Relation) -> Option<Condition> {
        if matches!(other, Value::DivisorRemainder(_)) { return None; }
        self.bounds(path)?;
        let numerator = self.numerator_value();
        let same_as = |input: &Value| super::pure::integer_comparison(path, other, input, Relation::Eq)
            .is_some_and(|test| path.fact(&test) == ConditionFact::AlwaysTrue);
        if same_as(&self.divisor_value()) {
            // Every defined remainder lies strictly inside (-|d|, |d|).
            let sign = if self.divisor_negative { 1_i8 } else { -1_i8 };
            let delta = IntegerBounds { low: Some(sign.into()), high: Some(sign.into()) };
            return delta.decide_zero(relation).map(Condition::Constant);
        }
        let quotient_zero = self.quotient.compare_constant(path, &BigInt::ZERO, Relation::Eq);
        if quotient_zero.as_ref().is_some_and(|zero| path.fact(zero) == ConditionFact::AlwaysTrue) {
            return super::pure::integer_comparison(path, &numerator, other, relation);
        }
        if !same_as(&numerator) { return None; }
        let relation = if self.numerator_negative { super::scalar_order::reverse_relation(relation) } else { relation };
        // A nonnegative remainder is at most its numerator; equality is
        // exactly the zero-quotient path (d is known nonzero).
        match relation {
            Relation::Le => Some(Condition::Constant(true)),
            Relation::Gt => Some(Condition::Constant(false)),
            Relation::Eq | Relation::Ge => quotient_zero,
            Relation::Ne | Relation::Lt => Some(Condition::Not(Box::new(quotient_zero?))),
        }
    }
}

/// An affine observation of q*d, tied to the same two live operands as
/// the accompanying quotient/remainder. The offset is mathematical; an
/// ordinary numeric operation must prove its result ABI before making it.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct DivisorMultiple {
    product: std::sync::Arc<DivisorRemainder>,
    scale: BigInt,
    bias: BigInt,
}

impl DivisorMultiple {
    pub(super) fn exact(product: std::sync::Arc<DivisorRemainder>) -> Self {
        Self { product, scale: 1_u8.into(), bias: BigInt::ZERO }
    }

    pub(super) fn affine_parts(&self) -> (&std::sync::Arc<DivisorRemainder>, &BigInt, &BigInt) {
        (&self.product, &self.scale, &self.bias)
    }

    pub(super) fn original(&self) -> Option<&std::sync::Arc<DivisorRemainder>> {
        (&self.scale == &BigInt::from(1_u8) && self.bias == BigInt::ZERO).then_some(&self.product)
    }

    pub(super) fn bounds(&self, path: &PathCondition) -> Option<IntegerBounds> {
        let mut bounds = self.product.multiple_bounds(path)?;
        if self.scale < BigInt::ZERO { std::mem::swap(&mut bounds.low, &mut bounds.high); }
        Some(IntegerBounds {
            low: bounds.low.map(|value| value * &self.scale + &self.bias),
            high: bounds.high.map(|value| value * &self.scale + &self.bias),
        })
    }

    pub(super) fn affine_image(&self, scale: &BigInt, bias: &BigInt) -> Option<Self> {
        if scale == &BigInt::ZERO { return None; }
        Some(Self {
            product: self.product.clone(), scale: &self.scale * scale, bias: &self.bias * scale + bias,
        })
    }

    pub(super) fn mathematical_affine(&self, ty: &IntegerType, path: &PathCondition,
        scale: &BigInt, bias: &BigInt) -> Option<Self>
    {
        let value = self.affine_image(scale, bias)?;
        let bounds = value.bounds(path)?;
        (bounds.low.as_ref()? >= ty.low() && bounds.high.as_ref()? <= ty.high()).then_some(value)
    }

    pub(super) fn uses_preexisting_inputs(&self, boundary: &InputBoundary) -> bool {
        self.product.quotient.uses_preexisting_inputs(boundary)
    }

    /// Sufficient, not equivalent, cuts for an unsigned byte extent
    /// scale*(n-rem)+bias. They classify part of a straddling target bound
    /// without treating the remainder or the divisor as independent input.
    pub(super) fn unsigned_extent_cuts(&self, path: &PathCondition, ceiling: &BigInt)
        -> Option<(Condition, Condition)>
    {
        if self.product.numerator_negative || self.scale <= BigInt::ZERO || self.bias < BigInt::ZERO {
            return None;
        }
        let max_divisor = self.product.quotient.denominator.bounds(path).high?;
        let magnitude_ceiling = super::scaled_integer::floor_quotient(ceiling - &self.bias, &self.scale);
        let numerator = self.product.numerator_value();
        let relative = |limit, relation| super::pure::integer_comparison(path, &numerator,
            &Value::Integer(super::Term::constant(limit)), relation);
        let certainly_within = relative(magnitude_ceiling.clone(), Relation::Le)?;
        let certainly_outside = relative(magnitude_ceiling + max_divisor - 1_u8, Relation::Gt)?;
        Some((certainly_within, certainly_outside))
    }

    pub(super) fn against(&self, path: &PathCondition, other: &Value, relation: Relation)
        -> Option<Condition>
    {
        if let Value::DivisorMultiple(other) = other {
            if self.product.same_division_on(&other.product, path) {
                return Self::against_shifted(&self.product, path, &self.scale - &other.scale,
                    &self.bias - &other.bias, relation);
            }
            return None;
        }
        if let Some(constant) = super::pure::exact_integer_value(path, other) {
            return Self::against_shifted(&self.product, path, self.scale.clone(), &self.bias - constant, relation);
        }
        self.original()?.multiple_against(path, other, relation)
    }

    fn against_shifted(product: &DivisorRemainder, path: &PathCondition, mut scale: BigInt,
        mut bias: BigInt, mut relation: Relation) -> Option<Condition>
    {
        if scale == BigInt::ZERO {
            return IntegerBounds { low: Some(bias.clone()), high: Some(bias) }
                .decide_zero(relation).map(Condition::Constant);
        }
        if scale < BigInt::ZERO {
            scale = -scale;
            bias = -bias;
            relation = super::scalar_order::reverse_relation(relation);
        }
        let limit = -bias;
        let exact = &limit % &scale == BigInt::ZERO;
        let floor = super::scaled_integer::floor_quotient(limit, &scale);
        let (point, relation) = match relation {
            Relation::Eq | Relation::Ne if !exact => return Some(Condition::Constant(relation == Relation::Ne)),
            Relation::Le | Relation::Eq | Relation::Ne => (floor, relation),
            Relation::Lt => (if exact { floor - 1_u8 } else { floor }, Relation::Le),
            Relation::Ge => (if exact { floor } else { floor + 1_u8 }, Relation::Ge),
            Relation::Gt => (floor + 1_u8, Relation::Ge),
        };
        product.multiple_against(path, &Value::Integer(super::Term::constant(point)), relation)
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
