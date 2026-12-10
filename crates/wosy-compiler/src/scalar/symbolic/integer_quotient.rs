//! Exact truncation of a dense mathematical integer coordinate by a
//! nonzero observed constant. Decisions are inverse cuts on the original
//! coordinate, not sampled quotient values or a new free variable.

use num_bigint::BigInt;
use super::{Condition, ConditionFact, Difference, IntegerBounds, PathCondition, Relation, Value};

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct IntegerQuotient {
    numerator: Difference,
    divisor: BigInt,
    step: BigInt,
    offset: BigInt,
    rounding: QuotientRounding,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum QuotientRounding { Trunc, Floor, Ceil }

impl IntegerQuotient {
    pub(super) fn new(numerator: Difference, divisor: BigInt) -> Option<Self> {
        let (numerator, divisor) = if divisor < BigInt::ZERO { (numerator.negate(), -divisor) }
            else { (numerator, divisor) };
        (divisor > BigInt::from(1_u8)).then_some(Self { numerator, divisor, step: BigInt::from(1), offset: BigInt::ZERO, rounding: QuotientRounding::Trunc })
    }

    /// Arithmetic right shift corresponds to mathematical floor, not
    /// signed truncation. On unsigned inputs the same formula is exact.
    pub(super) fn floor(numerator: Difference, divisor: BigInt) -> Option<Self> {
        if divisor <= BigInt::from(1_u8) { return None; }
        Some(Self { numerator, divisor, step: BigInt::from(1), offset: BigInt::ZERO, rounding: QuotientRounding::Floor })
    }

    pub(super) fn floor_again(&self, path: &PathCondition, divisor: BigInt)
        -> Option<Vec<(PathCondition, Self)>>
    {
        if divisor <= BigInt::ZERO { return None; }
        if &self.step % &divisor == BigInt::ZERO && &self.offset % &divisor == BigInt::ZERO {
            return Some(vec![(path.clone(), Self {
                step: &self.step / &divisor, offset: &self.offset / divisor, ..self.clone()
            })]);
        }
        if self.step != BigInt::from(1) { return None; }
        // floor((floor(n/d) + c)/p) = floor((n + c*d)/(d*p)).
        // If the inner value was a ceil, its original numerator is
        // translated by d-1. For truncation, the sign of the *original*
        // numerator decides which identity applies.
        let denominator = &self.divisor * divisor;
        let offset = &self.offset * &self.divisor;
        let shifted = |adjustment: BigInt| Self::floor(
            self.numerator.translate(&offset + adjustment), denominator.clone());
        let plain = || shifted(BigInt::ZERO);
        let ceiling = || shifted(&self.divisor - 1_u8);
        match self.rounding {
            QuotientRounding::Floor => Some(vec![(path.clone(), plain()?)]),
            QuotientRounding::Ceil => Some(vec![(path.clone(), ceiling()?)]),
            QuotientRounding::Trunc => {
                let condition = Condition::Compare(self.numerator.clone(), Relation::Ge);
                let plain = plain()?;
                let ceiling = ceiling()?;
                Some(path.refine(&condition, true).into_iter().map(|path| (path, plain.clone()))
                    .chain(path.refine(&condition, false).into_iter().map(|path| (path, ceiling.clone())))
                    .collect())
            }
        }
    }

    pub(super) fn translated(&self, offset: BigInt) -> Self {
        Self { offset: &self.offset + offset, ..self.clone() }
    }

    pub(super) fn negated(&self) -> Self {
        let rounding = match self.rounding {
            QuotientRounding::Trunc => QuotientRounding::Trunc,
            QuotientRounding::Floor => QuotientRounding::Ceil,
            QuotientRounding::Ceil => QuotientRounding::Floor,
        };
        Self { numerator: self.numerator.negate(), offset: -&self.offset, rounding, ..self.clone() }
    }

    pub(super) fn scaled(&self, factor: &BigInt) -> Option<Self> {
        if factor == &BigInt::ZERO { return None; }
        let mut value = if factor < &BigInt::ZERO { self.negated() } else { self.clone() };
        let magnitude = BigInt::from(factor.magnitude().clone());
        value.step *= &magnitude;
        value.offset *= &magnitude;
        Some(value)
    }

    pub(super) fn step(&self) -> &BigInt { &self.step }
    pub(super) fn offset(&self) -> &BigInt { &self.offset }

    pub(super) fn affine_parts(&self) -> (Self, &BigInt, &BigInt) {
        (Self { step: BigInt::from(1), offset: BigInt::ZERO, ..self.clone() }, &self.step, &self.offset)
    }

    pub(super) fn combine(&self, other: &Self, subtract: bool) -> Option<Value> {
        let (basis, a, offset_a) = self.affine_parts();
        let (other_basis, b, offset_b) = other.affine_parts();
        let signed_b = if basis == other_basis { b.clone() }
            else if basis == other_basis.negated() { -b }
            else { return None; };
        let factor = if subtract { a - signed_b } else { a + signed_b };
        let offset = if subtract { offset_a - offset_b } else { offset_a + offset_b };
        Some(match basis.scaled(&factor) {
            Some(value) => Value::IntegerQuotient(value.translated(offset)),
            None => Value::Integer(super::Term::constant(offset)),
        })
    }

    pub(super) fn divided(&self, divisor: BigInt) -> Option<Self> {
        if divisor == BigInt::ZERO { return None; }
        if &self.step % &divisor == BigInt::ZERO && &self.offset % &divisor == BigInt::ZERO {
            let mut value = if divisor < BigInt::ZERO { self.negated() } else { self.clone() };
            let magnitude = BigInt::from(divisor.magnitude().clone());
            value.step /= &magnitude;
            value.offset /= magnitude;
            return Some(value);
        }
        if self.step != BigInt::from(1) || self.offset != BigInt::ZERO
            || self.rounding != QuotientRounding::Trunc { return None; }
        Self::new(self.numerator.clone(), &self.divisor * divisor)
    }

    pub(super) fn uses_preexisting_inputs(&self, boundary: &super::InputBoundary) -> bool {
        self.numerator.left.uses_preexisting_inputs(boundary) &&
            self.numerator.right.uses_preexisting_inputs(boundary)
    }

    pub(super) fn bounds(&self, path: &PathCondition) -> IntegerBounds {
        let bounds = path.integers().difference_bounds(&self.numerator);
        IntegerBounds {
            low: bounds.low.as_ref().map(|value| self.value_at(value)),
            high: bounds.high.as_ref().map(|value| self.value_at(value)),
        }
    }

    fn value_at(&self, value: &BigInt) -> BigInt {
        let truncated = value / &self.divisor;
        let correction = match self.rounding {
            QuotientRounding::Floor if value < &BigInt::ZERO && value % &self.divisor != BigInt::ZERO => -1_i8,
            QuotientRounding::Ceil if value > &BigInt::ZERO && value % &self.divisor != BigInt::ZERO => 1_i8,
            _ => 0,
        };
        (truncated + correction) * &self.step + &self.offset
    }

    fn at_least(&self, quotient: &BigInt) -> Condition {
        let translated = quotient - &self.offset;
        let quotient = &translated / &self.step
            + u8::from(&translated % &self.step > BigInt::ZERO);
        let mut cut = &self.divisor * &quotient;
        if self.rounding == QuotientRounding::Ceil ||
            (self.rounding == QuotientRounding::Trunc && quotient <= BigInt::ZERO)
        { cut -= &self.divisor - 1_u8; }
        Condition::Compare(self.numerator.translate(-cut), Relation::Ge)
    }

    pub(super) fn against_constant(&self, point: &BigInt, relation: Relation) -> Condition {
        use Relation::*;
        if matches!(relation, Eq | Ne) && (point - &self.offset) % &self.step != BigInt::ZERO {
            // This point lies outside the carrier's residue class; no
            // original input can satisfy equality. Avoid splitting an
            // already closed decision into distinct witness fragments.
            return Condition::Constant(relation == Ne);
        }
        let not = |condition| Condition::Not(Box::new(condition));
        let next = || self.at_least(&(point + 1_u8));
        let equal = || Condition::And(Box::new(self.at_least(point)), Box::new(not(next())));
        match relation {
            Eq => equal(),
            Ne => not(equal()),
            Lt => not(self.at_least(point)),
            Le => not(next()),
            Gt => next(),
            Ge => self.at_least(point),
        }
    }

    fn against_input_coordinate(&self, path: &PathCondition, other: &Value, relation: Relation)
        -> Option<Condition>
    {
        use super::scalar_order::{compare_monotone_cuts, first_monotone_cut, reverse_relation};
        let source = Value::IntegerDifference(self.numerator.clone());
        let (input, step, bias) = match other {
            Value::Integer(_) | Value::IntegerDifference(_) => (other.clone(), BigInt::from(1), BigInt::ZERO),
            Value::ScaledInteger(value) =>
                (Value::IntegerDifference(value.term.clone()), value.scale.clone(), value.bias.clone()),
            _ => return None,
        };
        // For consecutive source integers the quotient increases by at
        // most one. A corresponding affine value with at least this step
        // makes (affine - quotient) monotone across the whole signed domain.
        if step < self.step { return None; }
        let displacement = super::pure::integer_separation(path, &input, &source)?;
        let offset = displacement.low?;
        if displacement.high? != offset { return None; }
        let bias = bias + offset * &step;
        compare_monotone_cuts(reverse_relation(relation), |strict, sense| {
            let cut = first_monotone_cut(path, &source, |original| {
                let delta = original * &step + &bias - self.value_at(original);
                Some(if strict { delta > BigInt::ZERO } else { delta >= BigInt::ZERO })
            })?;
            Some(Condition::Compare(self.numerator.translate(-cut), sense))
        })
    }

    pub(super) fn compare(path: &PathCondition, left: &Value, right: &Value, relation: Relation)
        -> Option<Condition>
    {
        use Relation::*;
        if let (Value::IntegerQuotient(a), Value::IntegerQuotient(b)) = (left, right) {
            if a == b { return Some(Condition::Constant(matches!(relation, Eq | Le | Ge))); }
            if let Some(delta) = a.combine(b, true) {
                return match delta {
                    Value::IntegerQuotient(quotient) => Some(quotient.against_constant(&BigInt::ZERO, relation)),
                    constant => {
                        let exact = super::pure::exact_integer_value(path, &constant)?;
                        IntegerBounds { low: Some(exact.clone()), high: Some(exact) }
                            .decide_zero(relation).map(Condition::Constant)
                    }
                };
            }
            if a.divisor == b.divisor && a.rounding == b.rounding && a.step == b.step {
                let fact = |check| super::pure::integer_comparison(path,
                    &Value::IntegerDifference(a.numerator.clone()),
                    &Value::IntegerDifference(b.numerator.clone()), check)
                    .map(|test| path.fact(&test));
                if fact(Eq) == Some(ConditionFact::AlwaysTrue) {
                    let difference = &a.offset - &b.offset;
                    return IntegerBounds { low: Some(difference.clone()), high: Some(difference) }
                        .decide_zero(relation).map(Condition::Constant);
                }
                if a.offset == b.offset {
                    // For floor/ceil all quotient fibres have width d.
                    // Truncation has the wider zero fibre [-d+1, d-1];
                    // outside a sign crossing, the ordinary width suffices.
                    let left = path.integers().difference_bounds(&a.numerator);
                    let right = path.integers().difference_bounds(&b.numerator);
                    let same_half = left.low.as_ref().zip(right.low.as_ref())
                        .is_some_and(|(x, y)| x >= &BigInt::ZERO && y >= &BigInt::ZERO)
                        || left.high.as_ref().zip(right.high.as_ref())
                            .is_some_and(|(x, y)| x <= &BigInt::ZERO && y <= &BigInt::ZERO);
                    let gap = if a.rounding == QuotientRounding::Trunc && !same_half {
                        &a.divisor * 2_u8 - 1_u8
                    } else { a.divisor.clone() };
                    let separated = |left: &Self, right: &Self| super::pure::integer_comparison(path,
                        &Value::IntegerDifference(left.numerator.translate(-&gap)),
                        &Value::IntegerDifference(right.numerator.clone()), Ge)
                        .is_some_and(|test| path.fact(&test) == ConditionFact::AlwaysTrue);
                    let ordered = if separated(a, b) { Some(Gt) }
                        else if separated(b, a) { Some(Lt) } else { None };
                    if let Some(order) = ordered {
                        return Some(Condition::Constant(relation == order || relation == Ne
                            || matches!((relation, order), (Le, Lt) | (Ge, Gt))));
                    }
                }
                let weak = match relation {
                    Lt | Ge => Some(Ge),
                    Gt | Le => Some(Le),
                    _ => None,
                };
                if a.offset == b.offset && weak.and_then(fact) == Some(ConditionFact::AlwaysTrue) {
                    return Some(Condition::Constant(matches!(relation, Le | Ge)));
                }
            }
        }
        if let Value::IntegerQuotient(a) = left {
            if let Some(point) = super::pure::exact_integer_value(path, right) {
                return Some(a.against_constant(&point, relation));
            }
            if let Some(condition) = a.against_input_coordinate(path, right, relation) { return Some(condition); }
        }
        if let Value::IntegerQuotient(b) = right {
            let reverse = super::scalar_order::reverse_relation(relation);
            if let Some(point) = super::pure::exact_integer_value(path, left) {
                return Some(b.against_constant(&point, reverse));
            }
            if let Some(condition) = b.against_input_coordinate(path, left, reverse) { return Some(condition); }
        }
        let a = super::pure::integer_bounds(path, left)?;
        let b = super::pure::integer_bounds(path, right)?;
        IntegerBounds {
            low: a.low.zip(b.high).map(|(left, right)| left - right),
            high: a.high.zip(b.low).map(|(left, right)| left - right),
        }.decide_zero(relation).map(Condition::Constant)
    }
}
