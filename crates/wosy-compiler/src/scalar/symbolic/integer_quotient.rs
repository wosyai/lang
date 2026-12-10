//! Exact truncation of a dense mathematical integer coordinate by a
//! nonzero observed constant. Decisions are inverse cuts on the original
//! coordinate, not sampled quotient values or a new free variable.

use num_bigint::BigInt;
use super::{Condition, ConditionFact, Difference, IntegerBounds, PathCondition, Relation, Value};

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct IntegerQuotient {
    numerator: Difference,
    divisor: BigInt,
    offset: BigInt,
}

impl IntegerQuotient {
    pub(super) fn new(numerator: Difference, divisor: BigInt) -> Option<Self> {
        let (numerator, divisor) = if divisor < BigInt::ZERO { (numerator.negate(), -divisor) }
            else { (numerator, divisor) };
        (divisor > BigInt::from(1_u8)).then_some(Self { numerator, divisor, offset: BigInt::ZERO })
    }

    pub(super) fn translated(&self, offset: BigInt) -> Self {
        Self { offset: &self.offset + offset, ..self.clone() }
    }

    pub(super) fn negated(&self) -> Self {
        Self { numerator: self.numerator.negate(), offset: -&self.offset, ..self.clone() }
    }

    pub(super) fn divided(&self, divisor: BigInt) -> Option<Self> {
        if self.offset != BigInt::ZERO { return None; }
        Self::new(self.numerator.clone(), &self.divisor * divisor)
    }

    pub(super) fn bounds(&self, path: &PathCondition) -> IntegerBounds {
        let bounds = path.integers().difference_bounds(&self.numerator);
        IntegerBounds {
            low: bounds.low.map(|value| value / &self.divisor + &self.offset),
            high: bounds.high.map(|value| value / &self.divisor + &self.offset),
        }
    }

    fn at_least(&self, quotient: &BigInt) -> Condition {
        let quotient = quotient - &self.offset;
        let mut cut = &self.divisor * &quotient;
        if quotient <= BigInt::ZERO { cut -= &self.divisor - 1_u8; }
        Condition::Compare(self.numerator.translate(-cut), Relation::Ge)
    }

    pub(super) fn against_constant(&self, point: &BigInt, relation: Relation) -> Condition {
        use Relation::*;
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

    pub(super) fn compare(path: &PathCondition, left: &Value, right: &Value, relation: Relation)
        -> Option<Condition>
    {
        use Relation::*;
        if let (Value::IntegerQuotient(a), Value::IntegerQuotient(b)) = (left, right) {
            if a == b { return Some(Condition::Constant(matches!(relation, Eq | Le | Ge))); }
            if a.divisor == b.divisor && a.offset == b.offset {
                let fact = |check| super::pure::integer_comparison(path,
                    &Value::IntegerDifference(a.numerator.clone()),
                    &Value::IntegerDifference(b.numerator.clone()), check)
                    .map(|test| path.fact(&test));
                if fact(Eq) == Some(ConditionFact::AlwaysTrue) {
                    return Some(Condition::Constant(matches!(relation, Eq | Le | Ge)));
                }
                let weak = match relation {
                    Lt | Ge => Some(Ge),
                    Gt | Le => Some(Le),
                    _ => None,
                };
                if weak.and_then(fact) == Some(ConditionFact::AlwaysTrue) {
                    return Some(Condition::Constant(matches!(relation, Le | Ge)));
                }
            }
        }
        if let Value::IntegerQuotient(a) = left {
            if let Some(point) = super::pure::exact_integer_value(path, right) {
                return Some(a.against_constant(&point, relation));
            }
        }
        if let Value::IntegerQuotient(b) = right {
            if let Some(point) = super::pure::exact_integer_value(path, left) {
                return Some(b.against_constant(&point, super::scalar_order::reverse_relation(relation)));
            }
        }
        let a = super::pure::integer_bounds(path, left)?;
        let b = super::pure::integer_bounds(path, right)?;
        IntegerBounds {
            low: a.low.zip(b.high).map(|(left, right)| left - right),
            high: a.high.zip(b.low).map(|(left, right)| left - right),
        }.decide_zero(relation).map(Condition::Constant)
    }
}
