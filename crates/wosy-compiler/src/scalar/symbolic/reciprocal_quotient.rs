//! A monotonically projected truncating quotient with fixed numerator
//! and an actual affine divisor whose sign is known on the current path.
use super::{Condition, ConditionFact, InputBoundary, IntegerBounds, IntegerType, PathCondition, Relation, ScaledInteger, Value};
use num_bigint::BigInt;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct ReciprocalQuotient {
    numerator: BigInt,
    denominator: ScaledInteger,
    negative: bool,
}

impl ReciprocalQuotient {
    pub(super) fn observed(ty: &IntegerType, path: &PathCondition, numerator: BigInt, denominator: &Value)
        -> Option<Self>
    {
        let denominator = match denominator {
            Value::ScaledInteger(denominator) => denominator.clone(),
            _ => ScaledInteger {
                term: super::pure::as_difference(denominator)?, scale: 1.into(), bias: BigInt::ZERO,
            },
        };
        let bounds = denominator.bounds(path);
        let divisor_negative = if bounds.low? > BigInt::ZERO { false }
            else if bounds.high? < BigInt::ZERO { true }
            else { return None; };
        let negative = (numerator < BigInt::ZERO) != divisor_negative;
        let divisor = if divisor_negative { denominator.negated() } else { denominator };
        let value = Self { numerator: BigInt::from(numerator.magnitude().clone()), denominator: divisor, negative };
        let limits = value.bounds(path)?;
        (limits.low.as_ref()? >= ty.low() && limits.high.as_ref()? <= ty.high()).then_some(value)
    }

    pub(super) fn bounds(&self, path: &PathCondition) -> Option<IntegerBounds> {
        let IntegerBounds { low, high } = self.denominator.bounds(path);
        let (low, high) = (low?, high?);
        if low <= BigInt::ZERO { return None; }
        let (a, b) = (&self.numerator / high, &self.numerator / low);
        let (a, b) = if self.negative { (-b, -a) } else { (a, b) };
        Some(IntegerBounds { low: Some(a), high: Some(b) })
    }

    pub(super) fn compare_related(&self, path: &PathCondition, other: &Self, relation: Relation) -> Option<Condition> {
        if self.numerator != other.numerator || self.negative != other.negative { return None; }
        if self.denominator.bounds(path).low? <= BigInt::ZERO
            || other.denominator.bounds(path).low? <= BigInt::ZERO
        { return None; }
        let compare_divisors = |relation| {
            super::pure::integer_comparison(path, &Value::ScaledInteger(self.denominator.clone()),
                &Value::ScaledInteger(other.denominator.clone()), relation)
                .is_some_and(|test| path.fact(&test) == ConditionFact::AlwaysTrue)
        };
        if compare_divisors(Relation::Eq) {
            return Some(Condition::Constant(matches!(relation, Relation::Eq | Relation::Le | Relation::Ge)));
        }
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
        self.denominator.term.left.uses_preexisting_inputs(boundary)
            && self.denominator.term.right.uses_preexisting_inputs(boundary)
    }

    pub(super) fn compare_constant(&self, path: &PathCondition, point: &BigInt, relation: Relation) -> Option<Condition> {
        if self.denominator.bounds(path).low? <= BigInt::ZERO { return None; }
        let (point, relation) = if self.negative {
            (-point, super::scalar_order::reverse_relation(relation))
        } else { (point.clone(), relation) };
        // For an integer d > 0:
        //   floor(n/d) <= k  iff  d > floor(n/(k+1))  (k >= 0)
        //   floor(n/d) >= k  iff  d <= floor(n/k)      (k > 0)
        let at_most = |bound: &BigInt| if bound < &BigInt::ZERO { Condition::Constant(false) }
            else { self.denominator.compare_to(&(&self.numerator / (bound + 1_u8)), Relation::Gt) };
        let at_least = |bound: &BigInt| if bound <= &BigInt::ZERO { Condition::Constant(true) }
            else { self.denominator.compare_to(&(&self.numerator / bound), Relation::Le) };
        Some(match relation {
            Relation::Le => at_most(&point),
            Relation::Lt => at_most(&(point - 1_u8)),
            Relation::Ge => at_least(&point),
            Relation::Gt => at_least(&(point + 1_u8)),
            Relation::Eq | Relation::Ne => {
                let equals = Condition::And(Box::new(at_most(&point)), Box::new(at_least(&point)));
                if relation == Relation::Eq { equals } else { Condition::Not(Box::new(equals)) }
            }
        })
    }
}
