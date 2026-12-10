//! A monotonically projected truncating quotient with fixed numerator
//! and an actual affine divisor whose sign is known on the current path.
use super::{Condition, InputBoundary, IntegerBounds, IntegerType, PathCondition, Relation, ScaledInteger, Value};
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
