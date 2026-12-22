//! Exact integer language values of the form scale * (left - right) + bias.
//! Their comparisons re-use the same scaled difference as byte geometry.
use num_bigint::BigInt;
use super::{Condition, Difference, IntegerBounds, PathCondition, Relation};

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct ScaledInteger {
    pub(super) term: Difference,
    pub(super) scale: BigInt,
    pub(super) bias: BigInt,
}

impl ScaledInteger {
    /// If the exact affine images have incompatible residues, they cannot
    /// intersect even when their intervals overlap and the indices are
    /// independent. Compatible residues are not proof of alias.
    pub(super) fn incompatible_residue(&self, other: &Self) -> bool {
        let mut left = self.scale.magnitude().clone();
        let mut right = other.scale.magnitude().clone();
        while right != num_bigint::BigUint::ZERO {
            let remainder = left % &right;
            left = right;
            right = remainder;
        }
        left > num_bigint::BigUint::from(1_u8) &&
            (&self.bias - &other.bias) % BigInt::from(left) != BigInt::ZERO
    }

    pub(super) fn bounds(&self, path: &PathCondition) -> IntegerBounds {
        let mut bounds = path.integers().difference_bounds(&self.term);
        if self.scale < BigInt::ZERO { std::mem::swap(&mut bounds.low, &mut bounds.high); }
        IntegerBounds {
            low: bounds.low.map(|x| x * &self.scale + &self.bias),
            high: bounds.high.map(|x| x * &self.scale + &self.bias),
        }
    }

    pub(super) fn compare_to(&self, point: &BigInt, relation: Relation) -> Condition {
        compare_scaled(self.term.clone(), self.scale.clone(), &self.bias - point, relation)
    }

    pub(super) fn translated(&self, bias: BigInt) -> Self {
        Self { term: self.term.clone(), scale: self.scale.clone(), bias: &self.bias + bias }
    }

    pub(super) fn negated(&self) -> Self {
        Self { term: self.term.clone(), scale: -&self.scale, bias: -&self.bias }
    }
}

/// Refine a sum's already-known independent lower bound by crossing the
/// endpoints of two scaled differences. The decompositions denote the same
/// quantity. Move the smaller weight once, without enumerating its values
/// or searching for endpoint bounds that are already known.
pub(super) fn crossed_floor(
    path: &PathCondition, left: &ScaledInteger, right: &ScaledInteger,
    left_floor: &BigInt, right_floor: &BigInt,
) -> Option<BigInt> {
    let positive = |value: &ScaledInteger| {
        if value.scale < BigInt::ZERO { (value.term.negate(), -&value.scale) }
        else { (value.term.clone(), value.scale.clone()) }
    };
    let (lhs, a) = positive(left);
    let (rhs, b) = positive(right);
    let moved = (&a).min(&b);
    if moved == &BigInt::ZERO { return None; }
    let a_remainder = &a - moved;
    let b_remainder = &b - moved;
    let crossed_left = Difference::new(lhs.left.clone(), rhs.right.clone());
    let crossed_right = Difference::new(rhs.left.clone(), lhs.right.clone());
    let cut = path.integers().difference_floor(&crossed_left)?
        + path.integers().difference_floor(&crossed_right)?;
    let lhs_unmoved = if a_remainder == BigInt::ZERO { BigInt::ZERO }
        else { ((left_floor - &left.bias) / &a) * a_remainder };
    let rhs_unmoved = if b_remainder == BigInt::ZERO { BigInt::ZERO }
        else { ((right_floor - &right.bias) / &b) * b_remainder };
    Some(cut * moved + lhs_unmoved + rhs_unmoved + &left.bias + &right.bias)
}

/// Turn an exact strided coordinate into a true constraint on the operand;
/// equality with a point outside its residue class is provably impossible.
pub(super) fn compare_scaled(term: Difference, step: BigInt, bias: BigInt, relation: Relation) -> Condition {
    if step == BigInt::ZERO {
        let singleton = IntegerBounds { low: Some(bias.clone()), high: Some(bias) };
        return Condition::Constant(singleton.decide_zero(relation).expect("singleton comparison"));
    }
    let (term, step) = if step < BigInt::ZERO { (term.negate(), -step) } else { (term, step) };
    let ceiling = -bias;
    let le = |maximum: BigInt| Condition::Compare(term.translate(-maximum), Relation::Le);
    match relation {
        Relation::Le => le(floor_quotient(ceiling, &step)),
        Relation::Lt => le(floor_quotient(ceiling - 1_u8, &step)),
        Relation::Ge => Condition::Not(Box::new(le(floor_quotient(ceiling - 1_u8, &step)))),
        Relation::Gt => Condition::Not(Box::new(le(floor_quotient(ceiling, &step)))),
        Relation::Eq | Relation::Ne if &ceiling % &step != BigInt::ZERO => Condition::Constant(relation == Relation::Ne),
        Relation::Eq | Relation::Ne => Condition::Compare(term.translate(-(ceiling / step)), relation),
    }
}

pub(super) fn floor_quotient(numerator: BigInt, divisor: &BigInt) -> BigInt {
    let (integral, remainder) = (&numerator / divisor, &numerator % divisor);
    if remainder < BigInt::ZERO { integral - 1_u8 } else { integral }
}
