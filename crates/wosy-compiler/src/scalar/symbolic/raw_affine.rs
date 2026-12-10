//! Physical byte coordinates resolved from a typed element selection. A
//! symbolic element coordinate remains symbolic even when its stride is not 1.

use super::{Condition, Difference, IntegerBounds, PathCondition, Relation, Term, Value};
use num_bigint::BigInt;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RawByteAddress {
    input: Term,
    stride: u64,
    bias: BigInt,
}

impl RawByteAddress {
    pub(super) fn at(input: Term) -> Self {
        Self { input, stride: 1, bias: BigInt::ZERO }
    }

    pub(super) fn zero() -> Self {
        Self::at(Term::constant(0))
    }

    pub(super) fn translated(&self, displacement: impl Into<BigInt>) -> Self {
        Self { input: self.input.clone(), stride: self.stride, bias: &self.bias + displacement.into() }
    }

    pub(super) fn index(&self, path: &PathCondition, index: &Value, stride: u64) -> Option<Self> {
        if stride == 0 { return Some(self.clone()); }
        if let Some(count) = super::pure::exact_integer_value(path, index) {
            return Some(self.translated(count * stride));
        }
        let Value::Integer(index) = index else { return None; };
        if let Some(offset) = self.exact(path) {
            return Some(Self { input: index.clone(), stride, bias: offset });
        }
        // If the two coordinates differ by a proved constant, keep their
        // combined exact scale instead of inventing an unrelated byte offset.
        let delta = singleton(path.integers().difference_bounds(&Difference::new(index.clone(), self.input.clone())))?;
        Some(Self {
            input: self.input.clone(), stride: self.stride.checked_add(stride)?,
            bias: &self.bias + delta * stride,
        })
    }

    pub(super) fn aligned(&self, path: &PathCondition, alignment: u64) -> bool {
        if alignment == 0 { return false; }
        (self.stride % alignment == 0 && &self.bias % alignment == BigInt::ZERO)
            || self.exact(path).is_some_and(|offset| offset % alignment == BigInt::ZERO)
    }

    fn exact(&self, path: &PathCondition) -> Option<BigInt> {
        let amount = singleton(path.integers().bounds(&self.input))?;
        Some(amount * self.stride + &self.bias)
    }

    fn bounds(&self, path: &PathCondition) -> IntegerBounds {
        let source = path.integers().bounds(&self.input);
        IntegerBounds {
            low: source.low.map(|x| x * self.stride + &self.bias),
            high: source.high.map(|x| x * self.stride + &self.bias),
        }
    }

    /// Exact difference whenever the two coordinates have the same scale,
    /// a constant side, or a proved fixed displacement between their indices.
    fn difference(&self, other: &Self, path: &PathCondition) -> Option<(Difference, BigInt, BigInt)> {
        let bias = &self.bias - &other.bias;
        if self.stride == other.stride {
            return Some((Difference::new(self.input.clone(), other.input.clone()), self.stride.into(), bias));
        }
        if let Some(left) = self.exact(path) {
            return Some((Difference::new(Term::constant(0), other.input.clone()), other.stride.into(), left - &other.bias));
        }
        if let Some(right) = other.exact(path) {
            return Some((Difference::new(self.input.clone(), Term::constant(0)), self.stride.into(), &self.bias - right));
        }
        let relation = Difference::new(self.input.clone(), other.input.clone());
        let displacement = singleton(path.integers().difference_bounds(&relation))?;
        let signed_stride = BigInt::from(self.stride) - BigInt::from(other.stride);
        Some((Difference::new(other.input.clone(), Term::constant(0)), signed_stride,
            bias + displacement * self.stride))
    }

    pub(super) fn difference_bounds(&self, other: &Self, path: &PathCondition) -> IntegerBounds {
        if let Some((term, stride, bias)) = self.difference(other, path) {
            let mut bounds = path.integers().difference_bounds(&term);
            if stride < BigInt::ZERO { std::mem::swap(&mut bounds.low, &mut bounds.high); }
            return IntegerBounds {
                low: bounds.low.map(|n| n * &stride + &bias),
                high: bounds.high.map(|n| n * stride + bias),
            };
        }
        let left = self.bounds(path);
        let right = other.bounds(path);
        IntegerBounds {
            low: left.low.zip(right.high).map(|(a, b)| a - b),
            high: left.high.zip(right.low).map(|(a, b)| a - b),
        }
    }

    pub(super) fn compare(&self, other: &Self, path: &PathCondition, relation: Relation) -> Option<Condition> {
        let Some((term, step, bias)) = self.difference(other, path) else {
            let limits = self.difference_bounds(other, path);
            let (least, greatest) = (limits.low?, limits.high?);
            let zero = BigInt::ZERO;
            let truth = match relation {
                Relation::Eq if least > zero || greatest < zero => false,
                Relation::Ne if least > zero || greatest < zero => true,
                Relation::Lt if greatest < zero => true,
                Relation::Lt if least >= zero => false,
                Relation::Le if greatest <= zero => true,
                Relation::Le if least > zero => false,
                Relation::Ge if least >= zero => true,
                Relation::Ge if greatest < zero => false,
                Relation::Gt if least > zero => true,
                Relation::Gt if greatest <= zero => false,
                _ => return None,
            };
            return Some(Condition::Constant(truth));
        };
        let (term, step) = if step < BigInt::ZERO { (term.negate(), -step) } else { (term, step) };
        let ceiling = -bias;
        let le = |maximum: BigInt| Condition::Compare(term.translate(-maximum), Relation::Le);
        Some(match relation {
            Relation::Le => le(floor_quotient(ceiling, &step)),
            Relation::Lt => le(floor_quotient(ceiling - 1_u8, &step)),
            Relation::Ge => Condition::Not(Box::new(le(floor_quotient(ceiling - 1_u8, &step)))),
            Relation::Gt => Condition::Not(Box::new(le(floor_quotient(ceiling, &step)))),
            Relation::Eq | Relation::Ne if &ceiling % &step != BigInt::ZERO => Condition::Constant(relation == Relation::Ne),
            Relation::Eq | Relation::Ne => Condition::Compare(term.translate(-(ceiling / step)), relation),
        })
    }
}

fn singleton(bounds: IntegerBounds) -> Option<BigInt> {
    let low = bounds.low?;
    (bounds.high? == low).then_some(low)
}

fn floor_quotient(numerator: BigInt, divisor: &BigInt) -> BigInt {
    let (integral, remainder) = (&numerator / divisor, &numerator % divisor);
    if remainder < BigInt::ZERO { integral - 1_u8 } else { integral }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::{ConditionFact, EvaluationIds};

    #[test]
    fn chained_offsets_keep_a_proved_symbolic_displacement() {
        let mut ids = EvaluationIds::default();
        let first = Term::generated(ids.next());
        let second = Term::generated(ids.next());
        let path = PathCondition::default().constrain_integer(&first, 0, 63).unwrap();
        let displaced = Condition::Compare(
            Difference::new(second.clone(), first.clone()).translate(-BigInt::from(1)),
            Relation::Eq,
        );
        let [path] = path.refine(&displaced, true).try_into().expect("one affine guard");
        let origin = RawByteAddress::zero();
        let gap = origin.index(&path, &Value::Integer(first.clone()), 4).unwrap()
            .index(&path, &Value::Integer(second), 4).unwrap();
        let exact = origin.index(&path, &Value::Integer(first), 8).unwrap().translated(4);
        assert_eq!(path.fact(&gap.compare(&exact, &path, Relation::Eq).unwrap()), ConditionFact::AlwaysTrue);
        assert!(gap.aligned(&path, 4));
        assert!(!gap.aligned(&path, 8));
    }
}
