//! Physical byte coordinates resolved from a typed element selection. A
//! symbolic element coordinate remains symbolic even when its stride is not 1.

use super::{Condition, Difference, IntegerBounds, PathCondition, Relation, Term, Value};
use num_bigint::BigInt;
use std::{collections::BTreeMap, sync::Arc};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RawByteAddress {
    input: Term,
    stride: u64,
    bias: BigInt,
    extra: Option<Arc<Vec<(Term, BigInt)>>>,
}

impl RawByteAddress {
    pub(super) fn at(input: Term) -> Self {
        Self { input, stride: 1, bias: BigInt::ZERO, extra: None }
    }

    pub(super) fn zero() -> Self {
        Self::at(Term::constant(0))
    }

    pub(super) fn translated(&self, displacement: impl Into<BigInt>) -> Self {
        Self { input: self.input.clone(), stride: self.stride, bias: &self.bias + displacement.into(), extra: self.extra.clone() }
    }

    pub(super) fn index(&self, path: &PathCondition, index: &Value, stride: u64) -> Option<Self> {
        if stride == 0 { return Some(self.clone()); }
        if let Some(count) = super::pure::exact_integer_value(path, index) {
            return Some(self.translated(count * stride));
        }
        let index = match index {
            Value::Integer(index) => index,
            Value::IntegerDifference(value) => {
                let mut shifted = self.clone();
                let extra = shifted.extra.get_or_insert_with(|| Arc::new(Vec::new()));
                let extra = Arc::make_mut(extra);
                let scale = BigInt::from(stride);
                extra.push((value.left.clone(), scale.clone()));
                extra.push((value.right.clone(), -scale));
                return Some(shifted);
            }
            _ => return None,
        };
        if let Some(offset) = self.exact(path) {
            return Some(Self { input: index.clone(), stride, bias: offset, extra: None });
        }
        // If the two coordinates differ by a proved constant, keep their
        // combined exact scale instead of inventing an unrelated byte offset.
        let delta = singleton(path.integers().difference_bounds(&Difference::new(index.clone(), self.input.clone())));
        if let Some((delta, factor)) = delta.zip(self.stride.checked_add(stride)) {
            return Some(Self {
                input: self.input.clone(), stride: factor, bias: &self.bias + delta * stride, extra: self.extra.clone(),
            });
        }
        // Do not create an independent untyped address just because another
        // index contributes. Keep its true term. Alignment and cancellation
        // still work even if the active difference solver cannot split some
        // genuinely multi-variable bounds.
        let mut combined = self.clone();
        let offsets = combined.extra.get_or_insert_with(|| Arc::new(Vec::new()));
        Arc::make_mut(offsets).push((index.clone(), BigInt::from(stride)));
        Some(combined)
    }

    pub(super) fn aligned(&self, path: &PathCondition, alignment: u64) -> bool {
        if alignment == 0 { return false; }
        let mut fixed = self.bias.clone();
        let mut account = |term: &Term, scale: &BigInt| {
            let (variable, offset) = term.separated();
            if variable.is_some() && scale % alignment != BigInt::ZERO { return false; }
            fixed += offset * scale;
            true
        };
        let naturally_aligned = account(&self.input, &BigInt::from(self.stride))
            && self.extra.as_ref().is_none_or(|offsets| offsets.iter().all(|(term, scale)| account(term, scale)));
        (naturally_aligned && fixed % alignment == BigInt::ZERO)
            || singleton(self.difference_bounds(&Self::zero(), path))
                .is_some_and(|offset| offset % alignment == BigInt::ZERO)
    }

    fn exact(&self, path: &PathCondition) -> Option<BigInt> {
        let amount = singleton(path.integers().bounds(&self.input))?;
        let mut total = amount * self.stride + &self.bias;
        if let Some(offsets) = &self.extra {
            for (index, stride) in offsets.iter() {
                total += singleton(path.integers().bounds(index))? * stride;
            }
        }
        Some(total)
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
    fn single_difference(&self, other: &Self, path: &PathCondition) -> Option<(Difference, BigInt, BigInt)> {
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

    fn expanded_difference(&self, other: &Self, path: &PathCondition) -> LinearDifference {
        let mut result = LinearDifference { terms: BTreeMap::new(), bias: &self.bias - &other.bias };
        for (side, positive) in [(self, true), (other, false)] {
            let mut insert = |index: &Term, stride: BigInt| {
                let factor = if positive { stride } else { -stride };
                let (variable, offset) = index.separated();
                result.bias += offset * &factor;
                if let Some(variable) = variable { *result.terms.entry(variable).or_default() += factor; }
            };
            insert(&side.input, BigInt::from(side.stride));
            if let Some(offsets) = &side.extra {
                for (index, stride) in offsets.iter() { insert(index, stride.clone()); }
            }
        }
        let bias = &mut result.bias;
        result.terms.retain(|term, factor| {
            if factor == &BigInt::ZERO { return false; }
            if let Some(exact) = singleton(path.integers().bounds(term)) {
                *bias += exact * &*factor;
                return false;
            }
            true
        });
        result
    }

    fn difference_or_bounds(&self, other: &Self, path: &PathCondition)
        -> Result<(Difference, BigInt, BigInt), IntegerBounds>
    {
        if self.extra.is_some() || other.extra.is_some() {
            let form = self.expanded_difference(other, path);
            return form.exact_difference().ok_or_else(|| form.outer_bounds(path));
        }
        self.single_difference(other, path).ok_or_else(|| {
            let left = self.bounds(path);
            let right = other.bounds(path);
            IntegerBounds {
                low: left.low.zip(right.high).map(|(a, b)| a - b),
                high: left.high.zip(right.low).map(|(a, b)| a - b),
            }
        })
    }

    pub(super) fn difference_bounds(&self, other: &Self, path: &PathCondition) -> IntegerBounds {
        match self.difference_or_bounds(other, path) {
            Ok((term, stride, bias)) => {
                let mut bounds = path.integers().difference_bounds(&term);
                if stride < BigInt::ZERO { std::mem::swap(&mut bounds.low, &mut bounds.high); }
                IntegerBounds {
                    low: bounds.low.map(|n| n * &stride + &bias),
                    high: bounds.high.map(|n| n * stride + bias),
                }
            }
            Err(bounds) => bounds,
        }
    }

    /// Recover the element index for an address proved to be aligned to
    /// this precise aggregate's first byte. This is relative geometry, not
    /// an inferred base address or a guessed division of symbolic bytes.
    pub(super) fn relative_element(&self, base: &Self, path: &PathCondition, stride: u64) -> Option<Term> {
        if stride == 0 { return None; }
        let divisor = BigInt::from(stride);
        if let Some(exact) = singleton(self.difference_bounds(base, path)) {
            return (&exact % &divisor == BigInt::ZERO).then(|| Term::constant(exact / divisor));
        }
        let (difference, scale, bias) = self.difference_or_bounds(base, path).ok()?;
        if scale != divisor || &bias % &divisor != BigInt::ZERO { return None; }
        let origin = singleton(path.integers().bounds(&difference.right))?;
        Some(difference.left.translate(bias / divisor - origin))
    }

    pub(super) fn compare(&self, other: &Self, path: &PathCondition, relation: Relation) -> Option<Condition> {
        let (term, step, bias) = match self.difference_or_bounds(other, path) {
            Ok(exact) => exact,
            Err(limits) => return limits.decide_zero(relation).map(Condition::Constant),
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

struct LinearDifference {
    terms: BTreeMap<Term, BigInt>,
    bias: BigInt,
}

impl LinearDifference {
    fn exact_difference(&self) -> Option<(Difference, BigInt, BigInt)> {
        let mut terms = self.terms.iter();
        let zero = || Term::constant(0);
        let (difference, step) = match (terms.next(), terms.next(), terms.next()) {
            (None, None, None) => (Difference::new(zero(), zero()), BigInt::from(1)),
            (Some((left, step)), None, None) => (Difference::new(left.clone(), zero()), step.clone()),
            (Some((left, step)), Some((right, inverse)), None) if inverse == &-step =>
                (Difference::new(left.clone(), right.clone()), step.clone()),
            _ => return None,
        };
        Some((difference, step, self.bias.clone()))
    }

    fn outer_bounds(self, path: &PathCondition) -> IntegerBounds {
        let mut low = Some(self.bias.clone());
        let mut high = Some(self.bias);
        for (term, scale) in self.terms {
            let IntegerBounds { low: a, high: b } = path.integers().bounds(&term);
            let (a, b) = if scale < BigInt::ZERO { (b, a) } else { (a, b) };
            low = low.zip(a).map(|(running, bound)| running + bound * &scale);
            high = high.zip(b).map(|(running, bound)| running + bound * &scale);
        }
        IntegerBounds { low, high }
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
