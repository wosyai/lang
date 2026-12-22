//! Physical byte coordinates resolved from a typed element selection. A
//! symbolic element coordinate remains symbolic even when its stride is not 1.

use super::{ArrayIndex, Condition, Difference, DivisorMultiple, DivisorRemainder, IntegerBounds, IntegerQuotient, MachineResidue, PathCondition, ReciprocalQuotient, Relation, ScaledInteger, Term, Value};
use num_bigint::BigInt;
use std::{collections::BTreeMap, sync::Arc};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RawByteAddress {
    input: Term,
    stride: u64,
    bias: BigInt,
    extra: Option<Arc<Vec<(Term, BigInt)>>>,
    nonlinear: Option<Arc<Vec<ByteTerm>>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ByteTerm {
    Quotient(IntegerQuotient),
    Periodic { value: MachineResidue, scale: BigInt },
    Reciprocal { value: Arc<ReciprocalQuotient>, scale: BigInt },
    Multiple { value: Arc<DivisorMultiple>, scale: BigInt },
}

impl RawByteAddress {
    pub(super) fn at(input: Term) -> Self {
        Self { input, stride: 1, bias: BigInt::ZERO, extra: None, nonlinear: None }
    }

    pub(super) fn zero() -> Self {
        Self::at(Term::constant(0))
    }

    pub(super) fn translated(&self, displacement: impl Into<BigInt>) -> Self {
        Self { input: self.input.clone(), stride: self.stride, bias: &self.bias + displacement.into(),
            extra: self.extra.clone(), nonlinear: self.nonlinear.clone() }
    }

    pub(super) fn index(&self, path: &PathCondition, index: &Value, stride: u64) -> Option<Self> {
        if stride == 0 { return Some(self.clone()); }
        if let Some(count) = super::pure::exact_integer_value(path, index) {
            return Some(self.translated(count * stride));
        }
        let index = match index {
            Value::Integer(index) => index,
            Value::IntegerQuotient(value) => {
                let mut shifted = self.clone();
                let terms = shifted.nonlinear.get_or_insert_with(|| Arc::new(Vec::new()));
                Arc::make_mut(terms).push(ByteTerm::Quotient(value.scaled(&BigInt::from(stride))?));
                return Some(shifted);
            }
            Value::ReciprocalQuotient(value) => {
                let mut shifted = self.clone();
                let terms = shifted.nonlinear.get_or_insert_with(|| Arc::new(Vec::new()));
                Arc::make_mut(terms).push(ByteTerm::Reciprocal { value: Arc::clone(value), scale: stride.into() });
                return Some(shifted);
            }
            Value::DivisorMultiple(value) => {
                let mut shifted = self.clone();
                let terms = shifted.nonlinear.get_or_insert_with(|| Arc::new(Vec::new()));
                Arc::make_mut(terms).push(ByteTerm::Multiple { value: Arc::clone(value), scale: stride.into() });
                return Some(shifted);
            }
            Value::MachineResidue(value) => {
                let mut shifted = self.clone();
                let terms = shifted.nonlinear.get_or_insert_with(|| Arc::new(Vec::new()));
                Arc::make_mut(terms).push(ByteTerm::Periodic { value: value.clone(), scale: stride.into() });
                return Some(shifted);
            }
            Value::ScaledInteger(value) => {
                let mut shifted = self.translated(&value.bias * stride);
                let extra = shifted.extra.get_or_insert_with(|| Arc::new(Vec::new()));
                let extra = Arc::make_mut(extra);
                let scale = &value.scale * stride;
                extra.push((value.term.left.clone(), scale.clone()));
                extra.push((value.term.right.clone(), -scale));
                return Some(shifted);
            }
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
            return Some(Self { input: index.clone(), stride, bias: offset, extra: None, nonlinear: None });
        }
        // If the two coordinates differ by a proved constant, keep their
        // combined exact scale instead of inventing an unrelated byte offset.
        let delta = singleton(path.integers().difference_bounds(&Difference::new(index.clone(), self.input.clone())));
        if let Some((delta, factor)) = delta.zip(self.stride.checked_add(stride)) {
            return Some(Self {
                input: self.input.clone(), stride: factor, bias: &self.bias + delta * stride,
                extra: self.extra.clone(), nonlinear: self.nonlinear.clone(),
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
            && self.extra.as_ref().is_none_or(|offsets| offsets.iter().all(|(term, scale)| account(term, scale)))
            && self.nonlinear.as_ref().is_none_or(|terms| terms.iter().all(|term| match term {
                ByteTerm::Quotient(quotient) => {
                    let (_, step, bias) = quotient.affine_parts();
                    fixed += bias;
                    step % alignment == BigInt::ZERO
                }
                ByteTerm::Periodic { scale, .. } => scale % alignment == BigInt::ZERO,
                ByteTerm::Multiple { value, scale } => {
                    let (_, step, bias) = value.affine_parts();
                    fixed += bias * scale;
                    step * scale % alignment == BigInt::ZERO
                }
                ByteTerm::Reciprocal { value, scale } => {
                    let (_, step, bias) = ReciprocalQuotient::affine_parts(value);
                    fixed += bias * scale;
                    step * scale % alignment == BigInt::ZERO
                }
            }));
        (naturally_aligned && fixed % alignment == BigInt::ZERO)
            || singleton(self.difference_bounds(&Self::zero(), path))
                .is_some_and(|offset| offset % alignment == BigInt::ZERO)
    }

    fn exact(&self, path: &PathCondition) -> Option<BigInt> {
        let mut value = self.exact_linear(path)?;
        for term in self.nonlinear.iter().flat_map(|terms| terms.iter()) {
            value += match term {
                ByteTerm::Quotient(quotient) => singleton(quotient.bounds(path))?,
                ByteTerm::Periodic { value, scale } => singleton(value.bounds(path))? * scale,
                ByteTerm::Reciprocal { value, scale } => singleton(value.bounds(path)?)? * scale,
                ByteTerm::Multiple { value, scale } => singleton(value.bounds(path)?)? * scale,
            };
        }
        Some(value)
    }

    fn exact_linear(&self, path: &PathCondition) -> Option<BigInt> {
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
        if let Some(left) = self.exact_linear(path) {
            return Some((Difference::new(Term::constant(0), other.input.clone()), other.stride.into(), left - &other.bias));
        }
        if let Some(right) = other.exact_linear(path) {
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

    fn linear_difference_bounds(&self, other: &Self, path: &PathCondition) -> IntegerBounds {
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

    // Cancel only the same observed coordinate. Overlapping ranges do not
    // imply that distinct nonlinear addresses select different storage.
    fn nonlinear_difference(&self, other: &Self, path: &PathCondition) -> NonlinearDifference {
        let mut quotients = BTreeMap::<IntegerQuotient, BigInt>::new();
        let mut periodics = BTreeMap::<MachineResidue, BigInt>::new();
        let mut reciprocals = BTreeMap::<Arc<ReciprocalQuotient>, BigInt>::new();
        let mut multiples = BTreeMap::<Arc<DivisorRemainder>, BigInt>::new();
        let mut fixed = BigInt::ZERO;
        for (address, sign) in [(self, 1_i8), (other, -1_i8)] {
            for stored in address.nonlinear.iter().flat_map(|terms| terms.iter()) {
                match stored {
                    ByteTerm::Quotient(stored) => {
                        if let Some(value) = singleton(stored.bounds(path)) {
                            fixed += value * sign;
                        } else {
                            let (basis, step, bias) = stored.affine_parts();
                            *quotients.entry(basis).or_default() += step * sign;
                            fixed += bias * sign;
                        }
                    }
                    ByteTerm::Multiple { value, scale } => {
                        let scale = scale * sign;
                        if let Some(exact) = value.bounds(path).and_then(singleton) {
                            fixed += exact * scale;
                        } else {
                            let (basis, step, bias) = value.affine_parts();
                            *multiples.entry(Arc::clone(basis)).or_default() += step * &scale;
                            fixed += bias * scale;
                        }
                    }
                    ByteTerm::Reciprocal { value, scale } => {
                        let scale = scale * sign;
                        if let Some(exact) = value.bounds(path).and_then(singleton) {
                            fixed += exact * scale;
                        } else {
                            let (basis, step, bias) = ReciprocalQuotient::affine_parts(value);
                            *reciprocals.entry(basis).or_default() += step * &scale;
                            fixed += bias * scale;
                        }
                    }
                    ByteTerm::Periodic { value, scale } => {
                        let scale = scale * sign;
                        if let Some(exact) = singleton(value.bounds(path)) {
                            fixed += exact * scale;
                        } else {
                            *periodics.entry(value.clone()).or_default() += scale;
                        }
                    }
                }
            }
        }
        NonlinearDifference {
            quotients: quotients.into_iter().filter_map(|(basis, scale)| basis.scaled(&scale)).collect(),
            periodics: periodics.into_iter().filter(|(_, scale)| scale != &BigInt::ZERO).collect(),
            reciprocals: reciprocals.into_iter().filter(|(_, scale)| scale != &BigInt::ZERO).collect(),
            multiples: multiples.into_iter().filter(|(_, scale)| scale != &BigInt::ZERO).collect(),
            fixed,
        }
    }

    pub(super) fn difference_bounds(&self, other: &Self, path: &PathCondition) -> IntegerBounds {
        if self == other {
            return IntegerBounds { low: Some(BigInt::ZERO), high: Some(BigInt::ZERO) };
        }
        let mut bounds = self.linear_difference_bounds(other, path);
        if self.nonlinear.is_none() && other.nonlinear.is_none() { return bounds; }
        let nonlinear = self.nonlinear_difference(other, path);
        let additional = nonlinear.bounds(path);
        bounds.low = bounds.low.zip(additional.low).map(|(a, b)| a + b);
        bounds.high = bounds.high.zip(additional.high).map(|(a, b)| a + b);
        bounds
    }

    /// Recover the element index for an address proved to be aligned to
    /// this precise aggregate's first byte. This is relative geometry, not
    /// an inferred base address or a guessed division of symbolic bytes.
    pub(super) fn relative_element(&self, base: &Self, path: &PathCondition, stride: u64) -> Option<ArrayIndex> {
        if stride == 0 { return None; }
        let divisor = BigInt::from(stride);
        if let Some(exact) = singleton(self.difference_bounds(base, path)) {
            return (&exact % &divisor == BigInt::ZERO).then(|| Term::constant(exact / divisor).into());
        }
        let nonlinear = self.nonlinear_difference(base, path);
        let fixed = nonlinear.fixed;
        if !nonlinear.multiples.is_empty() {
            let ([], [], [], [(product, scale)]) = (nonlinear.quotients.as_slice(), nonlinear.periodics.as_slice(),
                nonlinear.reciprocals.as_slice(), nonlinear.multiples.as_slice()) else { return None; };
            let linear = singleton(self.linear_difference_bounds(base, path))? + &fixed;
            if scale % &divisor != BigInt::ZERO || &linear % &divisor != BigInt::ZERO { return None; }
            return DivisorMultiple::exact(Arc::clone(product)).affine_image(&(scale / &divisor), &(linear / divisor))
                .map(|value| ArrayIndex::Multiple(Arc::new(value)));
        }
        if !nonlinear.reciprocals.is_empty() {
            let ([], [], [(value, scale)]) = (nonlinear.quotients.as_slice(), nonlinear.periodics.as_slice(),
                nonlinear.reciprocals.as_slice()) else { return None; };
            let linear = singleton(self.linear_difference_bounds(base, path))? + &fixed;
            if scale % &divisor != BigInt::ZERO || &linear % &divisor != BigInt::ZERO { return None; }
            if scale == &divisor && linear == BigInt::ZERO {
                return Some(ArrayIndex::Reciprocal(Arc::clone(value)));
            }
            return value.affine_image(&(scale / &divisor), &(linear / divisor))
                .map(|value| ArrayIndex::Reciprocal(Arc::new(value)));
        }
        if !nonlinear.periodics.is_empty() {
            let ([], [(value, scale)]) = (nonlinear.quotients.as_slice(), nonlinear.periodics.as_slice())
                else { return None; };
            let linear = singleton(self.linear_difference_bounds(base, path))? + &fixed;
            if scale % &divisor != BigInt::ZERO || &linear % &divisor != BigInt::ZERO { return None; }
            let (factor, bias) = (scale / &divisor, linear / &divisor);
            if factor == BigInt::from(1_u8) && bias == BigInt::ZERO {
                return Some(ArrayIndex::Modular(value.clone()));
            }
            return value.affine_image(&factor, &bias).map(ArrayIndex::Modular);
        }
        match nonlinear.quotients.as_slice() {
            [one] => {
                let affine = singleton(self.linear_difference_bounds(base, path))? + fixed;
                if one.step() % &divisor != BigInt::ZERO || &affine % &divisor != BigInt::ZERO { return None; }
                return one.translated(affine).divided(divisor).map(ArrayIndex::Quotient);
            }
            [] => {},
            _ => return None,
        }
        let (difference, scale, bias) = self.difference_or_bounds(base, path).ok()?;
        let bias = bias + fixed;
        if &scale % &divisor != BigInt::ZERO || &bias % &divisor != BigInt::ZERO { return None; }
        let scaled = super::ScaledInteger {
            term: difference, scale: scale / &divisor, bias: bias / divisor,
        };
        if scaled.scale == BigInt::from(1_u8) {
            if let Some(right) = singleton(path.integers().bounds(&scaled.term.right)) {
                return Some(scaled.term.left.translate(&scaled.bias - right).into());
            }
            return Some(ArrayIndex::Relative(scaled.term.translate(scaled.bias)));
        }
        Some(ArrayIndex::Strided(scaled))
    }

    pub(super) fn compare(&self, other: &Self, path: &PathCondition, relation: Relation) -> Option<Condition> {
        if self == other {
            return Some(Condition::Constant(matches!(relation, Relation::Eq | Relation::Le | Relation::Ge)));
        }
        let nonlinear = self.nonlinear_difference(other, path);
        let fixed = &nonlinear.fixed;
        if !nonlinear.multiples.is_empty() {
            if let ([], [], [], [(product, scale)]) = (nonlinear.quotients.as_slice(), nonlinear.periodics.as_slice(),
                nonlinear.reciprocals.as_slice(), nonlinear.multiples.as_slice())
            {
                if let Some(linear) = singleton(self.linear_difference_bounds(other, path)) {
                    let value = DivisorMultiple::exact(Arc::clone(product)).affine_image(scale, &(linear + fixed))?;
                    let zero = Value::Integer(Term::constant(0));
                    if let Some(test) = super::pure::integer_comparison(path,
                        &Value::DivisorMultiple(Arc::new(value)), &zero, relation)
                    { return Some(test); }
                }
            }
            return self.difference_bounds(other, path).decide_zero(relation).map(Condition::Constant);
        }
        if !nonlinear.reciprocals.is_empty() {
            if let ([], [], [(value, scale)]) = (nonlinear.quotients.as_slice(), nonlinear.periodics.as_slice(),
                nonlinear.reciprocals.as_slice())
            {
                if let Some(linear) = singleton(self.linear_difference_bounds(other, path)) {
                    if let Some(predicate) = value.compare_scaled_zero(path, scale, &(linear + fixed), relation) {
                        return Some(predicate);
                    }
                }
            }
            return self.difference_bounds(other, path).decide_zero(relation).map(Condition::Constant);
        }
        if let ([], [(value, scale)]) = (nonlinear.quotients.as_slice(), nonlinear.periodics.as_slice()) {
            if let Ok((term, linear_scale, linear_bias)) = self.difference_or_bounds(other, path) {
                // An originally periodic address may now be compared
                // with an affine view from a narrow wrap band. Keep both
                // original coordinates so the shared comparison can
                // substitute that band instead of comparing envelopes.
                let mapped = value.affine_image(scale, fixed)?;
                let affine = if linear_scale == BigInt::ZERO {
                    Value::Integer(Term::constant(-linear_bias))
                } else {
                    Value::ScaledInteger(ScaledInteger { term, scale: -linear_scale, bias: -linear_bias })
                };
                if let Some(predicate) = super::pure::integer_comparison(path,
                    &Value::MachineResidue(mapped), &affine, relation)
                {
                    return Some(predicate);
                }
            }
        }
        if let ([], [(left, left_scale), (right, right_scale)]) =
            (nonlinear.quotients.as_slice(), nonlinear.periodics.as_slice())
        {
            if left_scale == &-right_scale
                && singleton(self.linear_difference_bounds(other, path))
                    .is_some_and(|linear| linear + fixed == BigInt::ZERO)
            {
                let relation = if left_scale < &BigInt::ZERO {
                    super::scalar_order::reverse_relation(relation)
                } else {
                    relation
                };
                if let Some(predicate) = super::pure::integer_comparison(path,
                    &Value::MachineResidue(left.clone()), &Value::MachineResidue(right.clone()), relation)
                {
                    return Some(predicate);
                }
            }
        }
        match (nonlinear.quotients.as_slice(), nonlinear.periodics.is_empty()) {
            ([one], true) => {
                if let Some(linear) = singleton(self.linear_difference_bounds(other, path)) {
                    return Some(one.against_constant(&(-linear - fixed), relation));
                }
            }
            ([], true) => if let Ok((term, step, bias)) = self.difference_or_bounds(other, path) {
                return Some(super::scaled_integer::compare_scaled(term, step, bias + fixed, relation));
            },
            _ => {},
        }
        self.difference_bounds(other, path).decide_zero(relation).map(Condition::Constant)
    }
}

struct NonlinearDifference {
    quotients: Vec<IntegerQuotient>,
    periodics: Vec<(MachineResidue, BigInt)>,
    reciprocals: Vec<(Arc<ReciprocalQuotient>, BigInt)>,
    multiples: Vec<(Arc<DivisorRemainder>, BigInt)>,
    fixed: BigInt,
}

impl NonlinearDifference {
    fn bounds(&self, path: &PathCondition) -> IntegerBounds {
        let mut low = Some(self.fixed.clone());
        let mut high = low.clone();
        let quotients = self.quotients.iter().map(|term| term.bounds(path));
        let scaled = |range: IntegerBounds, scale: &BigInt| {
            let (a, b) = if scale < &BigInt::ZERO { (range.high, range.low) } else { (range.low, range.high) };
            IntegerBounds { low: a.map(|a| a * scale), high: b.map(|b| b * scale) }
        };
        let periodics = self.periodics.iter().map(|(value, scale)|
            scaled(value.extrema(path).unwrap_or_else(|| value.bounds(path)), scale));
        let reciprocals = self.reciprocals.iter().map(|(value, scale)|
            scaled(value.bounds(path).unwrap_or(IntegerBounds { low: None, high: None }), scale));
        let multiples = self.multiples.iter().map(|(product, scale)|
            scaled(DivisorMultiple::exact(Arc::clone(product)).bounds(path)
                .unwrap_or(IntegerBounds { low: None, high: None }), scale));
        for range in quotients.chain(periodics).chain(reciprocals).chain(multiples) {
            low = low.zip(range.low).map(|(a, b)| a + b);
            high = high.zip(range.high).map(|(a, b)| a + b);
        }
        IntegerBounds { low, high }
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
