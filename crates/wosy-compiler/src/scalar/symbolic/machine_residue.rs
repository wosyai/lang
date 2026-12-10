//! Exact multi-band wrapping of one original affine integer coordinate.
//! A compact residue is not a fresh integer with interval bounds: it
//! keeps the input coordinate, the machine period, and its exact phase.

use super::{Condition, Difference, IntegerBounds, IntegerQuotient, IntegerType, PathCondition, Relation, ScaledInteger, Value};
use num_bigint::BigInt;
use std::sync::Arc;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct MachineResidue {
    basis: Arc<ResidueBasis>,
    step: BigInt,
    phase: BigInt,
    low: BigInt,
    high: BigInt,
    modulus: BigInt,
}

/// The basis itself is a complete integer coordinate on each live row;
/// a quotient with a dense numerator increment retains that guarantee.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum ResidueBasis {
    Difference(Difference),
    Quotient(IntegerQuotient),
}

impl ResidueBasis {
    fn bounds(&self, path: &PathCondition) -> IntegerBounds {
        match self {
            Self::Difference(term) => path.integers().difference_bounds(term),
            Self::Quotient(value) => value.bounds(path),
        }
    }

    fn displacement_from(&self, other: &Self, path: &PathCondition) -> Option<BigInt> {
        if self == other { return Some(BigInt::ZERO); }
        let (Self::Difference(left), Self::Difference(right)) = (self, other) else { return None; };
        let exact_displacement = |a: &super::Term, b: &super::Term| {
            let bound = path.integers().difference_bounds(&Difference::new(a.clone(), b.clone()));
            let low = bound.low?;
            (bound.high? == low).then_some(low)
        };
        // Preserve the actual relationship among both sides; identical
        // interval envelopes alone are not a displacement witness.
        Some(exact_displacement(&left.left, &right.left)?
            - exact_displacement(&left.right, &right.right)?)
    }

    fn equals(&self, value: BigInt) -> Condition {
        match self {
            Self::Difference(term) => Condition::Compare(term.translate(-value), Relation::Eq),
            Self::Quotient(quotient) => quotient.against_constant(&value, Relation::Eq),
        }
    }
}

fn residue(value: &BigInt, modulus: &BigInt) -> BigInt {
    ((value % modulus) + modulus) % modulus
}

fn gcd(mut left: BigInt, mut right: BigInt) -> BigInt {
    while right != BigInt::ZERO {
        let next = &left % &right;
        left = right;
        right = next;
    }
    left
}

impl MachineResidue {
    // Additions which have already partitioned their wrap can arrive as an
    // affine Term with a translated intercept. Move this constant into
    // the phase without changing the original input identity, so wrapped
    // low bits observed through equivalent source paths still correlate.
    fn normalize_affine_origin(
        basis: Arc<ResidueBasis>, step: &BigInt, phase: BigInt,
    ) -> (Arc<ResidueBasis>, BigInt) {
        let ResidueBasis::Difference(term) = basis.as_ref() else { return (basis, phase); };
        let (left, left_bias) = term.left.separated();
        let (right, right_bias) = term.right.separated();
        if left_bias == &BigInt::ZERO && right_bias == &BigInt::ZERO { return (basis, phase); }
        let zero = || super::Term::constant(0);
        let normalized = Difference::new(left.unwrap_or_else(zero), right.unwrap_or_else(zero));
        (Arc::new(ResidueBasis::Difference(normalized)), phase + (left_bias - right_bias) * step)
    }

    pub(super) fn new(ty: &IntegerType, input: ScaledInteger) -> Self {
        Self::from_basis(ty, Arc::new(ResidueBasis::Difference(input.term)), input.scale, input.bias)
    }

    pub(super) fn from_quotient(ty: &IntegerType, value: &IntegerQuotient) -> Self {
        let (basis, step, phase) = value.affine_parts();
        Self::from_basis(ty, Arc::new(ResidueBasis::Quotient(basis)), step.clone(), phase.clone())
    }

    fn from_basis(ty: &IntegerType, basis: Arc<ResidueBasis>, step: BigInt, phase: BigInt) -> Self {
        let low = ty.low().clone();
        let high = ty.high().clone();
        let modulus = &high - &low + 1_u8;
        let (basis, phase) = Self::normalize_affine_origin(basis, &step, phase);
        Self { basis, step, phase, low, high, modulus }
    }

    /// Exact remainder carrier. Its range is that of the operation on
    /// this row, not a replacement for the declared machine ABI.
    pub(super) fn remainder(input: &Value, modulus: &BigInt, negative: bool) -> Option<Self> {
        if modulus <= &BigInt::from(1) { return None; }
        let (basis, step, phase) = match input {
            Value::MachineResidue(value) if &value.modulus % modulus == BigInt::ZERO =>
                (Arc::clone(&value.basis), value.step.clone(), value.phase.clone()),
            Value::ScaledInteger(value) =>
                (Arc::new(ResidueBasis::Difference(value.term.clone())), value.scale.clone(), value.bias.clone()),
            Value::IntegerQuotient(value) => {
                let (base, step, phase) = value.affine_parts();
                (Arc::new(ResidueBasis::Quotient(base)), step.clone(), phase.clone())
            }
            _ => (Arc::new(ResidueBasis::Difference(super::pure::as_difference(input)?)),
                BigInt::from(1), BigInt::ZERO),
        };
        let span = modulus - 1_u8;
        let (low, high) = if negative { (-span, BigInt::ZERO) } else { (BigInt::ZERO, span) };
        let (basis, phase) = Self::normalize_affine_origin(basis, &step, phase);
        Some(Self { basis, step, phase, low, high, modulus: modulus.clone() })
    }

    pub(super) fn same_type(&self, ty: &IntegerType) -> bool {
        &self.low == ty.low() && &self.high == ty.high()
    }

    pub(super) fn cast(&self, ty: &IntegerType) -> Option<Self> {
        let target_period = ty.high() - ty.low() + 1_u8;
        (&self.modulus % target_period == BigInt::ZERO)
            .then(|| Self::from_basis(ty, Arc::clone(&self.basis), self.step.clone(), self.phase.clone()))
    }

    pub(super) fn combine(&self, other: &Self, subtract: bool, path: &PathCondition) -> Option<Self> {
        if self.low != other.low || self.high != other.high { return None; }
        // Re-express the right image in the left basis only when the live
        // row proves a unique displacement. Equal coarse intervals, or a
        // displaced solution on a different partition, cannot do this.
        let displacement = other.basis.displacement_from(&self.basis, path)?;
        let sign = if subtract { -1_i8 } else { 1_i8 };
        Some(Self {
            step: &self.step + &other.step * sign,
            phase: &self.phase + (&other.phase + displacement * &other.step) * sign,
            ..self.clone()
        })
    }

    pub(super) fn translated(&self, adjustment: BigInt) -> Self {
        Self { phase: &self.phase + adjustment, ..self.clone() }
    }

    pub(super) fn scaled(&self, factor: &BigInt) -> Self {
        Self { step: &self.step * factor, phase: &self.phase * factor, ..self.clone() }
    }

    /// Transport the actual result to another integer range when the
    /// complete observed envelope rules out a machine overflow.
    pub(super) fn mathematical_affine(&self, ty: &IntegerType, path: &PathCondition,
        factor: &BigInt, bias: &BigInt) -> Option<Self>
    {
        if factor == &BigInt::ZERO { return None; }
        let limits = self.bounds(path);
        let (first, last) = (factor * limits.low? + bias, factor * limits.high? + bias);
        if [&first, &last].into_iter().any(|bound| bound < ty.low() || bound > ty.high()) { return None; }
        self.affine_image(factor, bias)
    }

    /// Mathematical coordinate only; runtime integer transfers must also
    /// validate their result ABI with mathematical_affine.
    pub(super) fn affine_image(&self, factor: &BigInt, bias: &BigInt) -> Option<Self> {
        if factor == &BigInt::ZERO { return None; }
        let modulus = &self.modulus * BigInt::from(factor.magnitude().clone());
        let low = factor * if factor < &BigInt::ZERO { &self.high } else { &self.low } + bias;
        let high = &low + &modulus - 1_u8;
        Some(Self { basis: Arc::clone(&self.basis), step: factor * &self.step,
            phase: factor * &self.phase + bias, low, high, modulus })
    }

    pub(super) fn uses_preexisting_inputs(&self, boundary: &super::InputBoundary) -> bool {
        match self.basis.as_ref() {
            ResidueBasis::Difference(term) =>
                term.left.uses_preexisting_inputs(boundary) && term.right.uses_preexisting_inputs(boundary),
            ResidueBasis::Quotient(value) => value.uses_preexisting_inputs(boundary),
        }
    }

    /// An aligned wrap commutes with arithmetic right shift. Keep its
    /// phase in the same coordinate when the step divides exactly;
    /// otherwise, use the already supported dense floor quotient of
    /// the original affine input, not an independent shifted value.
    pub(super) fn shift_right_aligned(&self, divisor: &BigInt) -> Option<Self> {
        if divisor <= &BigInt::ZERO || &self.modulus % divisor != BigInt::ZERO
            || &self.low % divisor != BigInt::ZERO
        { return None; }
        let modulus = &self.modulus / divisor;
        let low = &self.low / divisor;
        let high = &low + &modulus - 1_u8;
        let (basis, step, phase) = if &self.step % divisor == BigInt::ZERO {
            (Arc::clone(&self.basis), &self.step / divisor,
                (&self.phase - residue(&self.phase, divisor)) / divisor)
        } else {
            let ResidueBasis::Difference(term) = self.basis.as_ref() else { return None; };
            let quotient = IntegerQuotient::floor_affine(&ScaledInteger {
                term: term.clone(), scale: self.step.clone(), bias: self.phase.clone(),
            }, divisor.clone())?;
            (Arc::new(ResidueBasis::Quotient(quotient)), BigInt::from(1), BigInt::ZERO)
        };
        Some(Self { basis, step, phase, low, high, modulus })
    }

    pub(super) fn wrapping_step(&self) -> BigInt {
        gcd(self.modulus.clone(), BigInt::from(self.step.magnitude().clone()))
    }

    pub(super) fn phase(&self) -> &BigInt { &self.phase }

    pub(super) fn bounds(&self, path: &PathCondition) -> IntegerBounds {
        let base = self.basis.bounds(path);
        if let (Some(lo), Some(hi)) = (&base.low, &base.high) {
            if lo == hi {
                let value = self.at(lo);
                return IntegerBounds { low: Some(value.clone()), high: Some(value) };
            }
        }
        let step = self.wrapping_step();
        IntegerBounds {
            low: Some(&self.low + residue(&(&self.phase - &self.low), &step)),
            high: Some(&self.high - residue(&(&self.high - &self.phase), &step)),
        }
    }

    /// Exact attainable endpoints even for a partial machine period.
    /// Counting a cut via two floor sums depends on the machine
    /// bit width, not on the number of wraps or input values.
    pub(super) fn extrema(&self, path: &PathCondition) -> Option<IntegerBounds> {
        let source = self.basis.bounds(path);
        let (low, high) = (source.low?, source.high?);
        let count = &high - &low + 1_u8;
        if count <= BigInt::ZERO { return None; }
        if count >= &self.modulus / self.wrapping_step() {
            return Some(self.bounds(path));
        }
        let first = residue(&(&self.step * low + &self.phase - &self.low), &self.modulus);
        let step = residue(&self.step, &self.modulus);
        let last_rank = &self.modulus - 1_u8;
        let minimum = minimum_residue(&count, &self.modulus, &step, &first);
        let reflected_step = residue(&(-step), &self.modulus);
        let maximum = &last_rank - minimum_residue(
            &count, &self.modulus, &reflected_step, &(&last_rank - first),
        );
        Some(IntegerBounds {
            low: Some(&self.low + minimum),
            high: Some(&self.low + maximum),
        })
    }

    fn at(&self, base: &BigInt) -> BigInt {
        let unwrapped = base * &self.step + &self.phase;
        &self.low + residue(&(unwrapped - &self.low), &self.modulus)
    }

    /// A complete period contains every member of this progression.
    /// Shorter source intervals must not publish unobserved middle states.
    pub(super) fn complete_progression(&self, path: &PathCondition) -> Option<(IntegerBounds, BigInt)> {
        let source = self.basis.bounds(path);
        let step = self.wrapping_step();
        let period = &self.modulus / &step;
        (source.high? - source.low? + 1_u8 >= period).then(|| (self.bounds(path), step))
    }

    /// Invert one equality without enumerating the wraps of the machine
    /// period. The inverse is a congruence of the *original* coordinate.
    /// A single arriving representative is already expressible in DBM;
    /// several representatives remain a genuinely periodic relation.
    fn equal_constant(&self, path: &PathCondition, point: &BigInt) -> Option<Condition> {
        if point < &self.low || point > &self.high { return Some(Condition::Constant(false)); }
        let delta = point - &self.phase;
        let step = self.wrapping_step();
        if &delta % &step != BigInt::ZERO { return Some(Condition::Constant(false)); }
        let period = &self.modulus / &step;
        if period == BigInt::from(1) { return Some(Condition::Constant(true)); }
        let inverse = modular_inverse(residue(&(&self.step / &step), &period), period.clone())?;
        let solution = residue(&((delta / step) * inverse), &period);
        let bounds = self.basis.bounds(path);
        let (low, high) = (bounds.low?, bounds.high?);
        let first = &low + residue(&(solution - &low), &period);
        if first > high { return Some(Condition::Constant(false)); }
        if &first + period <= high { return None; }
        Some(self.basis.equals(first))
    }

    fn band_origins(&self, path: &PathCondition) -> Option<(BigInt, BigInt)> {
        let source = self.basis.bounds(path);
        let (low, high) = (source.low?, source.high?);
        let origin = |base: &BigInt| {
            let entry = base * &self.step + &self.phase - &self.low;
            &entry - residue(&entry, &self.modulus)
        };
        let first = origin(&low);
        let last = origin(&high);
        if first <= last { Some((first, last)) } else { Some((last, first)) }
    }

    fn project_band(&self, band: BigInt) -> Option<Value> {
        let bias = &self.phase - band;
        if self.step == BigInt::ZERO {
            return Some(Value::Integer(super::Term::constant(bias)));
        }
        Some(match self.basis.as_ref() {
            ResidueBasis::Difference(term) => Value::ScaledInteger(ScaledInteger {
                term: term.clone(), scale: self.step.clone(), bias,
            }),
            ResidueBasis::Quotient(value) => Value::IntegerQuotient(
                value.scaled(&self.step)?.translated(bias),
            ),
        })
    }

    /// A later guard may restrict a previously wrapped value to one band.
    /// Substitute the exact affine coordinate on that row; leave rows
    /// crossing a wrap in their original periodic representation.
    fn single_band(&self, path: &PathCondition) -> Option<Value> {
        let (low, high) = self.band_origins(path)?;
        if low != high { return None; }
        self.project_band(low)
    }

    /// Partitions induced by an actual adjacent wrap, not a search cap:
    /// neither lane gets a new free value. Wider images retain their
    /// periodic representation and use its algebraic transfers.
    fn adjacent_bands(&self, path: &PathCondition) -> Option<Vec<(Condition, Value)>> {
        let (lo, hi) = self.band_origins(path)?;
        if lo == hi {
            return Some(vec![(Condition::Constant(true), self.project_band(lo)?)]);
        }
        if &hi - &lo != self.modulus { return None; }
        let lower = self.project_band(lo)?;
        let upper = self.project_band(hi)?;
        let end = Value::Integer(super::Term::constant(self.high.clone()));
        let split = super::pure::integer_comparison(path, &lower, &end, Relation::Le)?;
        Some(vec![(split.clone(), lower), (Condition::Not(Box::new(split)), upper)])
    }

    fn compare_adjacent_bands(
        path: &PathCondition, left: &Value, right: &Value, relation: Relation,
    ) -> Option<Condition> {
        let lanes = |value: &Value| match value {
            Value::MachineResidue(image) => image.adjacent_bands(path),
            _ => Some(vec![(Condition::Constant(true), value.clone())]),
        };
        let lhs = lanes(left)?;
        let rhs = lanes(right)?;
        let mut result = Condition::Constant(false);
        for (l, left) in &lhs {
            for (r, right) in &rhs {
                let pairing = Condition::And(Box::new(l.clone()), Box::new(r.clone()));
                // Compare on the actual intersection; incompatible bands
                // cannot force a fake open branch. Keep each intersection
                // in the resulting formula, including DBM disjunctions.
                let active = path.refine(&pairing, true);
                if active.is_empty() { continue; }
                // The paired guards are single comparisons (or negations
                // of single comparisons), hence their intersection has
                // at most one active conjunction.
                let [row] = active.as_slice() else { return None; };
                let test = super::pure::integer_comparison(row, left, right, relation)?;
                let observed = Condition::And(Box::new(pairing), Box::new(test));
                result = Condition::Or(Box::new(result), Box::new(observed));
            }
        }
        Some(result)
    }

    /// If the wider period is a multiple of the smaller one, its rank
    /// is the smaller rank plus a nonnegative multiple of that period.
    /// Bounds obtained from this relationship remain valid over an
    /// arbitrary number of bands, even when neither operand has a
    /// differentiable affine view on this path.
    fn nested_period_difference(narrower: &Self, wider: &Self, path: &PathCondition) -> Option<IntegerBounds> {
        if narrower.modulus >= wider.modulus
            || &wider.modulus % &narrower.modulus != BigInt::ZERO
            || (&wider.step - &narrower.step) % &narrower.modulus != BigInt::ZERO
        { return None; }
        let displacement = wider.basis.displacement_from(&narrower.basis, path)?;
        let displaced = &wider.phase - &wider.low + displacement * &wider.step;
        if (displaced - (&narrower.phase - &narrower.low)) % &narrower.modulus != BigInt::ZERO {
            return None;
        }
        let anchor = &narrower.low - &wider.low;
        Some(IntegerBounds {
            low: Some(&anchor - (&wider.modulus - &narrower.modulus)),
            high: Some(anchor),
        })
    }

    pub(super) fn compare(path: &PathCondition, left: &Value, right: &Value, relation: Relation)
        -> Option<Condition>
    {
        use Relation::*;
        if let (Value::MachineResidue(a), Value::MachineResidue(b)) = (left, right) {
            if a.modulus == b.modulus && (&a.step - &b.step) % &a.modulus == BigInt::ZERO {
                if let Some(displacement) = a.basis.displacement_from(&b.basis, path) {
                    let displaced = &a.phase - &a.low + displacement * &a.step;
                    let phase_difference = (displaced - (&b.phase - &b.low)) % &a.modulus;
                    if phase_difference == BigInt::ZERO {
                        let delta = &a.low - &b.low;
                        return Some(Condition::Constant(IntegerBounds { low: Some(delta.clone()), high: Some(delta) }
                            .decide_zero(relation)?));
                    }
                    if a.low == b.low && matches!(relation, Eq | Ne) {
                        return Some(Condition::Constant(relation == Ne));
                    }
                }
            }
            if let Some(decided) = Self::nested_period_difference(a, b, path)
                .and_then(|difference| difference.decide_zero(relation))
                .or_else(|| Self::nested_period_difference(b, a, path)
                    .and_then(|difference| difference.decide_zero(super::scalar_order::reverse_relation(relation))))
            {
                return Some(Condition::Constant(decided));
            }
            if matches!(relation, Eq | Ne) {
                if let Some(equals) = a.combine(b, true, path)
                    .and_then(|delta| delta.equal_constant(path, &BigInt::ZERO))
                {
                    return Some(if relation == Ne { Condition::Not(Box::new(equals)) } else { equals });
                }
                let common = gcd(a.wrapping_step(), b.wrapping_step());
                if (&a.phase - &b.phase) % common != BigInt::ZERO {
                    return Some(Condition::Constant(relation == Ne));
                }
            }
        }
        let left_band = match left { Value::MachineResidue(value) => value.single_band(path), _ => None };
        let right_band = match right { Value::MachineResidue(value) => value.single_band(path), _ => None };
        if (left_band.is_some() || right_band.is_some())
            && !(matches!(left, Value::MachineResidue(_)) && left_band.is_none())
            && !(matches!(right, Value::MachineResidue(_)) && right_band.is_none())
        {
            if let Some(condition) = super::pure::integer_comparison(
                path, left_band.as_ref().unwrap_or(left), right_band.as_ref().unwrap_or(right), relation,
            ) {
                return Some(condition);
            }
        }
        if matches!(relation, Eq | Ne) {
            for (image, other) in [(left, right), (right, left)] {
                let Value::MachineResidue(image) = image else { continue; };
                if let Some(equals) = super::pure::exact_integer_value(path, other)
                    .and_then(|point| image.equal_constant(path, &point))
                {
                    return Some(if relation == Ne { Condition::Not(Box::new(equals)) } else { equals });
                }
            }
        }
        let order = |left: IntegerBounds, right: IntegerBounds| IntegerBounds {
            low: left.low.zip(right.high).map(|(a, b)| a - b),
            high: left.high.zip(right.low).map(|(a, b)| a - b),
        }.decide_zero(relation);
        let enclosure = |value: &Value| super::pure::integer_bounds(path, value);
        if let Some(answer) = order(enclosure(left)?, enclosure(right)?) {
            return Some(Condition::Constant(answer));
        }
        // Refine unresolved order queries using the real partial image,
        // not by inventing an ordering between overlapping intervals.
        let precise = |value: &Value| match value {
            Value::MachineResidue(image) => image.extrema(path).or_else(|| enclosure(value)),
            _ => enclosure(value),
        };
        if let Some(answer) = order(precise(left)?, precise(right)?) {
            return Some(Condition::Constant(answer));
        }
        Self::compare_adjacent_bands(path, left, right, relation)
    }
}

/// Find the smallest reachable remainder by counting whether at least
/// one lane lies below a candidate. The added phase raises the quotient
/// exactly when that lane's remainder lies above the candidate.
fn minimum_residue(count: &BigInt, modulus: &BigInt, step: &BigInt, first: &BigInt) -> BigInt {
    let mut low = BigInt::ZERO;
    let mut high = modulus - 1_u8;
    let baseline = floor_sum(count.clone(), modulus.clone(), step.clone(), first.clone());
    while low < high {
        let cut = &low + ((&high - &low) >> 1_u8);
        let raised = floor_sum(count.clone(), modulus.clone(), step.clone(),
            first + modulus - 1_u8 - &cut);
        if raised - &baseline < *count { high = cut; } else { low = cut + 1_u8; }
    }
    low
}

/// Sum floor((step*i + first)/modulus), i=0..count, by exchanging
/// axes in the integer lattice. Inputs here are all nonnegative.
fn floor_sum(mut count: BigInt, mut modulus: BigInt, mut step: BigInt, mut first: BigInt) -> BigInt {
    let mut sum = BigInt::ZERO;
    loop {
        if step >= modulus {
            sum += (&count - 1_u8) * &count * (&step / &modulus) / 2_u8;
            step %= &modulus;
        }
        if first >= modulus {
            sum += &count * (&first / &modulus);
            first %= &modulus;
        }
        let top = &step * &count + &first;
        if top < modulus { return sum; }
        count = &top / &modulus;
        first = top % &modulus;
        std::mem::swap(&mut modulus, &mut step);
    }
}

fn modular_inverse(value: BigInt, modulus: BigInt) -> Option<BigInt> {
    let (mut r, mut next_r) = (modulus, value);
    let (mut coefficient, mut next_coefficient) = (BigInt::ZERO, BigInt::from(1));
    while next_r != BigInt::ZERO {
        let quotient = &r / &next_r;
        (r, next_r) = (next_r.clone(), r - &quotient * next_r);
        (coefficient, next_coefficient) =
            (next_coefficient.clone(), coefficient - &quotient * next_coefficient);
    }
    (r == BigInt::from(1)).then_some(coefficient)
}
