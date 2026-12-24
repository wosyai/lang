//! Monotone finite IEEE operations over an existing rank coordinate.
//! The projection never creates a second input or approximates either zero.

use super::{Condition, FiniteOrder, PathCondition, Relation, Term, Value};
use super::super::{BinaryOperator, CoreOperationId};
use num_bigint::BigInt;
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct FloatProjection {
    source_rank: Arc<Value>,
    source: FiniteOrder,
    result: FiniteOrder,
    mapping: FloatMapping,
    lifted_f32: bool,
    prior: Option<Arc<Self>>,
}

pub(super) struct DyadicRankBand {
    pub source_first: u64,
    pub source_last: u64,
    pub first: u64,
    pub last: u64,
    pub stride: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FloatMapping {
    Direct(CoreOperationId),
    PowerOfTwoScaleDown { factor: u64 },
    PowerOfTwoScaleUp { factor: u64, divide: bool, normal_band: bool },
    PositiveRoundedScale { factor: u64, divide: bool },
    RoundedTranslation { constant: u64, subtract: bool, mirrored: bool },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Directed { Lower, Nearest, Identity, Upper }

fn power_of_two_exponent(value: f64) -> Option<i32> {
    if !value.is_finite() || value <= 0.0 { return None; }
    // f64 represents every f32 factor exactly. A normal power has
    // zero mantissa and a subnormal power one set bit.
    let bits = value.to_bits();
    let exponent = ((bits >> 52) & 0x7ff) as i32;
    let fraction = bits & 0x000f_ffff_ffff_ffff;
    if exponent == 0 {
        fraction.is_power_of_two().then(|| fraction.trailing_zeros() as i32 - 1074)
    } else {
        (fraction == 0).then_some(exponent - 1023)
    }
}

/// Canonical normal/sign bands plus one band per subnormal leading
/// significand bit. Preserve each signed zero separately.
pub(super) fn significand_rank_bands(order: FiniteOrder) -> Option<Vec<(u64, u64)>> {
    let (mantissa_bits, sign_mask) = match order {
        FiniteOrder::F32 => (23, 1_u64 << 31),
        FiniteOrder::F64 => (52, 1_u64 << 63),
        FiniteOrder::Char => return None,
    };
    let rank = |bits| {
        let value = match order {
            FiniteOrder::F32 => Value::Float32(u32::try_from(bits).ok()?),
            FiniteOrder::F64 => Value::Float64(bits),
            FiniteOrder::Char => return None,
        };
        u64::try_from(FiniteOrder::observe(&value)?.1.exact_constant()?).ok()
    };
    let threshold = 1_u64 << mantissa_bits;
    let (min, max) = order.domain();
    let mut bands = vec![(min, rank(sign_mask | threshold)?), (rank(threshold)?, max)];
    for sign in [0, sign_mask] {
        let zero = rank(sign)?;
        bands.push((zero, zero));
        for bit in 0..mantissa_bits {
            let a = rank(sign | (1_u64 << bit))?;
            let b = rank(sign | ((1_u64 << (bit + 1)) - 1))?;
            bands.push((a.min(b), a.max(b)));
        }
    }
    Some(bands)
}

impl FloatProjection {
    pub(super) fn new(path: &PathCondition, input: &Value, operation: CoreOperationId,
                      result: FiniteOrder) -> Option<Self> {
        use CoreOperationId::*;
        let (source, source_rank, input_order, prior) = match input {
            Value::FloatProjection(prior) if operation == FloatTrunc =>
                (prior.source, Arc::clone(&prior.source_rank), prior.result, Some(Arc::new(prior.clone()))),
            Value::FloatProjection(prior) if matches!(operation, FloatFloor | FloatCeil | FloatRoundNearest) => {
                if prior.result == result && prior.rounds_to_integral() { return Some(prior.clone()); }
                (prior.source, Arc::clone(&prior.source_rank), prior.result, Some(Arc::new(prior.clone())))
            }
            other => {
                let (source, source_rank) = FiniteOrder::rank_expression(other)?;
                (source, Arc::new(source_rank), source, None)
            }
        };
        let valid = match operation {
            FloatTrunc => (input_order, result) == (FiniteOrder::F64, FiniteOrder::F32),
            FloatExtend => (input_order, result) == (FiniteOrder::F32, FiniteOrder::F64),
            FloatFloor | FloatCeil | FloatRoundNearest =>
                input_order == result && matches!(input_order, FiniteOrder::F32 | FiniteOrder::F64),
            _ => false,
        };
        if !valid { return None; }
        let image = Self { source_rank, source, result, lifted_f32: false, mapping: FloatMapping::Direct(operation), prior };
        image.rank_bounds(path)?;
        Some(image)
    }

    /// A positive dyadic scale <= 1 never overflows. Its finite
    /// result ranks remain contiguous: normal values shift exponent,
    /// while subnormal spacing can only collapse consecutive inputs.
    pub(super) fn scale_down(path: &PathCondition, input: &Value, factor: &Value,
                            operation: BinaryOperator) -> Option<Self> {
        let (source, source_rank) = FiniteOrder::rank_expression(input)?;
        let value = match (source, factor) {
            (FiniteOrder::F32, Value::Float32(bits)) => f64::from(f32::from_bits(*bits)),
            (FiniteOrder::F64, Value::Float64(bits)) => f64::from_bits(*bits),
            _ => return None,
        };
        power_of_two_exponent(value)?;
        let reduced = match operation {
            BinaryOperator::Multiply if value <= 1.0 => value,
            BinaryOperator::Divide if value >= 1.0 => value.recip(),
            _ => return None,
        };
        let factor = match source {
            FiniteOrder::F32 => u64::from((reduced as f32).to_bits()),
            FiniteOrder::F64 => reduced.to_bits(),
            FiniteOrder::Char => return None,
        };
        let image = Self { source_rank: Arc::new(source_rank), source, result: source, lifted_f32: false, prior: None,
            mapping: FloatMapping::PowerOfTwoScaleDown { factor } };
        image.rank_bounds(path)?;
        Some(image)
    }

    /// Positive dyadic expansion. Normal inputs shift exponents;
    /// subnormal inputs require separately preserved output rank strides.
    /// Endpoint checks reject any admitted non-finite result.
    pub(super) fn scale_up(path: &PathCondition, input: &Value, factor: &Value,
                                 operation: BinaryOperator) -> Option<Self> {
        let (source, source_rank) = FiniteOrder::rank_expression(input)?;
        let (factor_bits, factor_value, lower_positive, upper_negative) = match (source, factor) {
            (FiniteOrder::F32, Value::Float32(bits)) =>
                (u64::from(*bits), f64::from(f32::from_bits(*bits)), Value::Float32(f32::MIN_POSITIVE.to_bits()),
                    Value::Float32((-f32::MIN_POSITIVE).to_bits())),
            (FiniteOrder::F64, Value::Float64(bits)) =>
                (*bits, f64::from_bits(*bits), Value::Float64(f64::MIN_POSITIVE.to_bits()),
                    Value::Float64((-f64::MIN_POSITIVE).to_bits())),
            _ => return None,
        };
        power_of_two_exponent(factor_value)?;
        let divide = match operation {
            BinaryOperator::Multiply if factor_value > 1.0 => false,
            BinaryOperator::Divide if factor_value < 1.0 => true,
            _ => return None,
        };
        let (_, normal_above) = FiniteOrder::observe(&lower_positive)?;
        let (_, normal_below) = FiniteOrder::observe(&upper_negative)?;
        let known = super::pure::integer_bounds(path, &source_rank)?;
        let normal_band = &known.low? >= normal_above.exact_constant()? ||
            &known.high? <= normal_below.exact_constant()?;
        let image = Self { source_rank: Arc::new(source_rank), source, result: source, lifted_f32: false, prior: None,
            mapping: FloatMapping::PowerOfTwoScaleUp { factor: factor_bits, divide, normal_band } };
        image.rank_bounds(path)?;
        Some(image)
    }

    /// Positive finite constants preserve IEEE rank order, even when
    /// their rounded image outside the power-of-two case is sparse. The exact inverse uses
    /// the original carrier, not an interval substituted for the image.
    pub(super) fn positive_rounded_scale(
        path: &PathCondition, input: &Value, factor: &Value, operation: BinaryOperator,
    ) -> Option<Self> {
        let divide = match operation {
            BinaryOperator::Multiply => false,
            BinaryOperator::Divide => true,
            _ => return None,
        };
        // Decimal normalization scales an already rounded value. Keep the
        // previous map on its original coordinate; combining factors would
        // incorrectly round only once.
        let (source, source_rank, operand_order, prior) = Self::operand_axis(input)?;
        let factor = match (operand_order, factor) {
            (FiniteOrder::F32, Value::Float32(bits))
                if f32::from_bits(*bits).is_finite() && f32::from_bits(*bits) > 0.0 => u64::from(*bits),
            (FiniteOrder::F64, Value::Float64(bits))
                if f64::from_bits(*bits).is_finite() && f64::from_bits(*bits) > 0.0 => *bits,
            _ => return None,
        };
        let image = Self { source_rank, source, result: operand_order, prior,
            mapping: FloatMapping::PositiveRoundedScale { factor, divide }, lifted_f32: false };
        // No NaN or infinity is introduced. Both admitted extrema must
        // have finite machine results; only then is the whole lane finite.
        image.rank_bounds(path)?;
        Some(image)
    }

    pub(super) fn rounded_translation(
        path: &PathCondition, input: &Value, constant: &Value, operation: BinaryOperator,
    ) -> Option<Self> {
        let subtract = match operation {
            BinaryOperator::Add => false,
            BinaryOperator::Subtract => true,
            _ => return None,
        };
        let (source, source_rank, operand_order, prior) = Self::operand_axis(input)?;
        let constant = match (operand_order, constant) {
            (FiniteOrder::F32, Value::Float32(bits))
                if f32::from_bits(*bits).is_finite() && f32::from_bits(*bits) != 0.0 => u64::from(*bits),
            (FiniteOrder::F64, Value::Float64(bits))
                if f64::from_bits(*bits).is_finite() && f64::from_bits(*bits) != 0.0 => *bits,
            _ => return None,
        };
        let image = Self { source_rank, source, result: operand_order, prior,
            mapping: FloatMapping::RoundedTranslation { constant, subtract, mirrored: false }, lifted_f32: false };
        image.rank_bounds(path)?;
        Some(image)
    }

    pub(super) fn order(&self) -> FiniteOrder { self.result }

    // Compose on the original lattice, but evaluate each prepared
    // operator at the width of its operand, including after widening.
    fn operand_axis(input: &Value) -> Option<(FiniteOrder, Arc<Value>, FiniteOrder, Option<Arc<Self>>)> {
        match input {
            Value::FloatProjection(image) => Some((image.source, Arc::clone(&image.source_rank),
                image.result, Some(Arc::new(image.clone())))),
            other => {
                let (order, rank) = FiniteOrder::rank_expression(other)?;
                Some((order, Arc::new(rank), order, None))
            }
        }
    }
    fn rounds_to_integral(&self) -> bool {
        matches!(self.mapping, FloatMapping::Direct(CoreOperationId::FloatFloor | CoreOperationId::FloatCeil
            | CoreOperationId::FloatRoundNearest))
    }

    pub(super) fn integral_round_lattice(&self, path: &PathCondition) -> Option<(FiniteOrder, u64, u64)> {
        // Authoring all attainable central integral values additionally
        // requires a complete source rank interval. Widening preserves
        // every result bit but does not change the rounding precision.
        if self.prior.is_some() || !self.rounds_to_integral() { return None; }
        let original = self.original_f32_image();
        let image = original.as_ref().unwrap_or(self);
        let (low, high) = image.rank_bounds(path)?;
        Some((image.result, low, high))
    }

    pub(super) fn is_widening(&self) -> bool {
        self.lifted_f32 || self.mapping == FloatMapping::Direct(CoreOperationId::FloatExtend)
    }

    /// Widen the already projected F32 image, not the original scalar
    /// and not a filled-in F64 interval. Sparse recipes retain their
    /// holes through the original rank coordinate just as narrowing
    /// does. A translation can cross an exponent boundary, and an
    /// upward dyadic scale can skip subnormal mantissas. The latter
    /// retains its source significand bands through the exact lift.
    pub(super) fn widen_f32_image(&self) -> Option<Self> {
        (self.result == FiniteOrder::F32).then(|| Self {
            result: FiniteOrder::F64, lifted_f32: true, ..self.clone()
        })
    }

    fn original_f32_image(&self) -> Option<Self> {
        self.lifted_f32.then(|| Self {
            result: FiniteOrder::F32, lifted_f32: false, ..self.clone()
        })
    }

    pub(super) fn widened_f32_bounds(&self, path: &PathCondition) -> Option<super::IntegerBounds> {
        if self.mapping == FloatMapping::Direct(CoreOperationId::FloatExtend) {
            return super::pure::integer_bounds(path, self.coordinate());
        }
        let original = self.original_f32_image()?;
        if !original.has_contiguous_result_ranks() { return None; }
        let (low, high) = original.rank_bounds(path)?;
        Some(super::IntegerBounds { low: Some(low.into()), high: Some(high.into()) })
    }

    /// Narrowing an exact F64 embedding recovers the actual F32 value.
    pub(super) fn restored_f32(&self, path: &PathCondition) -> Option<Value> {
        if self.mapping == FloatMapping::Direct(CoreOperationId::FloatExtend) {
            return FiniteOrder::F32.from_rank_difference(path, &super::pure::as_difference(self.coordinate())?);
        }
        Some(Value::FloatProjection(self.original_f32_image()?))
    }

    pub(super) fn coordinate(&self) -> &Value { &self.source_rank }

    /// f(-x) = -f(x) for narrowing, widening and nearest-even.
    /// Floor and ceiling exchange roles. Reflect the source coordinate
    /// rather than severing the original path or losing either zero.
    pub(super) fn reflected(&self, path: &PathCondition) -> Option<Self> {
        let source = self.source.from_rank_difference(path, &super::pure::as_difference(self.coordinate())?)?;
        let reflected = FiniteOrder::reflect(path, &source)?;
        let (order, coordinate) = FiniteOrder::rank_expression(&reflected)?;
        if order != self.source { return None; }
        let mapping = match self.mapping {
            FloatMapping::Direct(CoreOperationId::FloatFloor) => FloatMapping::Direct(CoreOperationId::FloatCeil),
            FloatMapping::Direct(CoreOperationId::FloatCeil) => FloatMapping::Direct(CoreOperationId::FloatFloor),
            FloatMapping::RoundedTranslation { constant, subtract, mirrored } =>
                FloatMapping::RoundedTranslation { constant, subtract, mirrored: !mirrored },
            already_odd => already_odd,
        };
        let prior = match &self.prior {
            None => None,
            Some(prior) => Some(Arc::new(prior.reflected(path)?)),
        };
        Some(Self { source_rank: Arc::new(coordinate), mapping, prior, ..self.clone() })
    }

    pub(super) fn same_mapping(&self, other: &Self) -> bool {
        if self.source != other.source || self.result != other.result || self.lifted_f32 != other.lifted_f32 { return false; }
        match (&self.prior, &other.prior) {
            (None, None) => (),
            (Some(a), Some(b)) if Arc::ptr_eq(a, b) || a.same_mapping(b) => (),
            _ => return false,
        }
        match (self.mapping, other.mapping) {
            (FloatMapping::PowerOfTwoScaleUp { factor: a, divide: x, .. },
                FloatMapping::PowerOfTwoScaleUp { factor: b, divide: y, .. }) => a == b && x == y,
            (left, right) => left == right,
        }
    }

    pub(super) fn observe_rank(&self, rank: &BigInt) -> Option<Value> {
        let input = match &self.prior {
            Some(prior) => prior.observe_rank(rank)?,
            None => self.source.value_at(u64::try_from(rank).ok()?)?,
        };
        let point = super::machine_scalar::finite_float_operation;
        let format = if self.lifted_f32 { FiniteOrder::F32 } else { self.result };
        let output = match self.mapping {
            FloatMapping::Direct(op) => point(op, format, &input),
            FloatMapping::RoundedTranslation { constant, subtract, mirrored } => {
                let empty = PathCondition::default();
                let constant = match format {
                    FiniteOrder::F32 => Value::Float32(u32::try_from(constant).ok()?),
                    FiniteOrder::F64 => Value::Float64(constant),
                    FiniteOrder::Char => return None,
                };
                let input = if mirrored { FiniteOrder::reflect(&empty, &input)? } else { input };
                let operation = if subtract { BinaryOperator::Subtract } else { BinaryOperator::Add };
                let output = super::machine_scalar::finite_float_binary(&empty, operation, &input, &constant)?;
                if mirrored { FiniteOrder::reflect(&empty, &output) } else { Some(output) }
            }
            FloatMapping::PowerOfTwoScaleDown { factor }
            | FloatMapping::PowerOfTwoScaleUp { factor, .. }
            | FloatMapping::PositiveRoundedScale { factor, .. } => {
                let operation = if matches!(self.mapping, FloatMapping::PowerOfTwoScaleUp { divide: true, .. }
                    | FloatMapping::PositiveRoundedScale { divide: true, .. }) {
                    BinaryOperator::Divide
                } else { BinaryOperator::Multiply };
                // The coordinate may be f32 while the prepared operation
                // scales its widened f64 value. Decode at the operation's
                // format rather than the original coordinate's width.
                let factor = match format {
                    FiniteOrder::F32 => Value::Float32(u32::try_from(factor).ok()?),
                    FiniteOrder::F64 => Value::Float64(factor),
                    FiniteOrder::Char => return None,
                };
                super::machine_scalar::finite_float_binary(&PathCondition::default(), operation, &input, &factor)
            }
        }?;
        if self.lifted_f32 { point(CoreOperationId::FloatExtend, FiniteOrder::F64, &output) }
        else { Some(output) }
    }

    fn at(&self, rank: &BigInt) -> Option<u64> {
        let (_, rank) = FiniteOrder::observe(&self.observe_rank(rank)?)?;
        u64::try_from(rank.exact_constant()?).ok()
    }

    /// Exact extremal ranks. Narrowing attains all intervening ranks,
    /// while integral-rounding images have a sparse central band.
    pub(super) fn rank_bounds(&self, path: &PathCondition) -> Option<(u64, u64)> {
        let source = super::pure::integer_bounds(path, &self.source_rank)?;
        Some((self.at(&source.low?)?, self.at(&source.high?)?))
    }

    pub(super) fn exact(&self, path: &PathCondition) -> Option<Value> {
        let (lo, hi) = self.rank_bounds(path)?;
        if lo != hi { return None; }
        self.result.value_at(lo)
    }

    pub(super) fn has_contiguous_result_ranks(&self) -> bool {
        !self.lifted_f32 && match self.mapping {
            FloatMapping::Direct(CoreOperationId::FloatTrunc) =>
                self.prior.as_ref().is_none_or(|previous| previous.has_contiguous_result_ranks()),
            FloatMapping::PowerOfTwoScaleDown { .. } | FloatMapping::PowerOfTwoScaleUp { normal_band: true, .. } => true,
            _ => false,
        }
    }

    pub(super) fn needs_rank_strides(&self) -> bool {
        matches!(self.mapping, FloatMapping::PowerOfTwoScaleUp { normal_band: false, .. })
    }

    /// Each subnormal input is a positive or negative integer mantissa
    /// times the smallest representable subnormal. Where that integer
    /// has a fixed leading bit, the output uses a fixed exponent (or is
    /// still subnormal), so its bits advance by one exact rank stride.
    /// We visit exponent bands, never the admissible individual values.
    pub(super) fn dyadic_rank_strides(&self, path: &PathCondition) -> Option<Vec<DyadicRankBand>> {
        if !self.needs_rank_strides() { return None; }
        let known = super::pure::integer_bounds(path, &self.source_rank)?;
        let low = known.low?;
        let high = known.high?;
        let mut result = Vec::new();
        let mut project = |first: BigInt, last: BigInt| -> Option<()> {
            let first = first.max(low.clone());
            let last = last.min(high.clone());
            if first > last { return Some(()); }
            let from = self.at(&first)?;
            let to = self.at(&last)?;
            let step = if first == last { 1 } else {
                let step = self.at(&(&first + 1_u8))?.checked_sub(from)?;
                let cells = u64::try_from(&last - &first).ok()?;
                if step == 0 || u128::from(to.checked_sub(from)?) != u128::from(step) * u128::from(cells) {
                    return None;
                }
                step
            };
            result.push(DyadicRankBand {
                source_first: u64::try_from(first).ok()?, source_last: u64::try_from(last).ok()?,
                first: from, last: to, stride: step,
            });
            Some(())
        };
        for (first, last) in significand_rank_bands(self.source)? {
            project(first.into(), last.into())?;
        }
        Some(result)
    }

    pub(super) fn below_output_rank(&self, path: &PathCondition, rank: u64) -> Option<Condition> {
        let first = self.cut(path, rank, false)?;
        super::pure::integer_comparison(path, self.coordinate(), &Value::Integer(Term::constant(first)), Relation::Lt)
    }

    fn cut(&self, path: &PathCondition, rank: u64, strict: bool) -> Option<BigInt> {
        super::scalar_order::first_monotone_cut(path, &self.source_rank, |source| {
            let actual = self.at(source)?;
            Some(if strict { actual > rank } else { actual >= rank })
        })
    }

    fn directed_coordinate(value: &Value) -> Option<((FiniteOrder, FiniteOrder), Value, Directed)> {
        if let Value::FloatProjection(image) = value {
            if image.prior.is_some() { return None; }
            let direction = match image.mapping {
                FloatMapping::Direct(CoreOperationId::FloatFloor) => Directed::Lower,
                FloatMapping::Direct(CoreOperationId::FloatRoundNearest) => Directed::Nearest,
                FloatMapping::Direct(CoreOperationId::FloatCeil) => Directed::Upper,
                _ => return None,
            };
            return Some(((image.source, image.order()), image.coordinate().clone(), direction));
        }
        let (order, coordinate) = FiniteOrder::rank_expression(value)?;
        matches!(order, FiniteOrder::F32 | FiniteOrder::F64)
            .then_some(((order, order), coordinate, Directed::Identity))
    }

    /// Results of these operations bracket the same finite observation;
    /// the nearest result and the original number are not ordered in
    /// the middle. This is numeric ordering, never bit identity.
    fn compare_directed(path: &PathCondition, left: &Value, right: &Value, relation: Relation) -> Option<bool> {
        let (a_order, a_rank, a) = Self::directed_coordinate(left)?;
        let (b_order, b_rank, b) = Self::directed_coordinate(right)?;
        if a_order != b_order { return None; }
        let same = super::pure::integer_comparison(path, &a_rank, &b_rank, Relation::Eq)?;
        if path.fact(&same) != super::ConditionFact::AlwaysTrue { return None; }
        let less_equal = a == b || a == Directed::Lower || b == Directed::Upper;
        let greater_equal = a == b || a == Directed::Upper || b == Directed::Lower;
        match relation {
            Relation::Eq if less_equal && greater_equal => Some(true),
            Relation::Ne if less_equal && greater_equal => Some(false),
            Relation::Le if less_equal => Some(true),
            Relation::Ge if greater_equal => Some(true),
            Relation::Lt if greater_equal => Some(false),
            Relation::Gt if less_equal => Some(false),
            _ => None,
        }
    }

    fn dyadic_coordinate(value: &Value) -> Option<(FiniteOrder, FiniteOrder, bool, Value, i32)> {
        if let Value::FloatProjection(image) = value {
            let (factor, divide) = match image.mapping {
                FloatMapping::PowerOfTwoScaleDown { factor } => (factor, false),
                FloatMapping::PowerOfTwoScaleUp { factor, divide, .. } => (factor, divide),
                _ => return None,
            };
            let factor = match image.source {
                FiniteOrder::F32 => f64::from(f32::from_bits(u32::try_from(factor).ok()?)),
                FiniteOrder::F64 => f64::from_bits(factor),
                FiniteOrder::Char => return None,
            };
            let exponent = power_of_two_exponent(factor)?;
            let exponent = if divide { -exponent } else { exponent };
            Some((image.source, image.result, image.lifted_f32, image.coordinate().clone(), exponent))
        } else {
            let (order, rank) = FiniteOrder::rank_expression(value)?;
            (order != FiniteOrder::Char).then_some((order, order, false, rank, 0))
        }
    }

    /// Powers of two scale the same real input monotonically. IEEE
    /// rounding can collapse distinct values but never reverse the
    /// order. Compare coefficients only after proving source identity.
    fn compare_dyadic(path: &PathCondition, left: &Value, right: &Value, relation: Relation) -> Option<bool> {
        let (source, output, lifted, x, a) = Self::dyadic_coordinate(left)?;
        let (other_source, other_output, other_lifted, y, b) = Self::dyadic_coordinate(right)?;
        if (source, output, lifted) != (other_source, other_output, other_lifted) { return None; }
        let same = super::pure::integer_comparison(path, &x, &y, Relation::Eq)?;
        if path.fact(&same) != super::ConditionFact::AlwaysTrue { return None; }
        let equal = || matches!(relation, Relation::Eq | Relation::Le | Relation::Ge);
        if a == b { return Some(equal()); }
        let bounds = super::pure::integer_bounds(path, &x)?;
        let negative_zero = BigInt::from(source.negative_zero_rank()?);
        let positive_zero = &negative_zero + 1_u8;
        let nonnegative = bounds.low.is_some_and(|rank| rank >= negative_zero);
        let nonpositive = bounds.high.is_some_and(|rank| rank <= positive_zero);
        if nonnegative && nonpositive { return Some(equal()); }
        let le = (a < b && nonnegative) || (a > b && nonpositive);
        let ge = (a > b && nonnegative) || (a < b && nonpositive);
        match relation {
            Relation::Le if le => Some(true),
            Relation::Ge if ge => Some(true),
            Relation::Lt if ge => Some(false),
            Relation::Gt if le => Some(false),
            _ => None,
        }
    }

    pub(super) fn compare(path: &PathCondition, left: &Value, right: &Value,
                         relation: Relation, representation: bool) -> Option<Condition> {
        if !representation {
            if let Some(known) = Self::compare_dyadic(path, left, right, relation)
                .or_else(|| Self::compare_directed(path, left, right, relation))
            {
                return Some(Condition::Constant(known));
            }
        }
        let (image, other, relation) = match (left, right) {
            (Value::FloatProjection(a), Value::FloatProjection(b))
                if a.same_mapping(b) => {
                if a.is_widening() {
                    let left = a.restored_f32(path)?;
                    let right = b.restored_f32(path)?;
                    return if representation { FiniteOrder::same_representation(path, &left, &right) }
                        else { FiniteOrder::compare(path, &left, &right, relation) };
                }
                if super::pure::integer_comparison(path, &a.source_rank, &b.source_rank, Relation::Eq)
                    .is_some_and(|condition| path.fact(&condition) == super::ConditionFact::AlwaysTrue)
                {
                    return Some(Condition::Constant(matches!(relation, Relation::Eq | Relation::Le | Relation::Ge)));
                }
                if !representation {
                    if let Some(verdict) = super::scalar_order::monotone_comparison(
                        path, &a.source_rank, &b.source_rank, relation)
                    { return Some(Condition::Constant(verdict)); }
                }
                if let Some(endpoint) = b.exact(path) {
                    return Self::compare(path, left, &endpoint, relation, representation);
                }
                return Self::compare(path, &a.exact(path)?, right, relation, representation);
            }
            (Value::FloatProjection(image), other) => (image, other, relation),
            (other, Value::FloatProjection(image)) => (image, other, super::scalar_order::reverse_relation(relation)),
            _ => return None,
        };
        if let Some(exact) = image.exact(path) {
            return if representation { FiniteOrder::same_representation(path, &exact, other) }
                else { FiniteOrder::compare(path, &exact, other, relation) };
        }
        let value = super::machine_scalar::exact_scalar(path, other)?;
        let (order, rank) = FiniteOrder::observe(&value)?;
        if order != image.result { return None; }
        let rank = u64::try_from(rank.exact_constant()?).ok()?;
        let minus = order.negative_zero_rank()?;
        let (lo, hi) = if !representation && (rank == minus || rank == minus + 1) {
            (minus, minus + 1)
        } else { (rank, rank) };
        let cmp = |target, strict, relation| super::pure::integer_comparison(path, &image.source_rank,
            &Value::Integer(Term::constant(image.cut(path, target, strict)?)), relation);
        super::scalar_order::compare_monotone_cuts(relation,
            |strict, relation| cmp(if strict { hi } else { lo }, strict, relation))
    }
}
