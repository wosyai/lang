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
    NarrowThenWiden,
    PowerOfTwoScaleDown { factor: u64 },
    PowerOfTwoScaleUp { factor: u64, divide: bool, normal_band: bool },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Directed { Lower, Nearest, Identity, Upper }

fn positive_power_of_two(value: f64) -> bool {
    if !value.is_finite() || value <= 0.0 { return false; }
    // f64 represents every f32 factor exactly. A normal power has
    // zero mantissa and a subnormal power one set bit.
    let bits = value.to_bits();
    let exponent = (bits >> 52) & 0x7ff;
    let fraction = bits & 0x000f_ffff_ffff_ffff;
    if exponent == 0 { fraction.is_power_of_two() } else { fraction == 0 }
}

impl FloatProjection {
    pub(super) fn new(path: &PathCondition, input: &Value, operation: CoreOperationId,
                      result: FiniteOrder) -> Option<Self> {
        let (source, source_rank) = FiniteOrder::rank_expression(input)?;
        use CoreOperationId::*;
        let valid = match operation {
            FloatTrunc => (source, result) == (FiniteOrder::F64, FiniteOrder::F32),
            FloatExtend => (source, result) == (FiniteOrder::F32, FiniteOrder::F64),
            FloatFloor | FloatCeil | FloatRoundNearest =>
                source == result && matches!(source, FiniteOrder::F32 | FiniteOrder::F64),
            _ => false,
        };
        if !valid { return None; }
        let image = Self { source_rank: Arc::new(source_rank), source, result, mapping: FloatMapping::Direct(operation) };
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
        if !positive_power_of_two(value) { return None; }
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
        let image = Self { source_rank: Arc::new(source_rank), source, result: source,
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
        if !positive_power_of_two(factor_value) { return None; }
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
        let image = Self { source_rank: Arc::new(source_rank), source, result: source,
            mapping: FloatMapping::PowerOfTwoScaleUp { factor: factor_bits, divide, normal_band } };
        image.rank_bounds(path)?;
        Some(image)
    }

    pub(super) fn order(&self) -> FiniteOrder { self.result }
    pub(super) fn is_integral_round(&self) -> bool {
        matches!(self.mapping, FloatMapping::Direct(CoreOperationId::FloatFloor | CoreOperationId::FloatCeil
            | CoreOperationId::FloatRoundNearest))
    }

    fn is_widening(&self) -> bool {
        matches!(self.mapping, FloatMapping::Direct(CoreOperationId::FloatExtend) | FloatMapping::NarrowThenWiden)
    }

    pub(super) fn widen_narrowed_f32(&self) -> Option<Self> {
        (self.mapping == FloatMapping::Direct(CoreOperationId::FloatTrunc)).then(|| Self {
            source_rank: Arc::clone(&self.source_rank), source: self.source, result: FiniteOrder::F64,
            mapping: FloatMapping::NarrowThenWiden,
        })
    }

    fn original_narrowing(&self) -> Option<Self> {
        (self.mapping == FloatMapping::NarrowThenWiden).then(|| Self {
            source_rank: Arc::clone(&self.source_rank), source: self.source, result: FiniteOrder::F32,
            mapping: FloatMapping::Direct(CoreOperationId::FloatTrunc),
        })
    }

    pub(super) fn widened_f32_bounds(&self, path: &PathCondition) -> Option<super::IntegerBounds> {
        match self.mapping {
            FloatMapping::Direct(CoreOperationId::FloatExtend) => super::pure::integer_bounds(path, self.coordinate()),
            FloatMapping::NarrowThenWiden => {
                let (low, high) = self.original_narrowing()?.rank_bounds(path)?;
                Some(super::IntegerBounds { low: Some(low.into()), high: Some(high.into()) })
            }
            _ => None,
        }
    }

    /// Narrowing an exact F64 embedding gives back the actual F32
    /// value. In the two-stage case that is the rounded F32 image, not
    /// the original F64 input.
    pub(super) fn restored_f32(&self, path: &PathCondition) -> Option<Value> {
        match self.mapping {
            FloatMapping::Direct(CoreOperationId::FloatExtend) =>
                FiniteOrder::F32.from_rank_difference(path, &super::pure::as_difference(self.coordinate())?),
            FloatMapping::NarrowThenWiden => Some(Value::FloatProjection(self.original_narrowing()?)),
            _ => None,
        }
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
            already_odd => already_odd,
        };
        Some(Self { source_rank: Arc::new(coordinate), source: self.source, result: self.result, mapping })
    }

    pub(super) fn same_mapping(&self, other: &Self) -> bool {
        if self.source != other.source || self.result != other.result { return false; }
        match (self.mapping, other.mapping) {
            (FloatMapping::PowerOfTwoScaleUp { factor: a, divide: x, .. },
                FloatMapping::PowerOfTwoScaleUp { factor: b, divide: y, .. }) => a == b && x == y,
            (left, right) => left == right,
        }
    }

    pub(super) fn observe_rank(&self, rank: &BigInt) -> Option<Value> {
        let input = self.source.value_at(u64::try_from(rank).ok()?)?;
        let point = super::machine_scalar::finite_float_operation;
        match self.mapping {
            FloatMapping::Direct(op) => point(op, self.result, &input),
            FloatMapping::PowerOfTwoScaleDown { factor }
            | FloatMapping::PowerOfTwoScaleUp { factor, .. } => {
                let operation = if matches!(self.mapping, FloatMapping::PowerOfTwoScaleUp { divide: true, .. }) {
                    BinaryOperator::Divide
                } else { BinaryOperator::Multiply };
                let factor = match self.source {
                    FiniteOrder::F32 => Value::Float32(u32::try_from(factor).ok()?),
                    FiniteOrder::F64 => Value::Float64(factor),
                    FiniteOrder::Char => return None,
                };
                super::machine_scalar::finite_float_binary(&PathCondition::default(), operation, &input, &factor)
            }
            FloatMapping::NarrowThenWiden => point(CoreOperationId::FloatExtend, FiniteOrder::F64,
                &point(CoreOperationId::FloatTrunc, FiniteOrder::F32, &input)?),
        }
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
        matches!(self.mapping, FloatMapping::Direct(CoreOperationId::FloatTrunc)
            | FloatMapping::PowerOfTwoScaleDown { .. } | FloatMapping::PowerOfTwoScaleUp { normal_band: true, .. })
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
        let (mantissa_bits, sign_mask) = match self.source {
            FiniteOrder::F32 => (23, 1_u64 << 31),
            FiniteOrder::F64 => (52, 1_u64 << 63),
            FiniteOrder::Char => return None,
        };
        let rank = |bits| {
            let value = match self.source {
                FiniteOrder::F32 => Value::Float32(u32::try_from(bits).ok()?),
                FiniteOrder::F64 => Value::Float64(bits),
                FiniteOrder::Char => return None,
            };
            FiniteOrder::observe(&value)?.1.exact_constant().cloned()
        };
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
        let threshold = 1_u64 << mantissa_bits;
        let (min, max) = self.source.domain();
        project(min.into(), rank(sign_mask | threshold)?)?;
        project(rank(threshold)?, max.into())?;
        for sign in [0, sign_mask] {
            let zero = rank(sign)?;
            project(zero.clone(), zero)?;
            for bit in 0..mantissa_bits {
                let a = rank(sign | (1_u64 << bit))?;
                let b = rank(sign | ((1_u64 << (bit + 1)) - 1))?;
                if a <= b { project(a, b)?; } else { project(b, a)?; }
            }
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

    fn directed_coordinate(value: &Value) -> Option<(FiniteOrder, Value, Directed)> {
        if let Value::FloatProjection(image) = value {
            let direction = match image.mapping {
                FloatMapping::Direct(CoreOperationId::FloatFloor) => Directed::Lower,
                FloatMapping::Direct(CoreOperationId::FloatRoundNearest) => Directed::Nearest,
                FloatMapping::Direct(CoreOperationId::FloatCeil) => Directed::Upper,
                _ => return None,
            };
            return Some((image.order(), image.coordinate().clone(), direction));
        }
        let (order, coordinate) = FiniteOrder::rank_expression(value)?;
        matches!(order, FiniteOrder::F32 | FiniteOrder::F64)
            .then_some((order, coordinate, Directed::Identity))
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

    pub(super) fn compare(path: &PathCondition, left: &Value, right: &Value,
                         relation: Relation, representation: bool) -> Option<Condition> {
        if !representation {
            if let Some(known) = Self::compare_directed(path, left, right, relation) {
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
