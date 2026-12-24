//! Mechanical scalar conversions, after Prepare has selected the primitive.
//! A runtime poison or out-of-domain result is never turned into a value.

use super::{Condition, ConditionFact, Difference, FiniteOrder, IntegerType, PathCondition, Relation, Term, Value};
use super::super::{BinaryOperator, CoreOperationId, SemanticPrimitive as P, SemanticType};
use num_bigint::BigInt;

fn bits(primitive: P) -> Option<u32> {
    Some(match primitive {
        P::I8 | P::U8 => 8,
        P::I16 | P::U16 => 16,
        P::I32 | P::U32 | P::F32 | P::Char => 32,
        P::I64 | P::U64 | P::F64 => 64,
        P::I128 | P::U128 => 128,
        _ => return None,
    })
}

pub(super) fn exact_scalar(path: &PathCondition, value: &Value) -> Option<Value> {
    if let Value::IntegerFloat(image) = value { return image.exact(path); }
    if let Value::RoundedIntegerFloat(image) = value { return image.exact(path); }
    if let Value::FloatProjection(image) = value { return image.exact(path); }
    let (order, term) = FiniteOrder::rank_expression(value)?;
    let bounds = super::pure::integer_bounds(path, &term)?;
    let low = bounds.low?;
    if bounds.high? != low { return None; }
    order.value_at(u64::try_from(low).ok()?)
}

fn exact_float(path: &PathCondition, value: &Value) -> Option<(f64, bool)> {
    match exact_scalar(path, value)? {
        Value::Float32(bits) => Some((f64::from(f32::from_bits(bits)), true)),
        Value::Float64(bits) => Some((f64::from_bits(bits), false)),
        _ => None,
    }
}

pub(super) fn byte_width(ty: &SemanticType) -> Option<usize> {
    let SemanticType::Primitive(primitive) = ty else { return None; };
    usize::try_from(bits(*primitive)?.div_ceil(8)).ok()
}

pub(super) fn observed_bits(path: &PathCondition, ty: &SemanticType, value: &Value) -> Option<u128> {
    let SemanticType::Primitive(primitive) = ty else { return None; };
    if let Some(integer_type) = IntegerType::from_primitive(*primitive) {
        let integer = super::pure::exact_integer_value(path, value)?;
        if &integer < integer_type.low() || &integer > integer_type.high() { return None; }
        let modulus = BigInt::from(1) << bits(*primitive)?;
        return u128::try_from(if integer < BigInt::ZERO { integer + modulus } else { integer }).ok();
    }
    Some(match (*primitive, exact_scalar(path, value)?) {
        (P::F32, Value::Float32(bits)) => bits.into(),
        (P::F64, Value::Float64(bits)) => bits.into(),
        (P::Char, Value::Char(ch)) => u32::from(ch).into(),
        _ => return None,
    })
}

pub(super) fn value_from_bits(ty: &SemanticType, representation: u128) -> Option<Value> {
    let SemanticType::Primitive(primitive) = ty else { return None; };
    let width = bits(*primitive)?;
    if width < 128 && representation >= (1_u128 << width) { return None; }
    if let Some(ty) = IntegerType::from_primitive(*primitive) {
        let bits = BigInt::from(representation);
        let integer = if &bits > ty.high() { bits - (BigInt::from(1) << width) } else { bits };
        return Some(Value::Integer(Term::constant(integer)));
    }
    match primitive {
        P::F32 => {
            let raw = u32::try_from(representation).ok()?;
            f32::from_bits(raw).is_finite().then_some(Value::Float32(raw))
        }
        P::F64 => {
            let raw = u64::try_from(representation).ok()?;
            f64::from_bits(raw).is_finite().then_some(Value::Float64(raw))
        }
        P::Char => Some(Value::Char(char::from_u32(u32::try_from(representation).ok()?)?)),
        _ => None,
    }
}

pub(super) fn width_mask(width: u32) -> Option<u128> {
    match width { 1..=127 => Some((1_u128 << width) - 1), 128 => Some(u128::MAX), _ => None }
}

pub(super) fn packed_field_bits(
    path: &PathCondition, ty: &SemanticType, value: &Value, width: u32,
) -> Option<u128> {
    let bits = if *ty == SemanticType::Primitive(P::Bool) {
        (width == 1).then_some(())?;
        match path.fact(value.as_bool()?) {
            ConditionFact::AlwaysFalse => 0, ConditionFact::AlwaysTrue => 1,
            ConditionFact::BothPossible => return None,
        }
    } else { observed_bits(path, ty, value)? };
    Some(bits & width_mask(width)?)
}

pub(super) fn packed_field_value(ty: &SemanticType, width: u32, bits: u128) -> Option<Value> {
    let SemanticType::Primitive(ty) = ty else { return None; };
    if bits > width_mask(width)? { return None; }
    if *ty == P::Bool { return (width == 1).then_some(Value::Bool(Condition::Constant(bits != 0))); }
    let domain = IntegerType::from_primitive(*ty)?;
    let as_int = BigInt::from(bits);
    let value = if domain.low() < &BigInt::ZERO && bits & (1_u128 << (width - 1)) != 0 {
        as_int - (BigInt::from(1) << width)
    } else { as_int };
    (&value >= domain.low() && &value <= domain.high()).then_some(Value::Integer(Term::constant(value)))
}

pub(super) fn bitcast_numeric(
    path: &PathCondition, input: &SemanticType, output: &SemanticType, value: &Value,
) -> Option<Value> {
    let (SemanticType::Primitive(source), SemanticType::Primitive(destination)) = (input, output)
        else { return None; };
    if bits(*source)? != bits(*destination)? { return None; }
    value_from_bits(output, observed_bits(path, input, value)?)
}

pub(super) fn trunc_integer(value: f64) -> BigInt {
    let bits = value.to_bits();
    let exponent = ((bits >> 52) & 0x7ff) as i32;
    if exponent < 1023 { return 0.into(); }
    let significand = (bits & 0x000f_ffff_ffff_ffff) | (1_u64 << 52);
    let shift = exponent - 1023 - 52;
    let magnitude = if shift >= 0 {
        BigInt::from(significand) << shift as usize
    } else {
        BigInt::from(significand >> (-shift as u32))
    };
    if bits >> 63 == 0 { magnitude } else { -magnitude }
}

/// Same-width integer reinterpretation preserves the input identity on
/// at most two signedness bands. No scalar enumeration, no lossy cast.
pub(super) fn bitcast_partition(
    path: &PathCondition, input: &SemanticType, output: &SemanticType, value: &Value,
) -> Option<Vec<(PathCondition, Value)>> {
    let (SemanticType::Primitive(source), SemanticType::Primitive(target)) = (input, output)
        else { return None; };
    if source == target {
        // Canonical Prepare already validates the primitive signature, and
        // same-type bitcasts preserve IEEE signed zero exactly.
        if bits(*source).is_some() || *source == P::Bool {
            return Some(vec![(path.clone(), value.clone())]);
        }
        return None;
    }
    if let Some(concrete) = bitcast_numeric(path, input, output, value) {
        return Some(vec![(path.clone(), concrete)]);
    }
    if let (Some(source_type), Some(target_type)) =
        (IntegerType::from_primitive(*source), IntegerType::from_primitive(*target))
    {
        if bits(*source)? != bits(*target)? { return None; }
        let limits = super::pure::integer_bounds(path, value)?;
        if limits.low.as_ref()? < source_type.low() || limits.high.as_ref()? > source_type.high() {
            return None;
        }
        let result = super::PureOp::IntTrunc(target_type).transfer(path, std::slice::from_ref(value))?;
        return result.arithmetic_violation.is_empty().then_some(result.values);
    }
    if let (Some(order), Some(_), Value::FloatIntegerProjection(observation)) =
        (float_order(*target), IntegerType::from_primitive(*source), value)
    {
        let width = bits(*source)?;
        if bits(*target)? == width {
            if let Some(original) = observation.recover_float_bits(order, width) {
                return Some(vec![(path.clone(), original)]);
            }
        }
    }
    if let (Some(order), Some(integer)) = (float_order(*source), IntegerType::from_primitive(*target)) {
        let width = bits(*source)?;
        if bits(*target)? != width { return None; }
        if let Value::FloatProjection(image) = value {
            if image.order() != order { return None; }
            return super::FloatIntegerProjection::bitcast_projected(path, image, &integer, width);
        }
        let (observed, rank) = FiniteOrder::rank_expression(value)?;
        if observed != order { return None; }
        let sign = BigInt::from(1) << (width - 1);
        let sign_value = Value::Integer(Term::constant(sign.clone()));
        let negative = super::pure::integer_comparison(path, &rank, &sign_value, Relation::Lt)?;
        let rank = super::pure::as_difference(&rank)?;
        let top = if integer.low() < &BigInt::ZERO { BigInt::from(-1) } else { (&sign << 1_u32) - 1_u8 };
        let mut rows = Vec::new();
        for lane in path.refine(&negative, true) {
            let bits = super::pure::difference_value(&lane, &rank.negate().translate(top.clone()));
            rows.push((lane, bits));
        }
        for lane in path.refine(&negative, false) {
            let bits = super::pure::difference_value(&lane, &rank.translate(-&sign));
            rows.push((lane, bits));
        }
        return Some(rows);
    }
    if let (Some(source_type), Some(order)) = (IntegerType::from_primitive(*source), float_order(*target)) {
        let width = bits(*target)?;
        if bits(*source)? != width { return None; }
        let limits = super::pure::integer_bounds(path, value)?;
        if limits.low.as_ref()? < source_type.low() || limits.high.as_ref()? > source_type.high() {
            return None;
        }
        let unsigned = IntegerType::from_primitive(match order { FiniteOrder::F32 => P::U32, FiniteOrder::F64 => P::U64,
            FiniteOrder::Char => return None })?;
        let raw = super::PureOp::IntTrunc(unsigned).transfer(path, std::slice::from_ref(value))?;
        if !raw.arithmetic_violation.is_empty() { return None; }
        let sign = BigInt::from(1) << (width - 1);
        let mask = (&sign << 1_u32) - 1_u8;
        let (minimum, maximum) = order.domain();
        let mut rows = Vec::new();
        for (lane, value) in raw.values {
            let repr = super::pure::as_difference(&value)?;
            let negative = Condition::Compare(repr.translate(-&sign), Relation::Ge);
            for (signed, rank) in [(false, repr.translate(sign.clone())), (true, repr.negate().translate(mask.clone()))] {
                for region in lane.refine(&negative, signed) {
                    let bounds = region.integers().difference_bounds(&rank);
                    if bounds.low? < BigInt::from(minimum) || bounds.high? > BigInt::from(maximum) {
                        return None; // Some raw bits are nonfinite; no output is fabricated or silently erased.
                    }
                    let float = order.from_rank_difference(&region, &rank)?;
                    rows.push((region, float));
                }
            }
        }
        return Some(rows);
    }
    if *source == P::Char && matches!(target, P::U32 | P::I32) {
        let (order, rank) = FiniteOrder::observe(value)?;
        if order != FiniteOrder::Char { return None; }
        let later = Condition::Compare(Difference::new(rank.clone(), Term::constant(0xd800)), Relation::Ge);
        let mut rows = Vec::new();
        for (past, offset) in [(false, 0), (true, 0x800)] {
            rows.extend(path.refine(&later, past).into_iter().map(|lane|
                (lane, Value::Integer(rank.translate(offset)))));
        }
        return Some(rows);
    }
    if *target == P::Char && matches!(source, P::U32 | P::I32) {
        let code = super::pure::as_difference(value)?;
        let bound = |limit: i32, relation| Condition::Compare(code.translate(-limit), relation);
        let valid = Condition::Or(
            Box::new(Condition::And(
                Box::new(bound(0, Relation::Ge)), Box::new(bound(0xd7ff, Relation::Le)),
            )),
            Box::new(Condition::And(
                Box::new(bound(0xe000, Relation::Ge)), Box::new(bound(0x10_ffff, Relation::Le)),
            )),
        );
        if path.fact(&valid) != ConditionFact::AlwaysTrue {
            return None; // The conversion may observe a surrogate or non-code point.
        }
        let later = bound(0xe000, Relation::Ge);
        let mut rows = Vec::new();
        for (past, offset) in [(false, 0), (true, -0x800)] {
            for lane in path.refine(&later, past) {
                let Value::Integer(rank) = super::pure::difference_value(&lane, &code.translate(offset))
                    else { return None; };
                rows.push((lane, Value::OrderedScalar { order: FiniteOrder::Char, rank }));
            }
        }
        return Some(rows);
    }
    None
}

fn float_order(primitive: P) -> Option<FiniteOrder> {
    match primitive { P::F32 => Some(FiniteOrder::F32), P::F64 => Some(FiniteOrder::F64), _ => None }
}

pub(super) fn transfer(
    operation: CoreOperationId, path: &PathCondition, output: &SemanticType, value: &Value,
) -> Option<Value> {
    if let Some(result) = transfer_singleton(operation, path, output, value) {
        return Some(result);
    }
    use CoreOperationId::*;
    let SemanticType::Primitive(primitive) = output else { return None; };
    if matches!(operation, UintToFloat | SintToFloat) {
        if let Some(image) = super::IntegerFloat::new(float_order(*primitive)?, path, value) {
            return Some(Value::IntegerFloat(image));
        }
    }
    if let Value::IntegerFloat(image) = value {
        let integer = image.integer();
        return match operation {
            FloatToSintTrunc | FloatToUintTrunc => {
                let target = IntegerType::from_primitive(*primitive)?;
                let bounds = super::pure::integer_bounds(path, integer)?;
                (&bounds.low? >= target.low() && &bounds.high? <= target.high()).then(|| integer.clone())
            }
            FloatTrunc | FloatExtend => Some(Value::IntegerFloat(image.into_format(float_order(*primitive)?, path)?)),
            FloatFloor | FloatCeil | FloatRoundNearest
                if float_order(*primitive)? == image.order() => Some(value.clone()),
            _ => None,
        };
    }
    if matches!(operation, FloatToSintTrunc | FloatToUintTrunc) {
        let target = IntegerType::from_primitive(*primitive)?;
        if let Some(image) = super::FloatIntegerProjection::new(path, value, &target) {
            return Some(Value::FloatIntegerProjection(image));
        }
    }
    if let Value::RoundedIntegerFloat(image) = value {
        return match operation {
            FloatTrunc | FloatExtend => Some(Value::RoundedIntegerFloat(image.into_format(float_order(*primitive)?, path)?)),
            FloatFloor | FloatCeil | FloatRoundNearest
                if float_order(*primitive)? == image.order() => Some(value.clone()),
            _ => None,
        };
    }
    if let Value::FloatProjection(image) = value {
        match operation {
            FloatTrunc if *primitive == P::F32 => {
                if let Some(original) = image.restored_f32(path) { return Some(original); }
            }
            FloatExtend if *primitive == P::F64 => {
                if let Some(widened) = image.widen_f32_image() { return Some(Value::FloatProjection(widened)); }
            }
            _ => (),
        }
    }
    if matches!(operation, FloatTrunc | FloatExtend | FloatFloor | FloatCeil | FloatRoundNearest) {
        if let Some(image) = super::FloatProjection::new(path, value, operation, float_order(*primitive)?) {
            return Some(Value::FloatProjection(image));
        }
    }
    // For monotonically ordered IEEE and integer conversions, identical
    // *representations* at the endpoints certify every value in between.
    // The exact transfer still owns poison/range checks; this does not
    // round, sample, or replace the input domain.
    let endpoints = match operation {
        UintToFloat | SintToFloat => {
            let bounds = super::pure::integer_bounds(path, value)?;
            (Value::Integer(Term::constant(bounds.low?)), Value::Integer(Term::constant(bounds.high?)))
        }
        FloatToSintTrunc | FloatToUintTrunc | FloatTrunc | FloatExtend
        | FloatFloor | FloatCeil | FloatRoundNearest => {
            let (order, rank) = FiniteOrder::rank_expression(value)?;
            if !matches!(order, FiniteOrder::F32 | FiniteOrder::F64) { return None; }
            let bounds = super::pure::integer_bounds(path, &rank)?;
            (order.value_at(u64::try_from(bounds.low?).ok()?)?,
             order.value_at(u64::try_from(bounds.high?).ok()?)?)
        }
        _ => return None,
    };
    let first = transfer_singleton(operation, path, output, &endpoints.0)?;
    let last = transfer_singleton(operation, path, output, &endpoints.1)?;
    if path.same_observed_value(&first, &last) { return Some(first); }
    if matches!(operation, UintToFloat | SintToFloat) {
        return Some(Value::RoundedIntegerFloat(super::RoundedIntegerFloat::new(float_order(*primitive)?, path, value)?));
    }
    None
}

fn transfer_singleton(
    operation: CoreOperationId, path: &PathCondition, output: &SemanticType, value: &Value,
) -> Option<Value> {
    use CoreOperationId::*;
    let SemanticType::Primitive(output_primitive) = output else { return None; };
    match operation {
        UintToFloat | SintToFloat => {
            let integer = super::pure::exact_integer_value(path, value)?;
            match operation {
                UintToFloat => { u128::try_from(&integer).ok()?; }
                SintToFloat => { i128::try_from(&integer).ok()?; }
                _ => unreachable!("integer-to-float operation"),
            }
            super::integer_float::float_from_integer(float_order(*output_primitive)?, &integer)
        }
        FloatToSintTrunc | FloatToUintTrunc => {
            let (number, _) = exact_float(path, value)?;
            let result = trunc_integer(number);
            let ty = IntegerType::from_primitive(*output_primitive)?;
            if &result < ty.low() || &result > ty.high() { return None; }
            Some(Value::Integer(Term::constant(result)))
        }
        FloatTrunc | FloatExtend => finite_float_operation(operation, float_order(*output_primitive)?,
            &exact_scalar(path, value)?),
        FloatFloor | FloatCeil | FloatRoundNearest => {
            if let Some(value) = exact_scalar(path, value) {
                return finite_float_operation(operation, float_order(*output_primitive)?, &value);
            }
            // All IEEE values beyond the exact fractional range are
            // already integers. This preserves the true symbolic operand.
            let (positive, negative) = match output_primitive {
                P::F32 => (Value::Float32((8_388_608.0f32).to_bits()), Value::Float32((-8_388_608.0f32).to_bits())),
                P::F64 => (Value::Float64((4_503_599_627_370_496.0f64).to_bits()),
                    Value::Float64((-4_503_599_627_370_496.0f64).to_bits())),
                _ => return None,
            };
            let integral = Condition::Or(
                Box::new(FiniteOrder::compare(path, value, &positive, Relation::Ge)?),
                Box::new(FiniteOrder::compare(path, value, &negative, Relation::Le)?),
            );
            (path.fact(&integral) == ConditionFact::AlwaysTrue).then(|| value.clone())
        }
        _ => None,
    }
}

/// The mechanical point operation shared by concrete and transformed ranks.
pub(super) fn finite_float_operation(operation: CoreOperationId, result: FiniteOrder,
                                     input: &Value) -> Option<Value>
{
    use CoreOperationId::*;
    let input = match *input {
        Value::Float32(bits) => f64::from(f32::from_bits(bits)),
        Value::Float64(bits) => f64::from_bits(bits),
        _ => return None,
    };
    let number = match operation {
        FloatTrunc | FloatExtend => input,
        FloatFloor => input.floor(),
        FloatCeil => input.ceil(),
        FloatRoundNearest => input.round_ties_even(),
        _ => return None,
    };
    match result {
        FiniteOrder::F32 => {
            let result = number as f32;
            result.is_finite().then(|| Value::Float32(result.to_bits()))
        }
        FiniteOrder::F64 => number.is_finite().then(|| Value::Float64(number.to_bits())),
        FiniteOrder::Char => None,
    }
}


/// Exact Float translation while both operands land on the same
/// representable spacing lattice. The constant must be an exact
/// integer multiple of the lattice step; no rounded tie is classified
/// by inspecting two numerical sample points.
fn finite_rank_translation(
    path: &PathCondition, operation: BinaryOperator, left: &Value, right: &Value,
    exact_left: &Option<Value>, exact_right: &Option<Value>,
) -> Option<Value> {
    let (input, constant, subtract) = match operation {
        BinaryOperator::Add => exact_right.as_ref().map(|constant| (left, constant, false))
            .or_else(|| exact_left.as_ref().map(|constant| (right, constant, false)))?,
        BinaryOperator::Subtract => (left, exact_right.as_ref()?, true),
        _ => return None,
    };
    let (order, rank) = FiniteOrder::rank_expression(input)?;
    let parts = |value: &Value| match value {
        Value::Float32(bits) => Some((u64::from(*bits), 23_u32, 8_u32, 127_i32)),
        Value::Float64(bits) => Some((*bits, 52_u32, 11_u32, 1023_i32)),
        _ => None,
    };
    let band = |value: &Value| {
        let (bits, precision, width, bias) = parts(value)?;
        let exponent = (bits >> precision) & ((1_u64 << width) - 1);
        let sign = bits >> (precision + width);
        Some((sign, exponent, exponent.max(1) as i32 - bias - precision as i32))
    };
    let bounds = super::pure::integer_bounds(path, &rank)?;
    let (first, last) = (bounds.low?, bounds.high?);
    let point = |rank: &BigInt| order.value_at(u64::try_from(rank).ok()?);
    let spacing = band(&point(&first)?)?;
    if band(&point(&last)?)? != spacing { return None; }
    let (bits, precision, _width, _bias) = parts(constant)?;
    let (sign, exponent, exponent_offset) = band(constant)?;
    let mantissa = bits & ((1_u64 << precision) - 1);
    let coefficient = if exponent == 0 { mantissa } else { mantissa | (1_u64 << precision) };
    let shift = exponent_offset - spacing.2;
    let mut units = BigInt::from(coefficient);
    if shift >= 0 {
        units <<= shift as usize;
    } else {
        let denominator = BigInt::from(1_u8) << (-shift) as usize;
        if &units % &denominator != BigInt::ZERO { return None; }
        units /= denominator;
    }
    if (sign != 0) ^ subtract { units = -units; }
    let translated_first = &first + &units;
    let translated_last = &last + &units;
    if units != BigInt::ZERO && translated_last == BigInt::from(order.negative_zero_rank()?) {
        // An exact cancellation is +0 under nearest-even, not the
        // sign of the negative rank band being displaced.
        return None;
    }
    if band(&point(&translated_first)?)? != spacing || band(&point(&translated_last)?)? != spacing {
        return None;
    }
    order.from_rank_difference(path, &super::pure::as_difference(&rank)?.translate(units))
}

/// Exact path partitions for identities whose result depends on the
/// representation of zero, not only its numeric equality.
pub(super) fn finite_float_partition(
    path: &PathCondition, operation: BinaryOperator, left: &Value, right: &Value,
) -> Option<super::PurePartition> {
    use BinaryOperator::{Add, Multiply, Subtract};
    let order = FiniteOrder::of(left)?;
    if FiniteOrder::of(right)? != order || order == FiniteOrder::Char { return None; }
    let zero = |negative| match order {
        FiniteOrder::F32 => Some(Value::Float32(if negative { 1_u32 << 31 } else { 0 })),
        FiniteOrder::F64 => Some(Value::Float64(if negative { 1_u64 << 63 } else { 0 })),
        FiniteOrder::Char => None,
    };
    let exact_left = exact_scalar(path, left);
    let exact_right = exact_scalar(path, right);
    let exact_zero = |value: &Option<Value>| match value.as_ref()? {
        Value::Float32(0) | Value::Float64(0) => Some(false),
        Value::Float32(0x8000_0000) | Value::Float64(0x8000_0000_0000_0000) => Some(true),
        _ => None,
    };
    let reflected;
    let zero_to_positive = match operation {
        Add if exact_zero(&exact_left) == Some(false) => Some(right),
        Add if exact_zero(&exact_right) == Some(false) => Some(left),
        Subtract if exact_zero(&exact_right) == Some(true) => Some(left),
        // +0 - x is +0 + (-x). Normalize the reflected -0 just as
        // for addition; a plain sign flip would make +0 - +0 negative.
        Subtract if exact_zero(&exact_left) == Some(false) => {
            reflected = FiniteOrder::reflect(path, right)?;
            Some(&reflected)
        }
        _ => None,
    };
    let partition = |values| Some(super::PurePartition { values, arithmetic_violation: vec![] });
    if let Some(input) = zero_to_positive {
        let negative_zero = FiniteOrder::same_representation(path, input, &zero(true)?)?;
        let mut values: Vec<_> = path.refine(&negative_zero, true).into_iter()
            .map(|row| Some((row, zero(false)?))).collect::<Option<_>>()?;
        values.extend(path.refine(&negative_zero, false).into_iter().map(|row| (row, input.clone())));
        return partition(values);
    }
    if operation == Multiply {
        let operand = exact_zero(&exact_left).map(|sign| (sign, right))
            .or_else(|| exact_zero(&exact_right).map(|sign| (sign, left)));
        if let Some((negative_factor, input)) = operand {
            let negative = Condition::Or(
                Box::new(FiniteOrder::compare(path, input, &zero(false)?, Relation::Lt)?),
                Box::new(FiniteOrder::same_representation(path, input, &zero(true)?)?),
            );
            let mut values = Vec::new();
            for negative_input in [false, true] {
                let output = zero(negative_input ^ negative_factor)?;
                values.extend(path.refine(&negative, negative_input).into_iter()
                    .map(|row| (row, output.clone())));
            }
            return partition(values);
        }
    }
    partition(vec![(path.clone(), finite_float_binary_at(path, operation, left, right, order, exact_left, exact_right)?)])
}

/// Mechanical finite IEEE arithmetic. Constants use their actual width;
/// identities are only applied when they preserve representation, not
/// just numeric equality. Undefined/nonfinite results are never values.
pub(super) fn finite_float_binary(path: &PathCondition, operation: BinaryOperator,
                                  left: &Value, right: &Value) -> Option<Value>
{
    let order = FiniteOrder::of(left)?;
    if FiniteOrder::of(right)? != order || order == FiniteOrder::Char { return None; }
    finite_float_binary_at(path, operation, left, right, order, exact_scalar(path, left), exact_scalar(path, right))
}

fn constant_float_scale(
    path: &PathCondition, input: &Value, factor: &Value, operation: BinaryOperator,
) -> Option<super::FloatProjection> {
    let scale = |input, factor| super::FloatProjection::scale_down(path, input, factor, operation)
        .or_else(|| super::FloatProjection::scale_up(path, input, factor, operation))
        .or_else(|| super::FloatProjection::positive_rounded_scale(path, input, factor, operation));
    let negative = match factor {
        Value::Float32(bits) => f32::from_bits(*bits) < 0.0,
        Value::Float64(bits) => f64::from_bits(*bits) < 0.0,
        _ => return None,
    };
    if negative {
        // Reflect both actual operands; this is valid also at signed
        // zero. Never replace division by a rounded reciprocal.
        scale(&FiniteOrder::reflect(path, input)?, &FiniteOrder::reflect(path, factor)?)
    } else {
        scale(input, factor)
    }
}

fn finite_float_binary_at(path: &PathCondition, operation: BinaryOperator,
                          left: &Value, right: &Value, order: FiniteOrder,
                          exact_l: Option<Value>, exact_r: Option<Value>) -> Option<Value>
{
    use BinaryOperator::*;
    use Relation::Ne;
    macro_rules! evaluate_at_width {
        ($l:expr, $r:expr, $kind:ident) => {{
            let value = match operation {
                Add => $l + $r, Subtract => $l - $r, Multiply => $l * $r,
                Divide => $l / $r, Remainder => $l % $r, _ => return None,
            };
            value.is_finite().then(|| Value::$kind(value.to_bits()))
        }};
    }
    match (&exact_l, &exact_r) {
        (Some(Value::Float32(l)), Some(Value::Float32(r))) =>
            return evaluate_at_width!(f32::from_bits(*l), f32::from_bits(*r), Float32),
        (Some(Value::Float64(l)), Some(Value::Float64(r))) =>
            return evaluate_at_width!(f64::from_bits(*l), f64::from_bits(*r), Float64),
        _ => (),
    }
    let number = |value: f64| match order {
        FiniteOrder::F32 => Value::Float32((value as f32).to_bits()),
        FiniteOrder::F64 => Value::Float64(value.to_bits()),
        FiniteOrder::Char => unreachable!("float operation checked above"),
    };
    let is_bits = |value: &Option<Value>, constant: f64| match (value, number(constant)) {
        (Some(Value::Float32(a)), Value::Float32(b)) => *a == b,
        (Some(Value::Float64(a)), Value::Float64(b)) => *a == b,
        _ => false,
    };
    match operation {
        Add if is_bits(&exact_l, -0.0) => return Some(right.clone()),
        Add if is_bits(&exact_r, -0.0) => return Some(left.clone()),
        Subtract if is_bits(&exact_r, 0.0) => return Some(left.clone()),
        Subtract if is_bits(&exact_l, -0.0) => return FiniteOrder::reflect(path, right),
        Multiply if is_bits(&exact_l, 1.0) => return Some(right.clone()),
        Multiply | Divide if is_bits(&exact_r, 1.0) => return Some(left.clone()),
        Multiply if is_bits(&exact_l, -1.0) => return FiniteOrder::reflect(path, right),
        Multiply | Divide if is_bits(&exact_r, -1.0) => return FiniteOrder::reflect(path, left),
        _ => (),
    }
    if let Some(translated) = finite_rank_translation(path, operation, left, right, &exact_l, &exact_r) {
        return Some(translated);
    }
    if matches!(operation, Add | Subtract) {
        let image = exact_r.as_ref().and_then(|constant|
            super::FloatProjection::rounded_translation(path, left, constant, operation))
            .or_else(|| {
                let constant = exact_l.as_ref()?;
                // c - x is c + (-x), not -(x - c): only the former
                // retains positive zero on exact cancellation.
                let reflected;
                let operand = if operation == Subtract {
                    reflected = FiniteOrder::reflect(path, right)?;
                    &reflected
                } else { right };
                super::FloatProjection::rounded_translation(path, operand, constant, Add)
            });
        if let Some(image) = image { return Some(Value::FloatProjection(image)); }
    }
    if matches!(operation, Multiply | Divide) {
        if let Some(factor) = exact_r.as_ref() {
            if let Some(image) = constant_float_scale(path, left, factor, operation) {
                return Some(Value::FloatProjection(image));
            }
        }
        if operation == Multiply {
            if let Some(factor) = exact_l.as_ref() {
                if let Some(image) = constant_float_scale(path, right, factor, operation) {
                    return Some(Value::FloatProjection(image));
                }
            }
        }
    }
    if let Some(exact) = super::integer_float::exact_image_arithmetic(path, operation, order,
        left, right, exact_l.as_ref(), exact_r.as_ref()) { return Some(exact); }
    if !matches!(operation, Subtract | Divide | Remainder) { return None; }
    let same = FiniteOrder::same_representation(path, left, right)?;
    if path.fact(&same) != ConditionFact::AlwaysTrue { return None; }
    if operation == Subtract { return Some(number(0.0)); }
    let nonzero = FiniteOrder::compare(path, left, &number(0.0), Ne)?;
    if path.fact(&nonzero) != ConditionFact::AlwaysTrue { return None; }
    if operation == Divide { return Some(number(1.0)); }
    let negative = FiniteOrder::compare(path, left, &number(0.0), Relation::Lt)?;
    match path.fact(&negative) {
        ConditionFact::AlwaysTrue => Some(number(-0.0)),
        ConditionFact::AlwaysFalse => Some(number(0.0)),
        ConditionFact::BothPossible => None,
    }
}
