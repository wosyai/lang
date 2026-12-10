//! Mechanical scalar conversions, after Prepare has selected the primitive.
//! A runtime poison or out-of-domain result is never turned into a value.

use super::{Condition, ConditionFact, Difference, FiniteOrder, IntegerType, PathCondition, Relation, Term, Value};
use super::super::{CoreOperationId, SemanticPrimitive as P, SemanticType};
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

fn exact_scalar(path: &PathCondition, value: &Value) -> Option<Value> {
    let (order, term) = FiniteOrder::observe(value)?;
    let bounds = path.integers().bounds(&term);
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

pub(super) fn bitcast_numeric(
    path: &PathCondition, input: &SemanticType, output: &SemanticType, value: &Value,
) -> Option<Value> {
    let (SemanticType::Primitive(source), SemanticType::Primitive(destination)) = (input, output)
        else { return None; };
    let width = bits(*source)?;
    if bits(*destination)? != width { return None; }
    let modulus = BigInt::from(1) << width;
    let repr = if let Some(ty) = IntegerType::from_primitive(*source) {
        let integer = super::pure::exact_integer_value(path, value)?;
        if &integer < ty.low() || &integer > ty.high() { return None; }
        if integer < 0.into() { integer + &modulus } else { integer }
    } else {
        match (*source, exact_scalar(path, value)?) {
            (P::F32, Value::Float32(bits)) => bits.into(),
            (P::F64, Value::Float64(bits)) => bits.into(),
            (P::Char, Value::Char(ch)) => u32::from(ch).into(),
            _ => return None,
        }
    };
    if let Some(ty) = IntegerType::from_primitive(*destination) {
        let integer = if &repr > ty.high() { repr - modulus } else { repr };
        return Some(Value::Integer(Term::constant(integer)));
    }
    match destination {
        P::F32 => {
            let raw = u32::try_from(repr).ok()?;
            f32::from_bits(raw).is_finite().then_some(Value::Float32(raw))
        }
        P::F64 => {
            let raw = u64::try_from(repr).ok()?;
            f64::from_bits(raw).is_finite().then_some(Value::Float64(raw))
        }
        P::Char => Some(Value::Char(char::from_u32(u32::try_from(repr).ok()?)?)),
        _ => None,
    }
}

fn trunc_integer(value: f64) -> BigInt {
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
    if let (Some(order), Some(integer)) = (float_order(*source), IntegerType::from_primitive(*target)) {
        let width = bits(*source)?;
        if bits(*target)? != width { return None; }
        let (observed, rank) = FiniteOrder::observe(value)?;
        if observed != order { return None; }
        let sign = BigInt::from(1) << (width - 1);
        let negative = Condition::Compare(Difference::new(rank.clone(), Term::constant(sign.clone())), Relation::Lt);
        let top = if integer.low() < &BigInt::ZERO { BigInt::from(-1) } else { (&sign << 1_u32) - 1_u8 };
        let mut rows = Vec::new();
        for lane in path.refine(&negative, true) {
            let bits = Difference::new(Term::constant(top.clone()), rank.clone());
            let bits = super::pure::difference_value(&lane, &bits);
            rows.push((lane, bits));
        }
        rows.extend(path.refine(&negative, false).into_iter().map(|lane|
            (lane, Value::Integer(rank.translate(-&sign)))));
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
                    let Value::Integer(rank) = super::pure::difference_value(&region, &rank) else { return None; };
                    rows.push((region, Value::OrderedScalar { order, rank }));
                }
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
    operation: CoreOperationId, path: &PathCondition, input: &SemanticType, output: &SemanticType, value: &Value,
) -> Option<Value> {
    use CoreOperationId::*;
    let SemanticType::Primitive(output_primitive) = output else { return None; };
    match operation {
        UintToFloat | SintToFloat => {
            let integer = super::pure::exact_integer_value(path, value)?;
            Some(match (operation, output_primitive) {
                (UintToFloat, P::F32) => {
                    let number = u128::try_from(integer).ok()? as f32;
                    if !number.is_finite() { return None; }
                    Value::Float32(number.to_bits())
                }
                (SintToFloat, P::F32) => Value::Float32((i128::try_from(integer).ok()? as f32).to_bits()),
                (UintToFloat, P::F64) => Value::Float64((u128::try_from(integer).ok()? as f64).to_bits()),
                (SintToFloat, P::F64) => Value::Float64((i128::try_from(integer).ok()? as f64).to_bits()),
                _ => return None,
            })
        }
        FloatToSintTrunc | FloatToUintTrunc => {
            let (number, _) = exact_float(path, value)?;
            let result = trunc_integer(number);
            let ty = IntegerType::from_primitive(*output_primitive)?;
            if &result < ty.low() || &result > ty.high() { return None; }
            Some(Value::Integer(Term::constant(result)))
        }
        FloatTrunc | FloatExtend => {
            let (number, _) = exact_float(path, value)?;
            match output_primitive {
                P::F32 => {
                    let narrowed = number as f32;
                    narrowed.is_finite().then_some(Value::Float32(narrowed.to_bits()))
                }
                P::F64 => Some(Value::Float64(number.to_bits())),
                _ => None,
            }
        }
        FloatFloor | FloatCeil | FloatRoundNearest => {
            if let Some((number, single)) = exact_float(path, value) {
                let rounded = match operation {
                    FloatFloor => number.floor(), FloatCeil => number.ceil(), _ => number.round_ties_even(),
                };
                return Some(if single { Value::Float32((rounded as f32).to_bits()) }
                    else { Value::Float64(rounded.to_bits()) });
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
                Box::new(FiniteOrder::compare(value, &positive, Relation::Ge)?),
                Box::new(FiniteOrder::compare(value, &negative, Relation::Le)?),
            );
            (path.fact(&integral) == ConditionFact::AlwaysTrue).then(|| value.clone())
        }
        _ => None,
    }
}
