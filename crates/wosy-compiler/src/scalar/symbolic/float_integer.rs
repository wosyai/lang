//! Truncation to a typed integer over a finite float rank or an exact
//! rounded integer image. The resulting value keeps its original input axis.

use super::{Condition, FiniteOrder, IntegerBounds, IntegerType, PathCondition, Relation, Term, Value};
use super::scalar_order::{compare_monotone_cuts, first_monotone_cut, monotone_comparison, reverse_relation};
use num_bigint::BigInt;
use std::sync::Arc;

#[derive(Clone, Debug)]
enum Source {
    Ranked { order: FiniteOrder, rank: Arc<Value> },
    Rounded(super::RoundedIntegerFloat),
    Projected(super::FloatProjection),
    Bits {
        image: super::FloatProjection,
        coordinate: Arc<Value>,
        width: u32,
        negative: bool,
        signed: bool,
    },
}

#[derive(Clone, Debug)]
pub struct FloatIntegerProjection { source: Source }

impl FloatIntegerProjection {
    pub(super) fn new(path: &PathCondition, value: &Value, target: &IntegerType) -> Option<Self> {
        let source = match value {
            Value::RoundedIntegerFloat(image) => Source::Rounded(image.clone()),
            Value::FloatProjection(image) => Source::Projected(image.clone()),
            _ => {
                let (order, rank) = FiniteOrder::rank_expression(value)?;
                if order == FiniteOrder::Char { return None; }
                Source::Ranked { order, rank: Arc::new(rank) }
            }
        };
        let image = Self { source };
        let bounds = image.bounds(path)?;
        (&bounds.low? >= target.low() && &bounds.high? <= target.high()).then_some(image)
    }

    /// Project actual bits from the retained rank function. Negative
    /// encodings run in the opposite direction, so reflect the original
    /// coordinate only on its negative-sign lane. Sparse recipes remain
    /// sparse and authorize comparison without claiming dense bit ranges.
    pub(super) fn bitcast_projected(
        path: &PathCondition, image: &super::FloatProjection, target: &IntegerType, width: u32,
    ) -> Option<Vec<(PathCondition, Value)>> {
        if !matches!((image.order(), width), (FiniteOrder::F32, 32) | (FiniteOrder::F64, 64)) {
            return None;
        }
        if image.needs_rank_strides() {
            let term = super::pure::as_difference(image.coordinate())?;
            let modulus = BigInt::from(1_u8) << width;
            let mask = &modulus - 1_u8;
            let sign = image.order().negative_zero_rank()?.checked_add(1)?;
            let mut rows = Vec::new();
            for band in image.dyadic_rank_strides(path)? {
                let lower = Condition::Compare(term.translate(-BigInt::from(band.source_first)), Relation::Ge);
                let upper = Condition::Compare(term.translate(-BigInt::from(band.source_last)), Relation::Le);
                let bounded = Condition::And(Box::new(lower), Box::new(upper));
                let negative = band.last < sign;
                if !negative && band.first < sign { return None; }
                let scale = BigInt::from(band.stride);
                let origin = BigInt::from(band.first) - &scale * band.source_first;
                let (scale, bias) = if negative {
                    let signed_shift = if target.low() < &BigInt::ZERO { modulus.clone() } else { BigInt::ZERO };
                    (-scale, &mask - origin - signed_shift)
                } else { (scale, origin - sign) };
                let value = if band.source_first == band.source_last {
                    Value::Integer(Term::constant(&scale * band.source_first + bias))
                } else {
                    Value::ScaledInteger(super::ScaledInteger { term: term.clone(), scale, bias })
                };
                for lane in path.refine(&bounded, true) { rows.push((lane, value.clone())); }
            }
            return Some(rows);
        }
        let negative = image.below_output_rank(path, image.order().negative_zero_rank()? + 1)?;
        let mut rows = Vec::new();
        for sign in [false, true] {
            for lane in path.refine(&negative, sign) {
                let coordinate = if sign { super::pure::reflected_integer_relation(&lane, image.coordinate())? }
                    else { image.coordinate().clone() };
                let image = Self { source: Source::Bits { image: image.clone(), coordinate: Arc::new(coordinate),
                    width, negative: sign, signed: target.low() < &BigInt::ZERO } };
                let bounds = image.bounds(&lane)?;
                if &bounds.low? < target.low() || &bounds.high? > target.high() { return None; }
                rows.push((lane, Value::FloatIntegerProjection(image)));
            }
        }
        Some(rows)
    }

    pub(super) fn recover_float_bits(&self, order: FiniteOrder, width: u32) -> Option<Value> {
        let Source::Bits { image, width: original_width, .. } = &self.source else { return None; };
        (*original_width == width && image.order() == order)
            .then(|| Value::FloatProjection(image.clone()))
    }

    pub(super) fn bit_interval(&self, path: &PathCondition) -> Option<IntegerBounds> {
        matches!(&self.source, Source::Bits { image, .. } if image.has_contiguous_result_ranks())
            .then(|| self.bounds(path)).flatten()
    }

    /// Actual F32 values embedded in the F64 representation remain
    /// sparse even when the F32 values were a complete rank interval.
    pub(super) fn embedded_bit_strides(&self, path: &PathCondition)
        -> Option<Vec<(BigInt, BigInt, BigInt)>>
    {
        let Source::Bits { image, width: 64, signed, .. } = &self.source else { return None; };
        if !image.is_widening() { return None; }
        let ranks = image.widened_f32_bounds(path)?;
        let low = u64::try_from(ranks.low?).ok()?;
        let high = u64::try_from(ranks.high?).ok()?;
        let bits = |rank| {
            let Value::Float32(bits) = FiniteOrder::F32.value_at(rank)? else { return None; };
            let embedded = f64::from(f32::from_bits(bits)).to_bits();
            Some(if *signed { BigInt::from(embedded as i64) } else { BigInt::from(embedded) })
        };
        let mut output = Vec::new();
        for (part_first, part_last) in super::float_projection::significand_rank_bands(FiniteOrder::F32)? {
            let (first, last) = (part_first.max(low), part_last.min(high));
            if first > last { continue; }
            let mut start = bits(first)?;
            let mut end = bits(last)?;
            let step = if first == last { BigInt::from(1_u8) } else {
                let step = bits(first + 1)? - &start;
                let distance = &end - &start;
                if step == BigInt::ZERO || distance != &step * (last - first) { return None; }
                if step < BigInt::ZERO { -step } else { step }
            };
            if start > end { std::mem::swap(&mut start, &mut end); }
            output.push((start, end, step));
        }
        Some(output)
    }

    pub(super) fn sparse_rank_bands(&self, path: &PathCondition)
        -> Option<(FiniteOrder, Vec<super::float_projection::DyadicRankBand>)>
    {
        let Source::Projected(image) = &self.source else { return None; };
        Some((image.order(), image.dyadic_rank_strides(path)?))
    }

    pub(super) fn ranked_bounds(&self, path: &PathCondition) -> Option<(FiniteOrder, IntegerBounds)> {
        match &self.source {
            Source::Ranked { order, rank } => Some((*order, super::pure::integer_bounds(path, rank)?)),
            Source::Projected(image) => {
                // This shortcut describes a complete rank interval, not an
                // enclosure of a sparse subnormal expansion. Its monotone
                // comparison still uses the original projected function.
                if image.needs_rank_strides() { return None; }
                if let Some(bounds) = image.widened_f32_bounds(path) {
                    return Some((FiniteOrder::F32, bounds));
                }
                // Narrowing attains all ranks. Integral rounding only
                // omits fractions between the original lattice's exact
                // central integers, even if subsequently widened.
                if let Some((lattice, low, high)) = image.integral_round_lattice(path) {
                    return Some((lattice, IntegerBounds { low: Some(low.into()), high: Some(high.into()) }));
                }
                let (low, high) = image.rank_bounds(path)?;
                if low != high && !image.has_contiguous_result_ranks() { return None; }
                Some((image.order(), IntegerBounds { low: Some(low.into()), high: Some(high.into()) }))
            },
            _ => None,
        }
    }

    pub(super) fn rounded(&self) -> Option<&super::RoundedIntegerFloat> {
        match &self.source { Source::Rounded(image) => Some(image), _ => None }
    }

    fn coordinate(&self) -> &Value {
        match &self.source {
            Source::Ranked { rank, .. } => rank,
            Source::Rounded(image) => image.integer(),
            Source::Projected(image) => image.coordinate(),
            Source::Bits { coordinate, .. } => coordinate,
        }
    }

    fn same_map(&self, other: &Self) -> bool {
        match (&self.source, &other.source) {
            (Source::Ranked { order: a, .. }, Source::Ranked { order: b, .. }) => a == b,
            (Source::Rounded(a), Source::Rounded(b)) => a.same_rounding(b),
            (Source::Projected(a), Source::Projected(b)) => a.same_mapping(b),
            (Source::Bits { image: a, width: aw, negative: an, signed: asg, .. },
             Source::Bits { image: b, width: bw, negative: bn, signed: bsg, .. }) =>
                (aw, an, asg) == (bw, bn, bsg) && a.same_mapping(b),
            _ => false,
        }
    }

    fn at(&self, input: &BigInt) -> Option<BigInt> {
        let value = match &self.source {
            Source::Ranked { order, .. } => order.value_at(u64::try_from(input).ok()?)?,
            Source::Rounded(image) => image.at_lattice(input)?,
            Source::Projected(image) => image.observe_rank(input)?,
            Source::Bits { image, width, negative, signed, .. } => {
                let reflected;
                let coordinate = if *negative { reflected = -input; &reflected } else { input };
                let bits = match image.observe_rank(coordinate)? {
                    Value::Float32(bits) => u64::from(bits),
                    Value::Float64(bits) => bits,
                    _ => return None,
                };
                if ((bits >> (*width - 1)) != 0) != *negative { return None; }
                let raw = BigInt::from(bits);
                return Some(if *negative && *signed { raw - (BigInt::from(1_u8) << *width) } else { raw });
            },
        };
        integer(&value)
    }

    pub(super) fn bounds(&self, path: &PathCondition) -> Option<IntegerBounds> {
        let bounds = super::pure::integer_bounds(path, self.coordinate())?;
        Some(IntegerBounds { low: Some(self.at(&bounds.low?)?), high: Some(self.at(&bounds.high?)?) })
    }

    pub(super) fn compare(path: &PathCondition, left: &Value, right: &Value,
                          relation: Relation) -> Option<Condition> {
        if let (Value::FloatIntegerProjection(a), Value::FloatIntegerProjection(b)) = (left, right) {
            if a.same_map(b) {
                if super::pure::integer_comparison(path, a.coordinate(), b.coordinate(), Relation::Eq)
                    .is_some_and(|equal| path.fact(&equal) == super::ConditionFact::AlwaysTrue)
                {
                    return Some(Condition::Constant(matches!(relation, Relation::Eq | Relation::Le | Relation::Ge)));
                }
                if let Some(verdict) = monotone_comparison(path, a.coordinate(), b.coordinate(), relation) {
                    return Some(Condition::Constant(verdict));
                }
            }
        }
        let (image, other, relation) = match (left, right) {
            (Value::FloatIntegerProjection(_), Value::FloatIntegerProjection(_)) => {
                if let Some(exact) = super::pure::exact_integer_value(path, right) {
                    return Self::compare(path, left, &Value::Integer(Term::constant(exact)), relation);
                }
                if let Some(exact) = super::pure::exact_integer_value(path, left) {
                    return Self::compare(path, &Value::Integer(Term::constant(exact)), right, relation);
                }
                return compare_integer_enclosures(path, left, right, relation);
            }
            (Value::FloatIntegerProjection(image), other) => (image, other, relation),
            (other, Value::FloatIntegerProjection(image)) => (image, other, reverse_relation(relation)),
            _ => return None,
        };
        if let Some(target) = super::pure::exact_integer_value(path, other) {
            return compare_monotone_cuts(relation, |strict, relation| {
                let cut = first_monotone_cut(path, image.coordinate(), |value| {
                    let result = image.at(value)?;
                    Some(if strict { result > target } else { result >= target })
                })?;
                super::pure::integer_comparison(path, image.coordinate(), &Value::Integer(Term::constant(cut)), relation)
            });
        }
        if let Some(exact) = super::pure::exact_integer_value(path, &Value::FloatIntegerProjection(image.clone())) {
            return super::pure::integer_comparison(path, &Value::Integer(Term::constant(exact)), other, relation);
        }
        compare_integer_enclosures(path, &Value::FloatIntegerProjection(image.clone()), other, relation)
    }
}

fn compare_integer_enclosures(path: &PathCondition, left: &Value, right: &Value, relation: Relation)
    -> Option<Condition>
{
    let a = super::pure::integer_bounds(path, left)?;
    let b = super::pure::integer_bounds(path, right)?;
    IntegerBounds { low: a.low.zip(b.high).map(|(x, y)| x - y),
        high: a.high.zip(b.low).map(|(x, y)| x - y) }.decide_zero(relation).map(Condition::Constant)
}

pub(super) fn integer(value: &Value) -> Option<BigInt> {
    let value = match *value {
        Value::Float32(bits) => f64::from(f32::from_bits(bits)),
        Value::Float64(bits) => f64::from_bits(bits),
        _ => return None,
    };
    value.is_finite().then(|| super::machine_scalar::trunc_integer(value))
}
