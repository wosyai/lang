//! Retained typed multiplication. One proven wrap band exposes a
//! mathematical shift; wider results still own their exact factors and
//! machine modulus, rather than becoming fresh or independent inputs.
use super::{Condition, ConditionFact, IntegerBounds, IntegerType, PathCondition, Relation, Value};
use num_bigint::BigInt;
use std::{collections::{HashMap, HashSet, VecDeque}, sync::Arc};

#[derive(Debug)]
pub struct IntegerProduct {
    factors: [Value; 2],
    square: bool,
    shift: Option<BigInt>,
    ty: IntegerType,
    residue: (BigInt, BigInt),
}

/// Exact image x² minus one established machine-band shift, for a
/// stride of nonnegative magnitudes. No originating value ID escapes.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct SquareProgression {
    pub minimum_magnitude: BigInt,
    pub maximum_magnitude: BigInt,
    pub magnitude_step: BigInt,
    pub subtract: BigInt,
}

impl SquareProgression {
    pub(super) fn singleton(&self) -> Option<BigInt> {
        (self.minimum_magnitude == self.maximum_magnitude).then(||
            &self.minimum_magnitude * &self.minimum_magnitude - &self.subtract)
    }
}

impl IntegerProduct {
    pub(super) fn observed_wrapping(path: &PathCondition, ty: &IntegerType, left: &Value, right: &Value)
        -> Option<Value>
    {
        let period = ty.high() - ty.low() + 1_u8;
        let residue = product_residue(left, right, &period)?;
        if residue.1 == period {
            return Some(Value::Integer(super::pure::wrap_constant(ty, residue.0)));
        }
        let square = same_factor(path, left, right);
        let lhs = super::pure::integer_bounds(path, left)?;
        let bounds = if square { squared(lhs) } else { multiply(lhs, super::pure::integer_bounds(path, right)?) }?;
        let shift = super::pure::single_machine_wrap_shift(ty, &bounds);
        Some(Value::IntegerProduct(Arc::new(Self {
            factors: [left.clone(), right.clone()], square, shift, ty: ty.clone(), residue,
        })))
    }

    pub(super) fn same_product(&self, path: &PathCondition, other: &Self) -> bool {
        if std::ptr::eq(self, other) { return true; }
        if self.ty != other.ty && !(self.shift.is_some() && self.shift == other.shift) { return false; }
        let same_factor = |left: &Value, right: &Value| same_factor(path, left, right);
        (same_factor(&self.factors[0], &other.factors[0]) && same_factor(&self.factors[1], &other.factors[1]))
            || (same_factor(&self.factors[0], &other.factors[1]) && same_factor(&self.factors[1], &other.factors[0]))
    }

    /// A later predicate can fix one factor without evaluating either
    /// operand again. Only the exact retained affine factor is forwarded.
    pub(super) fn affine_on(&self, path: &PathCondition) -> Option<Value> {
        let [a, b] = &self.factors;
        for (fixed, variable) in [(a, b), (b, a)] {
            let Some(factor) = super::pure::exact_integer_value(path, fixed) else { continue; };
            if self.square {
                return Some(Value::Integer(super::pure::wrap_constant(&self.ty, &factor * &factor)));
            }
            if let Some(other) = super::pure::exact_integer_value(path, variable) {
                return Some(Value::Integer(super::pure::wrap_constant(&self.ty, factor * other)));
            }
            if factor == BigInt::ZERO { return Some(Value::Integer(super::Term::constant(0))); }
            if let Value::MachineResidue(value) = variable {
                return value.same_type(&self.ty).then(|| Value::MachineResidue(value.scaled(&factor)));
            }
            let mut affine = match variable {
                Value::ScaledInteger(value) => super::ScaledInteger {
                    term: value.term.clone(), scale: &value.scale * &factor, bias: &value.bias * &factor,
                },
                value => super::ScaledInteger {
                    term: super::pure::as_difference(value)?, scale: factor, bias: BigInt::ZERO,
                },
            };
            return Some(if let Some(shift) = &self.shift {
                affine.bias -= shift;
                Value::ScaledInteger(affine)
            } else {
                Value::MachineResidue(super::MachineResidue::new(&self.ty, affine))
            });
        }
        None
    }

    pub(super) fn compare_congruence(&self, point: &BigInt, relation: Relation) -> Option<Condition> {
        if !matches!(relation, Relation::Eq | Relation::Ne) { return None; }
        let (phase, step) = &self.residue;
        if point < self.ty.low() || point > self.ty.high() || (point - phase) % step != BigInt::ZERO {
            return Some(Condition::Constant(relation == Relation::Ne));
        }
        None
    }

    /// Invert one exact square, including its already established wrap
    /// band. The two signed roots/cuts are predicates on the retained
    /// factor, not independent assumptions about the resulting value.
    pub(super) fn square_against_constant(
        &self, path: &PathCondition, point: &BigInt, relation: Relation,
    ) -> Option<Condition> {
        if !self.square { return None; }
        if matches!(relation, Relation::Eq | Relation::Ne) && !is_square_residue(point, &self.ty) {
            return Some(Condition::Constant(relation == Relation::Ne));
        }
        let factor = self.square_coordinate()?;
        let upper = |limit: BigInt| {
            if limit < BigInt::ZERO { return Condition::Constant(false); }
            let root = super::integer::floor_square_root(&limit);
            Condition::And(Box::new(factor.compare_to(&-&root, Relation::Ge)),
                Box::new(factor.compare_to(&root, Relation::Le)))
        };
        let shift = self.square_shift(path, &factor)?;
        let limit = point + shift;
        let not = |condition| Condition::Not(Box::new(condition));
        Some(match relation {
            Relation::Lt => upper(limit - 1_u8),
            Relation::Le => upper(limit),
            Relation::Gt => not(upper(limit)),
            Relation::Ge => not(upper(limit - 1_u8)),
            Relation::Eq | Relation::Ne => {
                let equal = if limit < BigInt::ZERO { Condition::Constant(false) }
                    else {
                        let root = super::integer::floor_square_root(&limit);
                        if &root * &root != limit { Condition::Constant(false) }
                        else {
                            Condition::Or(Box::new(factor.compare_to(&-&root, Relation::Eq)),
                                Box::new(factor.compare_to(&root, Relation::Eq)))
                        }
                    };
                if relation == Relation::Eq { equal } else { not(equal) }
            }
        })
    }

    /// Equal wrap shifts cancel. Within each feasible sign quadrant,
    /// comparing squares is exactly comparing their affine magnitudes.
    /// The returned guards refer to the original observed factors.
    pub(super) fn compare_squares(
        &self, path: &PathCondition, other: &Self, relation: Relation,
    ) -> Option<Condition> {
        let left = self.square_coordinate()?;
        let right = other.square_coordinate()?;
        if self.square_shift(path, &left)? != other.square_shift(path, &right)? { return None; }
        let mut result = Condition::Constant(false);
        for left_negative in [false, true] {
            for right_negative in [false, true] {
                let sign = |factor: &super::ScaledInteger, negative| factor.compare_to(
                    &BigInt::ZERO, if negative { Relation::Lt } else { Relation::Ge },
                );
                let guard = Condition::And(Box::new(sign(&left, left_negative)),
                    Box::new(sign(&right, right_negative)));
                let paths = path.refine(&guard, true);
                let guarded = match paths.as_slice() {
                    [] => continue,
                    [guarded] => guarded,
                    _ => return None,
                };
                let magnitude = |factor: &super::ScaledInteger, negative| Value::ScaledInteger(
                    if negative { factor.negated() } else { factor.clone() },
                );
                let test = super::pure::integer_comparison(guarded,
                    &magnitude(&left, left_negative), &magnitude(&right, right_negative), relation)?;
                let branch = match guarded.fact(&test) {
                    super::ConditionFact::AlwaysFalse => continue,
                    super::ConditionFact::AlwaysTrue => guard,
                    super::ConditionFact::BothPossible => Condition::And(Box::new(guard), Box::new(test)),
                };
                result = Condition::Or(Box::new(result), Box::new(branch));
            }
        }
        Some(result)
    }

    fn square_coordinate(&self) -> Option<super::ScaledInteger> {
        if !self.square { return None; }
        Some(match &self.factors[0] {
            Value::ScaledInteger(value) => value.clone(),
            value => super::ScaledInteger {
                term: super::pure::as_difference(value)?, scale: 1_u8.into(), bias: BigInt::ZERO,
            },
        })
    }

    fn square_shift(&self, path: &PathCondition, factor: &super::ScaledInteger) -> Option<BigInt> {
        self.shift.clone().or_else(|| super::pure::single_machine_wrap_shift(
            &self.ty, &squared(factor.bounds(path))?,
        ))
    }

    pub(super) fn square_progressions(&self, path: &PathCondition) -> Option<Vec<SquareProgression>> {
        let factor = self.square_coordinate()?;
        let shift = self.square_shift(path, &factor)?;
        let bounds = factor.bounds(path);
        let (low, high) = (bounds.low?, bounds.high?);
        let step = BigInt::from(factor.scale.magnitude().clone());
        if step == BigInt::ZERO { return None; }
        let mut result = Vec::new();
        let mut add = |minimum_magnitude, maximum_magnitude| result.push(SquareProgression {
            minimum_magnitude, maximum_magnitude, magnitude_step: step.clone(), subtract: shift.clone(),
        });
        if low < BigInt::ZERO {
            let cap = (&high).min(&BigInt::from(-1_i8)).clone();
            let last_negative = &low + ((cap - &low) / &step) * &step;
            add(-last_negative, -&low);
        }
        if high >= BigInt::ZERO {
            let first_nonnegative = if low >= BigInt::ZERO { low }
                else { &low - super::scaled_integer::floor_quotient(low.clone(), &step) * &step };
            add(first_nonnegative, high);
        }
        Some(result)
    }

    pub(super) fn zero_condition(&self, path: &PathCondition) -> Option<Condition> {
        // Zero distributes only through *unshifted* products. A
        // wrapped nested factor stays a real observed numeric value;
        // its underlying factors do not determine this zero predicate.
        if self.shift.as_ref() != Some(&BigInt::ZERO) { return None; }
        let mut pending = self.factors.iter().collect::<Vec<_>>();
        let mut seen = HashSet::new();
        let mut conditions = VecDeque::new();
        let mut unknown = false;
        let zero = Value::Integer(super::Term::constant(0));
        while let Some(factor) = pending.pop() {
            if let Value::IntegerProduct(nested) = factor {
                if nested.shift.as_ref() == Some(&BigInt::ZERO) {
                    if seen.insert(Arc::as_ptr(nested)) { pending.extend(nested.factors.iter()); }
                    continue;
                }
            }
            let Some(test) = super::pure::integer_comparison(path, factor, &zero, Relation::Eq)
                else { unknown = true; continue; };
            match path.fact(&test) {
                ConditionFact::AlwaysTrue => return Some(Condition::Constant(true)),
                ConditionFact::AlwaysFalse => (),
                ConditionFact::BothPossible => conditions.push_back(test),
            }
        }
        if unknown { return None; }
        while conditions.len() > 1 {
            let left = conditions.pop_front().unwrap();
            let right = conditions.pop_front().unwrap();
            conditions.push_back(Condition::Or(Box::new(left), Box::new(right)));
        }
        Some(conditions.pop_front().unwrap_or(Condition::Constant(false)))
    }

    fn in_machine_band(&self, bounds: IntegerBounds) -> IntegerBounds {
        let shift = self.shift.clone().or_else(|| super::pure::single_machine_wrap_shift(&self.ty, &bounds));
        match shift {
            Some(shift) => IntegerBounds { low: bounds.low.map(|x| x - &shift), high: bounds.high.map(|x| x - &shift) },
            None => IntegerBounds { low: Some(self.ty.low().clone()), high: Some(self.ty.high().clone()) },
        }
    }

    pub(super) fn bounds(&self, path: &PathCondition) -> Option<IntegerBounds> {
        if !self.factors.iter().any(|factor| matches!(factor, Value::IntegerProduct(_))) {
            let lhs = super::pure::integer_bounds(path, &self.factors[0])?;
            let product = if self.square { squared(lhs) }
                else { multiply(lhs, super::pure::integer_bounds(path, &self.factors[1])?) }?;
            return Some(self.in_machine_band(product));
        }
        // Observe each shared subexpression once. Deep products do not
        // require a host-recursive walk or recursively repeat DAG work.
        let mut work = vec![(self, false)];
        let mut observed = HashMap::<*const Self, IntegerBounds>::new();
        while let Some((product, ready)) = work.pop() {
            let key = std::ptr::from_ref(product);
            if observed.contains_key(&key) { continue; }
            if ready {
                let bounds = |value: &Value| match value {
                    Value::IntegerProduct(child) => observed.get(&Arc::as_ptr(child)).cloned(),
                    value => super::pure::integer_bounds(path, value),
                };
                let lhs = bounds(&product.factors[0])?;
                let result = if product.square { squared(lhs) }
                    else { multiply(lhs, bounds(&product.factors[1])?) }?;
                observed.insert(key, product.in_machine_band(result));
            } else {
                work.push((product, true));
                for value in &product.factors[..if product.square { 1 } else { 2 }] {
                    if let Value::IntegerProduct(child) = value {
                        work.push((child.as_ref(), false));
                    }
                }
            }
        }
        observed.remove(&std::ptr::from_ref(self))
    }
}

/// Multiplication of two congruences. Retain only the guaranteed residue
/// class: its points are not all asserted to occur. Including the machine
/// period in the gcd makes this valid across every wrap band.
fn product_residue(left: &Value, right: &Value, period: &BigInt) -> Option<(BigInt, BigInt)> {
    fn operand(value: &Value) -> Option<(BigInt, BigInt)> {
        Some(match value {
            Value::ScaledInteger(value) => (value.bias.clone(), value.scale.clone()),
            Value::IntegerQuotient(value) => (value.offset().clone(), value.step().clone()),
            Value::MachineResidue(value) => (value.phase().clone(), value.wrapping_step()),
            Value::IntegerProduct(value) => value.residue.clone(),
            Value::Integer(term) if term.exact_constant().is_some() =>
                (term.exact_constant()?.clone(), BigInt::ZERO),
            value if value.is_integer() => (BigInt::ZERO, 1_u8.into()),
            _ => return None,
        })
    }
    let (a, da) = operand(left)?;
    let (b, db) = operand(right)?;
    let step = [&da * &b, &db * &a, da * db].into_iter().fold(period.clone(), |step, coefficient|
        super::integer::nonnegative_gcd(step, BigInt::from(coefficient.magnitude().clone())));
    let phase = (a * b) % &step;
    Some((phase, step))
}

/// A nonzero residue modulo 2^w is a square only if it has an even
/// number of trailing zero bits and its odd part is 1 mod 8 (or mod
/// 2/4 when fewer modulus bits remain). This excludes impossible
/// constants across all wrap bands without unfolding them.
fn is_square_residue(point: &BigInt, ty: &IntegerType) -> bool {
    if point < ty.low() || point > ty.high() { return false; }
    if point == &BigInt::ZERO { return true; }
    let modulus = ty.high() - ty.low() + 1_u8;
    let encoded = if point < &BigInt::ZERO { point + &modulus } else { point.clone() };
    let valuation = encoded.magnitude().trailing_zeros().expect("nonzero machine residue");
    if valuation % 2 != 0 { return false; }
    let remaining = modulus.bits() - 1 - valuation;
    let period = BigInt::from(1_u8) << remaining.min(3);
    (&encoded >> valuation) % period == BigInt::from(1_u8)
}

fn same_factor(path: &PathCondition, left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::IntegerProduct(a), Value::IntegerProduct(b)) => Arc::ptr_eq(a, b),
        (Value::IntegerProduct(_), _) | (_, Value::IntegerProduct(_)) => false,
        (a, b) => super::pure::integer_comparison(path, a, b, Relation::Eq)
            .is_some_and(|test| path.fact(&test) == ConditionFact::AlwaysTrue),
    }
}

fn squared(bound: IntegerBounds) -> Option<IntegerBounds> {
    let (a, b) = (bound.low?, bound.high?);
    let (a_squared, b_squared) = (&a * &a, &b * &b);
    let low = if a <= BigInt::ZERO && b >= BigInt::ZERO { BigInt::ZERO }
        else { a_squared.clone().min(b_squared.clone()) };
    Some(IntegerBounds { low: Some(low), high: Some(a_squared.max(b_squared)) })
}

fn multiply(left: IntegerBounds, right: IntegerBounds) -> Option<IntegerBounds> {
    let (a, b, c, d) = (left.low?, left.high?, right.low?, right.high?);
    let endpoints: [BigInt; 4] = [&a * &c, &a * &d, &b * &c, &b * &d];
    Some(IntegerBounds {
        low: endpoints.iter().min().cloned(),
        high: endpoints.into_iter().max(),
    })
}
