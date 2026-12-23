//! Shared mechanical transfers for authored execution and check-only terms.
//! Callers supply already resolved operation semantics, not surface tokens.

use num_bigint::BigInt;
use super::super::BinaryOperator;
use super::{Condition, Difference, IntegerType, PathCondition, Relation, ScaledInteger, SymbolicPlace, Term, Value};

#[derive(Clone, Debug)]
pub enum PureOp {
    Not,
    BitwiseNot(IntegerType),
    Bitwise(BinaryOperator, IntegerType),
    NegateFloat,
    FloatBinary(BinaryOperator),
    And,
    Or,
    CompareIntegers(Relation),
    CompareBooleans(Relation),
    CompareScalars(Relation),
    ComparePointers(Relation),
    AddChecked(IntegerType),
    SubChecked(IntegerType),
    AddWrapping(IntegerType),
    SubWrapping(IntegerType),
    MulWrapping(IntegerType),
    DivTrunc(IntegerType),
    Remainder(IntegerType),
    IntTrunc(IntegerType),
    IntExtend(IntegerType),
}

#[derive(Default)]
pub struct PurePartition {
    pub values: Vec<(PathCondition, Value)>,
    /// States where a numeric contract is violated; these are not silently
    /// erased from analysis when the ordinary runtime primitive wraps.
    pub arithmetic_violation: Vec<PathCondition>,
}

pub(super) enum ObservedBinaryTransfer {
    Represented(PurePartition),
    TotalWithoutComparisonValue,
}

impl PureOp {
    /// Unlike a missing transfer in general, finite XOR of two in-range
    /// integers cannot overflow or violate a precondition. This evidence
    /// contains no output and cannot be used to execute a continuation.
    pub(super) fn observed_binary(&self, path: &PathCondition, inputs: &[Value; 2])
        -> Option<ObservedBinaryTransfer>
    {
        if let Some(rows) = self.transfer(path, inputs) {
            return Some(ObservedBinaryTransfer::Represented(rows));
        }
        let Self::Bitwise(BinaryOperator::BitXor, ty) = self else { return None; };
        inputs.iter().all(|v| integer_bounds(path, v).is_some_and(|bounds|
            bounds.low.as_ref().is_some_and(|lo| lo >= ty.low())
                && bounds.high.as_ref().is_some_and(|hi| hi <= ty.high())
        )).then_some(ObservedBinaryTransfer::TotalWithoutComparisonValue)
    }

    pub fn transfer(&self, path: &PathCondition, inputs: &[Value]) -> Option<PurePartition> {
        use PureOp::*;
        let one = |value| Some(PurePartition {
            values: vec![(path.clone(), value)],
            arithmetic_violation: vec![],
        });
        match (self, inputs) {
            (Not, [Value::Bool(cond)]) => one(Value::Bool(Condition::Not(Box::new(cond.clone())))),
            (BitwiseNot(ty), [operand]) => {
                let bounds = integer_bounds(path, operand)?;
                if bounds.low.as_ref()? < ty.low() || bounds.high.as_ref()? > ty.high() {
                    return None;
                }
                // For both signed and unsigned N-bit integers, complement
                // equals MIN + MAX - input in the mathematical domain.
                let bias = ty.low() + ty.high();
                one(match operand {
                    Value::ScaledInteger(value) => scaled_value(path, &value.negated().translated(bias)),
                    Value::IntegerQuotient(value) => Value::IntegerQuotient(value.negated().translated(bias)),
                    Value::ReciprocalQuotient(value) => Value::ReciprocalQuotient(std::sync::Arc::new(
                        value.affine_image(&BigInt::from(-1_i8), &bias)?)),
                    Value::MachineResidue(value) if value.same_type(ty) =>
                        Value::MachineResidue(value.scaled(&BigInt::from(-1)).translated(bias)),
                    _ => difference_value(path, &as_difference(operand)?.negate().translate(bias)),
                })
            },
            (Bitwise(operator, ty), [left, right]) => {
                use BinaryOperator::{BitAnd, BitOr, BitXor, ShiftLeft, ShiftRight};
                if matches!(operator, ShiftLeft | ShiftRight) {
                    return shifts(path, *operator, ty, left, right);
                }
                let zero = BigInt::ZERO;
                if *operator == BitAnd && ty.low() == &zero && ty.high() == &BigInt::from(u64::MAX) {
                    if matches!((left, right), (Value::DependentLayout(left), Value::DependentLayout(right))
                        if left.clears_its_alignment_bit_with(right) || right.clears_its_alignment_bit_with(left))
                    {
                        return one(Value::Integer(Term::constant(0)));
                    }
                }
                let all = ty.high() + ty.low();
                let a = exact_integer_value(path, left);
                let b = exact_integer_value(path, right);
                let same = || integer_comparison(path, left, right, Relation::Eq)
                    .is_some_and(|test| path.fact(&test) == super::ConditionFact::AlwaysTrue);
                if matches!(operator, BitAnd | BitOr | BitXor) {
                    if (operator == &BitAnd && (a.as_ref() == Some(&zero) || b.as_ref() == Some(&zero)))
                        || (operator == &BitXor && same()) { return one(Value::Integer(Term::constant(0))); }
                    if operator == &BitOr && (a.as_ref() == Some(&all) || b.as_ref() == Some(&all)) {
                        return one(Value::Integer(Term::constant(all)));
                    }
                    if matches!(operator, BitAnd | BitOr) && same() { return one(left.clone()); }
                    let identity = if operator == &BitAnd { &all } else { &zero };
                    if a.as_ref() == Some(identity) { return one(right.clone()); }
                    if b.as_ref() == Some(identity) { return one(left.clone()); }
                    if operator == &BitXor && (a.as_ref() == Some(&all) || b.as_ref() == Some(&all)) {
                        let operand = if a.as_ref() == Some(&all) { right } else { left };
                        return BitwiseNot(ty.clone()).transfer(path, std::slice::from_ref(operand));
                    }
                }
                if let Some((fixed, symbolic)) = a.as_ref().map(|a| (a, right)).or_else(|| b.as_ref().map(|b| (b, left))) {
                    if let Some(result) = bitwise_fixed_low_lanes(path, *operator, ty, fixed, symbolic)
                        .or_else(|| bitwise_same_prefix(path, *operator, ty, fixed, symbolic))
                    {
                        return one(result);
                    }
                    if *operator == BitAnd {
                        if let Some(masked) = contiguous_bit_run(path, ty, fixed, symbolic) {
                            return Some(masked);
                        }
                    }
                }
                let (a, b) = (a?, b?);
                let value = match operator {
                    BitAnd => a & b,
                    BitOr => a | b,
                    BitXor => a ^ b,
                    _ => return None,
                };
                one(Value::Integer(wrap_constant(ty, value)))
            },
            (FloatBinary(operation), [left, right]) =>
                super::machine_scalar::finite_float_partition(path, *operation, left, right),
            (NegateFloat, [value]) => one(super::FiniteOrder::reflect(path, value)?),
            (And, [Value::Bool(left), Value::Bool(right)]) =>
                one(Value::Bool(Condition::And(Box::new(left.clone()), Box::new(right.clone())))),
            (Or, [Value::Bool(left), Value::Bool(right)]) =>
                one(Value::Bool(Condition::Or(Box::new(left.clone()), Box::new(right.clone())))),
            (CompareIntegers(op), [left, right]) =>
                one(Value::Bool(integer_comparison(path, left, right, *op)?)),
            (CompareScalars(rel), [left, right]) =>
                one(Value::Bool(super::FiniteOrder::compare(path, left, right, *rel)?)),
            (CompareBooleans(op @ (Relation::Eq | Relation::Ne)), [Value::Bool(left), Value::Bool(right)]) => {
                if left == right || left.complements(right) {
                    return one(Value::Bool(Condition::Constant((left == right) == (*op == Relation::Eq))));
                }
                let and = |a, b| Box::new(Condition::And(Box::new(a), Box::new(b)));
                let not = |a: &Condition| Condition::Not(Box::new(a.clone()));
                let same = Condition::Or(and(left.clone(), right.clone()), and(not(left), not(right)));
                one(Value::Bool(if *op == Relation::Eq { same } else { Condition::Not(Box::new(same)) }))
            },
            (ComparePointers(op @ (Relation::Eq | Relation::Ne)), [left, right]) => {
                let same = match (left, right) {
                    (Value::Null, Value::Null) => Condition::Constant(true),
                    (Value::OpaqueRawPointer(pointer), Value::Null) | (Value::Null, Value::OpaqueRawPointer(pointer)) =>
                        Condition::Not(Box::new(Condition::Generated(pointer.clone()))),
                    (Value::OpaqueRawPointer(left), Value::OpaqueRawPointer(right)) if left == right =>
                        Condition::Constant(true),
                    (Value::OpaqueRawPointer(left), Value::OpaqueRawPointer(right)) => {
                        let a = Condition::Generated(left.clone());
                        let b = Condition::Generated(right.clone());
                        if path.fact(&a) == super::ConditionFact::AlwaysFalse { Condition::Not(Box::new(b)) }
                        else if path.fact(&b) == super::ConditionFact::AlwaysFalse { Condition::Not(Box::new(a)) }
                        else {
                            Condition::Compare(Difference::new(path.raw_address(left)?, path.raw_address(right)?),
                                Relation::Eq)
                        }
                    }
                    (Value::OpaqueRawPointer(pointer), Value::Place(place))
                    | (Value::Place(place), Value::OpaqueRawPointer(pointer))
                        if place.has_address() && path.fact(&Condition::Generated(pointer.clone())) == super::ConditionFact::AlwaysFalse =>
                        Condition::Constant(false),
                    (Value::OpaqueCheckedReference(reference), Value::Null)
                    | (Value::Null, Value::OpaqueCheckedReference(reference)) =>
                        Condition::Not(Box::new(reference.presence())),
                    (Value::OpaqueCheckedReference(a), Value::OpaqueCheckedReference(b)) if a.ty() == b.ty() => {
                        if a.origin() == b.origin() { Condition::Constant(true) }
                        else if path.fact(&a.presence()) == super::ConditionFact::AlwaysFalse {
                            Condition::Not(Box::new(b.presence()))
                        } else if path.fact(&b.presence()) == super::ConditionFact::AlwaysFalse {
                            Condition::Not(Box::new(a.presence()))
                        } else { return None; } // Distinct nonnull carriers may alias.
                    }
                    (Value::OpaqueCheckedReference(reference), Value::Place(place))
                    | (Value::Place(place), Value::OpaqueCheckedReference(reference))
                        if place.has_address() && path.fact(&reference.presence()) == super::ConditionFact::AlwaysFalse =>
                        Condition::Constant(false),
                    (Value::Null, Value::Place(place)) | (Value::Place(place), Value::Null) if place.has_address() =>
                        Condition::Constant(false),
                    (Value::Place(a), Value::Place(b)) if a.same_observed_address(b, path) => Condition::Constant(true),
                    (Value::Place(SymbolicPlace::Raw { allocation: a, offset: p }),
                     Value::Place(SymbolicPlace::Raw { allocation: b, offset: q })) if a == b => {
                        // These pointers were both derived on the legal
                        // range of one actual allocation, including its
                        // one-past address. Do not infer inequality between
                        // different allocations or typed zero-sized fields.
                        p.compare(q, path, Relation::Eq)?
                    }
                    (Value::Place(SymbolicPlace::StaticUtf8 { text: a, offset: p }),
                     Value::Place(SymbolicPlace::StaticUtf8 { text: b, offset: q })) if std::sync::Arc::ptr_eq(a, b) =>
                        p.compare(q, path, Relation::Eq)?,
                    _ => return None,
                };
                one(Value::Bool(if *op == Relation::Eq { same } else { Condition::Not(Box::new(same)) }))
            }
            (AddChecked(ty) | SubChecked(ty) | AddWrapping(ty) | SubWrapping(ty), [left, right]) => {
                let subtract = matches!(self, SubChecked(_) | SubWrapping(_));
                let wraps = matches!(self, AddWrapping(_) | SubWrapping(_));
                // The same observed division yields n = q*d + r.
                // Require the real matching operands and the target ABI,
                // not a summary inferred from unrelated numeric bounds.
                match (left, right) {
                    (Value::DivisorMultiple(qd), Value::DivisorRemainder(r))
                    | (Value::DivisorRemainder(r), Value::DivisorMultiple(qd)) if !subtract && qd.original().is_some_and(|product| product.same_division_on(r, path)) => {
                        if let Some(value) = r.restored_numerator(ty, path) { return one(value); }
                    }
                    (numerator, Value::DivisorMultiple(qd)) if subtract => {
                        if let Some(product) = qd.original() {
                            if product.restored_numerator(ty, path).is_some() && product.matches_numerator(path, numerator) {
                                return one(Value::DivisorRemainder(product.clone()));
                            }
                        }
                    }
                    (numerator, Value::DivisorRemainder(r)) if subtract => {
                        if r.restored_numerator(ty, path).is_some() && r.matches_numerator(path, numerator) {
                            return one(Value::DivisorMultiple(std::sync::Arc::new(super::DivisorMultiple::exact(r.clone()))));
                        }
                    }
                    _ => {}
                }
                let translated_multiple = match (left, right) {
                    (Value::DivisorMultiple(value), other) => exact_integer_value(path, other)
                        .and_then(|delta| value.mathematical_affine(ty, path, &BigInt::from(1_u8),
                            &if subtract { -delta } else { delta })),
                    (other, Value::DivisorMultiple(value)) => exact_integer_value(path, other)
                        .and_then(|delta| value.mathematical_affine(ty, path,
                            &BigInt::from(if subtract { -1_i8 } else { 1_i8 }), &delta)),
                    _ => None,
                };
                if let Some(value) = translated_multiple {
                    return one(Value::DivisorMultiple(std::sync::Arc::new(value)));
                }
                let is_layout_u64 = || ty.low() == &BigInt::ZERO && ty.high() == &BigInt::from(u64::MAX);
                // Layout atoms cancel only when they observe the same
                // formal type and target in this live execution scope.
                if subtract && is_layout_u64() {
                    if let (Value::DependentLayout(left), Value::DependentLayout(right)) = (left, right) {
                        let delta = if wraps { left.wrapping_difference(right) }
                            else { (left == right).then_some(0) };
                        if let Some(delta) = delta {
                            return one(Value::Integer(Term::constant(delta)));
                        }
                    }
                }
                if matches!(left, Value::DependentLayout(_)) && is_layout_u64()
                    && exact_integer_value(path, right) == Some(BigInt::ZERO)
                {
                    return one(left.clone());
                }
                if !subtract && matches!(right, Value::DependentLayout(_)) && is_layout_u64()
                    && exact_integer_value(path, left) == Some(BigInt::ZERO)
                {
                    return one(right.clone());
                }

                if wraps && is_layout_u64() {
                    // Translation in Z/(2^64) is exact for every
                    // admissible layout and preserves later cancellation.
                    let singleton = |value| exact_integer_value(path, value)
                        .and_then(|x| u64::try_from(x).ok());
                    match (left, right) {
                        (Value::DependentLayout(layout), other) => {
                            if let Some(delta) = singleton(other) {
                                return one(Value::DependentLayout(layout.wrapping_add(delta, subtract)));
                            }
                        }
                        (other, Value::DependentLayout(layout)) if !subtract => {
                            if let Some(delta) = singleton(other) {
                                return one(Value::DependentLayout(layout.wrapping_add(delta, false)));
                            }
                        }
                        _ => {}
                    }
                }

                if wraps {
                    let modular = match (left, right) {
                        (Value::MachineResidue(a), Value::MachineResidue(b)) if a.same_type(ty) =>
                            a.combine(b, subtract, path),
                        (Value::MachineResidue(value), other) if value.same_type(ty) =>
                            exact_integer_value(path, other).map(|adjustment|
                                value.translated(if subtract { -adjustment } else { adjustment })),
                        (other, Value::MachineResidue(value)) if value.same_type(ty) =>
                            exact_integer_value(path, other).map(|adjustment| {
                                let value = if subtract { value.scaled(&BigInt::from(-1)) } else { value.clone() };
                                value.translated(adjustment)
                            }),
                        _ => None,
                    };
                    if let Some(value) = modular { return one(Value::MachineResidue(value)); }
                }
                let translated_residue = match (left, right) {
                    (Value::MachineResidue(value), other) => exact_integer_value(path, other).and_then(|delta|
                        value.mathematical_affine(ty, path, &BigInt::from(1), &if subtract { -delta } else { delta })),
                    (other, Value::MachineResidue(value)) => exact_integer_value(path, other).and_then(|delta|
                        value.mathematical_affine(ty, path, &BigInt::from(if subtract { -1 } else { 1 }), &delta)),
                    _ => None,
                };
                if let Some(residue) = translated_residue { return one(Value::MachineResidue(residue)); }
                if let (Value::ReciprocalQuotient(a), Value::ReciprocalQuotient(b)) = (left, right) {
                    if let Some(combined) = a.combine(b, subtract, path) {
                        return match combined {
                            Value::ReciprocalQuotient(value) =>
                                reciprocal_arithmetic(ty, path, value.as_ref().clone(), wraps),
                            Value::Integer(term) if wraps =>
                                one(Value::Integer(wrap_constant(ty, term.exact_constant()?.clone()))),
                            Value::Integer(term) =>
                                Some(checked_difference(ty, path, Difference::new(term, Term::constant(0)))),
                            _ => None,
                        };
                    }
                }
                let reciprocal = match (left, right) {
                    (Value::ReciprocalQuotient(value), other) => exact_integer_value(path, other)
                        .and_then(|delta| value.affine_image(&BigInt::from(1_u8), &if subtract { -delta } else { delta })),
                    (other, Value::ReciprocalQuotient(value)) => exact_integer_value(path, other)
                        .and_then(|delta| value.affine_image(&BigInt::from(if subtract { -1_i8 } else { 1_i8 }), &delta)),
                    _ => None,
                };
                if let Some(value) = reciprocal { return reciprocal_arithmetic(ty, path, value, wraps); }
                if let (Value::IntegerQuotient(left), Value::IntegerQuotient(right)) = (left, right) {
                    if let Some(combined) = left.combine(right, subtract) {
                        return match combined {
                            Value::IntegerQuotient(quotient) => if wraps { wrap_quotient(ty, path, quotient) }
                                else { Some(checked_quotient(ty, path, quotient)) },
                            Value::Integer(term) => if wraps { one(Value::Integer(wrap_constant(ty, term.exact_constant()?.clone()))) }
                                else { Some(checked_difference(ty, path, Difference::new(term, Term::constant(0)))) },
                            _ => None,
                        };
                    }
                }

                if subtract {
                    if let Value::IntegerQuotient(right) = right {
                        if let Some(rows) = right.subtract_from_origin(path, left) {
                            let mut output = PurePartition::default();
                            for (path, quotient) in rows {
                                let row = if wraps { wrap_quotient(ty, &path, quotient)? }
                                    else { checked_quotient(ty, &path, quotient) };
                                output.values.extend(row.values);
                                output.arithmetic_violation.extend(row.arithmetic_violation);
                            }
                            return Some(output);
                        }
                    }
                }
                let quotient = match (left, right) {
                    (Value::IntegerQuotient(quotient), other) => exact_integer_value(path, other)
                        .map(|value| quotient.translated(if subtract { -value } else { value })),
                    (other, Value::IntegerQuotient(quotient)) => exact_integer_value(path, other).map(|value|
                        if subtract { quotient.negated().translated(value) } else { quotient.translated(value) }),
                    _ => None,
                };
                if let Some(quotient) = quotient {
                    return if wraps { wrap_quotient(ty, path, quotient) }
                        else { Some(checked_quotient(ty, path, quotient)) };
                }

                let ordinary = if subtract { difference(path, left, right) } else { sum(path, left, right) };
                if let Some(arithmetic) = ordinary {
                    return if wraps { wrap_difference(ty, path, arithmetic) }
                        else { Some(checked_difference(ty, path, arithmetic)) };
                }
                let scaled = combine_scaled(path, left, right, subtract)?;
                if wraps { return wrap_scaled(ty, path, scaled); }
                let invalid = Condition::Or(
                    Box::new(scaled.compare_to(ty.low(), Relation::Lt)),
                    Box::new(scaled.compare_to(ty.high(), Relation::Gt)),
                );
                Some(PurePartition {
                    values: path.refine(&invalid, false).into_iter().map(|path|
                        { let value = scaled_value(&path, &scaled); (path, value) }).collect(),
                    arithmetic_violation: path.refine(&invalid, true),
                })
            }
            (MulWrapping(ty), [left, right]) => {
                let fixed = exact_integer_value(path, left).map(|factor| (factor, right))
                    .or_else(|| exact_integer_value(path, right).map(|factor| (factor, left)));
                let Some((factor, other)) = fixed else {
                    for (quotient, divisor) in [(left, right), (right, left)] {
                        if let Value::ReciprocalQuotient(quotient) = quotient {
                            if let Some(value) = super::DivisorRemainder::multiple_for(ty, path, quotient, divisor) {
                                return one(Value::DivisorMultiple(std::sync::Arc::new(
                                    super::DivisorMultiple::exact(std::sync::Arc::new(value)))));
                            }
                        }
                    }
                    return one(super::IntegerProduct::observed_wrapping(path, ty, left, right)?);
                };
                if !other.is_integer() { return None; }
                if factor == BigInt::ZERO { return one(Value::Integer(Term::constant(0))); }
                if factor == BigInt::from(1) { return one(other.clone()); }
                if let Some(exact) = exact_integer_value(path, other) {
                    return one(Value::Integer(wrap_constant(ty, factor * exact)));
                }
                if let Value::IntegerQuotient(quotient) = other {
                    return wrap_quotient(ty, path, quotient.scaled(&factor)?);
                }
                if let Value::DivisorMultiple(value) = other {
                    return one(Value::DivisorMultiple(std::sync::Arc::new(
                        value.mathematical_affine(ty, path, &factor, &BigInt::ZERO)?)));
                }
                if let Value::MachineResidue(value) = other {
                    let product = if value.same_type(ty) { value.scaled(&factor) }
                        else { value.mathematical_affine(ty, path, &factor, &BigInt::ZERO)? };
                    return one(Value::MachineResidue(product));
                }
                if factor == BigInt::from(-1) {
                    if let Some(term) = as_difference(other) { return wrap_difference(ty, path, term.negate()); }
                }
                if let Value::ReciprocalQuotient(value) = other {
                    return reciprocal_arithmetic(ty, path, value.affine_image(&factor, &BigInt::ZERO)?, true);
                }
                if matches!(other, Value::IntegerProduct(_)) {
                    return one(super::IntegerProduct::observed_wrapping(path, ty, left, right)?);
                }
                let (term, scale, bias) = match other {
                    Value::ScaledInteger(value) => (value.term.clone(), &value.scale * &factor, &value.bias * &factor),
                    _ => (as_difference(other)?, factor, BigInt::ZERO),
                };
                wrap_scaled(ty, path, ScaledInteger { term, scale, bias })
            }
            (DivTrunc(ty) | Remainder(ty), [left, right]) => {
                let remainder = matches!(self, Remainder(_));
                if remainder && ty.low() == &BigInt::ZERO && ty.high() == &BigInt::from(u64::MAX) {
                    if matches!((left, right), (Value::DependentLayout(size), Value::DependentLayout(alignment))
                        if size.is_stride_of(alignment))
                    {
                        // This is a typed layout fact, not a selected
                        // numeric size or a proof about different types.
                        return one(Value::Integer(Term::constant(0)));
                    }
                }
                let compare = |left: &Value, right: &Value, relation| {
                    Some(path.fact(&integer_comparison(path, left, right, relation)?))
                };
                let zero = Value::Integer(Term::constant(0));
                let right_fixed = exact_integer_value(path, right);
                // Use only a received valid numeric domain. A possible
                // zero divisor is neither a hidden guard nor a returned value.
                if compare(right, &zero, Relation::Ne)? != super::ConditionFact::AlwaysTrue {
                    return None;
                }
                if compare(left, &zero, Relation::Eq) == Some(super::ConditionFact::AlwaysTrue) {
                    return one(zero);
                }
                if compare(left, right, Relation::Eq) == Some(super::ConditionFact::AlwaysTrue) {
                    return one(if remainder { zero } else { Value::Integer(Term::constant(1)) });
                }
                if right_fixed.is_none() {
                    if let Some((quotient, residue)) = correlated_divisor(ty, path, left, right) {
                        return one(Value::Integer(Term::constant(if remainder { residue } else { quotient })));
                    }
                }
                // A varying divisor needs no enumeration when every
                // arrival has a quotient of zero or opposite-unit quotient.
                // Compare correlated magnitudes first, then use separated
                // interval bounds if the forms do not fit a difference.
                if let (Some(lhs), Some(rhs)) = (known_magnitude(path, left), known_magnitude(path, right)) {
                    if compare(&lhs, &rhs, Relation::Lt) == Some(super::ConditionFact::AlwaysTrue) {
                        return one(if remainder { left.clone() } else { zero.clone() });
                    }
                    if ty.low() < &BigInt::ZERO && compare(&lhs, &rhs, Relation::Eq) == Some(super::ConditionFact::AlwaysTrue)
                        && compare(left, right, Relation::Ne) == Some(super::ConditionFact::AlwaysTrue)
                    {
                        return one(if remainder { zero.clone() } else { Value::Integer(Term::constant(-1)) });
                    }
                    if right_fixed.is_none() && compare(&lhs, &rhs, Relation::Le) == Some(super::ConditionFact::AlwaysTrue) {
                        // The two real magnitude corridors partition the
                        // whole path. No symbolic divisor is sampled.
                        let equal = integer_comparison(path, &lhs, &rhs, Relation::Eq)?;
                        let mut values: Vec<_> = path.refine(&equal, false).into_iter()
                            .map(|row| (row, if remainder { left.clone() } else { zero.clone() })).collect();
                        for row in path.refine(&equal, true) {
                            if remainder { values.push((row, zero.clone())); }
                            else {
                                let same_sign = integer_comparison(&row, left, right, Relation::Eq)?;
                                for (sign, quotient) in [(true, 1), (false, -1)] {
                                    values.extend(row.refine(&same_sign, sign).into_iter()
                                        .map(|path| (path, Value::Integer(Term::constant(quotient)))));
                                }
                            }
                        }
                        return Some(PurePartition { values, arithmetic_violation: Vec::new() });
                    }
                }
                if right_fixed.is_none() {
                    // An interval can certify one exact quotient even
                    // when neither argument is fixed. The remainder must
                    // still be computed from those same live operands.
                    let Some(quotient) = fixed_varying_quotient(ty, path, left, right) else {
                        if remainder {
                            if let Some(result) = first_unit_remainder(path, left, right) { return Some(result); }
                        }
                        let quotient_on = |row: &PathCondition| {
                            if remainder {
                                super::DivisorRemainder::observed(ty, row, left, right)
                                    .map(|value| Value::DivisorRemainder(std::sync::Arc::new(value)))
                            } else {
                                super::ReciprocalQuotient::observed(ty, row, left, right)
                                    .map(|value| Value::ReciprocalQuotient(std::sync::Arc::new(value)))
                            }
                        };
                        if let Some(value) = quotient_on(path) { return one(value); }
                        // The ordinary sign cut is a partition of the
                        // *existing* numerator, not a fresh magnitude or
                        // license to ignore an unmodeled quotient branch.
                        let negative = integer_comparison(path, left, &zero, Relation::Lt)?;
                        let values = [false, true].into_iter().flat_map(|sign| path.refine(&negative, sign))
                            .map(|row| { let value = quotient_on(&row)?; Some((row, value)) })
                            .collect::<Option<Vec<_>>>()?;
                        return Some(PurePartition { values, arithmetic_violation: Vec::new() });
                    };
                    if !remainder { return one(Value::Integer(Term::constant(quotient))); }
                    if quotient == BigInt::ZERO { return one(left.clone()); }
                    let (term, scale, bias) = match right {
                        Value::ScaledInteger(rhs) => (rhs.term.clone(), &rhs.scale * &quotient, &rhs.bias * &quotient),
                        _ => (as_difference(right)?, quotient, BigInt::ZERO),
                    };
                    let product = scaled_value(path, &ScaledInteger { term, scale, bias });
                    let value = difference(path, left, &product).map(|diff| difference_value(path, &diff))
                        .or_else(|| combine_scaled(path, left, &product, true).map(|rest| scaled_value(path, &rest)))?;
                    return one(value);
                }
                let right = right_fixed?;
                if right == BigInt::from(1) {
                    return one(if remainder { zero } else { left.clone() });
                }
                if right == BigInt::from(-1) && ty.low() < &BigInt::ZERO {
                    let minimum = Value::Integer(Term::constant(ty.low().clone()));
                    if compare(left, &minimum, Relation::Ne)? != super::ConditionFact::AlwaysTrue {
                        return None;
                    }
                    return one(if remainder { zero } else { match left {
                        Value::ScaledInteger(value) => scaled_value(path, &value.negated()),
                        Value::IntegerQuotient(value) => Value::IntegerQuotient(value.negated()),
                        _ => difference_value(path, &as_difference(left)?.negate()),
                    } });
                }
                if let Value::ScaledInteger(value) = left {
                    if let Some(affine) = divide_affine(path, value, &right, remainder) { return Some(affine); }
                }
                if let Value::IntegerQuotient(value) = left {
                    let modulus = BigInt::from(right.magnitude().clone());
                    if remainder && value.step() % &modulus == BigInt::ZERO {
                        let negative = value.against_constant(&BigInt::ZERO, Relation::Lt);
                        return Some(fixed_residue_remainder(path, value.offset(), &modulus, &negative));
                    }
                }
                if remainder {
                    let modulus = BigInt::from(right.magnitude().clone());
                    let negative = integer_comparison(path, left, &zero, Relation::Lt);
                    let limits = integer_bounds(path, left)?;
                    // Keep the short affine quotient case: it supplies stronger
                    // relations to the original coordinate than its periodic image.
                    let spans_multiple_quotients = limits.low.as_ref()
                        .zip(limits.high.as_ref()).is_none_or(|(low, high)| low / &right != high / &right);
                    if spans_multiple_quotients {
                        if let Some(negative) = negative {
                            let positive_lanes = super::MachineResidue::remainder(left, &modulus, false);
                            let negative_lanes = super::MachineResidue::remainder(left, &modulus, true);
                            if let (Some(positive_lanes), Some(negative_lanes)) = (positive_lanes, negative_lanes) {
                                let values = [(false, positive_lanes), (true, negative_lanes)].into_iter()
                                    .flat_map(|(sign, lanes)| path.refine(&negative, sign).into_iter()
                                        .map(move |row| (row, Value::MachineResidue(lanes.clone()))))
                                    .collect();
                                return Some(PurePartition { values, arithmetic_violation: vec![] });
                            }
                        }
                    }
                }
                if !remainder {
                    let observed = match left {
                        Value::IntegerQuotient(inner) => inner.divided(right.clone()),
                        Value::ScaledInteger(value) => super::IntegerQuotient::from_affine(value, right.clone()),
                        value => as_difference(value)
                            .and_then(|numerator| super::IntegerQuotient::new(numerator, right.clone())),
                    };
                    if let Some(quotient) = observed
                    {
                        let bounds = quotient.bounds(path);
                        let (low, high) = (bounds.low?, bounds.high?);
                        if &low >= ty.low() && &high <= ty.high() {
                            return one(if low == high { Value::Integer(Term::constant(low)) }
                                else { Value::IntegerQuotient(quotient) });
                        }
                    }
                }
                let limits = integer_bounds(path, left)?;
                let first = limits.low? / &right;
                let last = limits.high? / &right;
                if first != last { return None; }
                if remainder {
                    // Every arriving value has that same quotient, so the
                    // residual is an exact translation of the original value.
                    let delta = -(first * right);
                    one(match left {
                        Value::ScaledInteger(value) => scaled_value(path, &value.translated(delta)),
                        Value::IntegerQuotient(value) => Value::IntegerQuotient(value.translated(delta)),
                        _ => difference_value(path, &as_difference(left)?.translate(delta)),
                    })
                } else {
                    one(Value::Integer(Term::constant(first)))
                }
            }
            (IntExtend(ty) | IntTrunc(ty), [input]) => {
                let bounds = integer_bounds(path, input)?;
                if bounds.low.as_ref()? >= ty.low() && bounds.high.as_ref()? <= ty.high() {
                    return one(input.clone());
                }
                // A singleton can be reduced across arbitrary width ratios;
                // nearby symbolic ranges keep their exact wrap partitions.
                if let Some(exact) = exact_integer_value(path, input) {
                    return one(Value::Integer(wrap_constant(ty, exact)));
                }
                match input {
                    Value::ScaledInteger(value) => wrap_scaled(ty, path, value.clone()),
                    Value::IntegerQuotient(value) => wrap_quotient(ty, path, value.clone()),
                    Value::ReciprocalQuotient(value) => reciprocal_arithmetic(ty, path, value.as_ref().clone(), true),
                    Value::MachineResidue(value) => one(Value::MachineResidue(value.cast(ty)?)),
                    _ => wrap_difference(ty, path, as_difference(input)?),
                }
            }
            _ => None,
        }
    }
}

/// Fixed low bits are a consequence of an exact integer residue, not
/// the endpoints of its interval. Replacing those bits only translates
/// that carrier and never creates an independent input.
fn bitwise_fixed_low_lanes(
    path: &PathCondition, op: BinaryOperator, ty: &IntegerType, mask: &BigInt, source: &Value,
) -> Option<Value> {
    if mask < &BigInt::ZERO || mask > ty.high() { return None; }
    let step;
    let (divisor, bias) = match source {
        Value::ScaledInteger(value) => (&value.scale, &value.bias),
        Value::IntegerQuotient(value) => (value.step(), value.offset()),
        Value::MachineResidue(value) if value.same_type(ty) => {
            step = value.wrapping_step();
            (&step, value.phase())
        }
        _ => return None,
    };
    if mask.bits() > divisor.magnitude().trailing_zeros()? { return None; }
    let selected = bias & mask;
    let shift = match op {
        BinaryOperator::BitAnd => return Some(Value::Integer(Term::constant(selected))),
        BinaryOperator::BitOr => mask - selected,
        BinaryOperator::BitXor => mask - selected * 2_u8,
        _ => return None,
    };
    Some(match source {
        Value::ScaledInteger(value) => scaled_value(path, &value.translated(shift)),
        Value::IntegerQuotient(value) => Value::IntegerQuotient(value.translated(shift)),
        Value::MachineResidue(value) => Value::MachineResidue(value.translated(shift)),
        _ => return None,
    })
}

/// If every potentially varying bit is kept, cleared, or inverted together,
/// the result is exactly a translation, a constant, or a reflection of the
/// original value. Only the interval's fixed prefix is inspected.
fn bitwise_same_prefix(
    path: &PathCondition, op: BinaryOperator, ty: &IntegerType, fixed: &BigInt, source: &Value,
) -> Option<Value> {
    use BinaryOperator::{BitAnd, BitOr, BitXor};
    let bounds = integer_bounds(path, source)?;
    let (low, high) = (bounds.low?, bounds.high?);
    if &low < ty.low() || &high > ty.high() || fixed < ty.low() || fixed > ty.high()
        || (low < BigInt::ZERO && high >= BigInt::ZERO) {
        return None;
    }
    let modulus = ty.high() - ty.low() + BigInt::from(1);
    let unsigned = |v: &BigInt| if v < &BigInt::ZERO { v + &modulus } else { v.clone() };
    let (least, greatest, fixed) = (unsigned(&low), unsigned(&high), unsigned(fixed));
    let span = usize::try_from((&least ^ &greatest).bits()).ok()?;
    let varying = (BigInt::from(1) << span) - BigInt::from(1);
    let changed = &fixed & &varying;
    let keep = match op {
        BitAnd if changed == varying => true,
        BitOr | BitXor if changed == BigInt::ZERO => true,
        _ => false,
    };
    let constant = match op {
        BitAnd if changed == BigInt::ZERO => true,
        BitOr if changed == varying => true,
        _ => false,
    };
    let invert = op == BitXor && changed == varying;
    if !keep && !constant && !invert { return None; }
    let transformed = match op {
        BitAnd => least & fixed, BitOr => least | fixed, BitXor => least ^ fixed,
        _ => return None,
    };
    let transformed = wrap_constant(ty, transformed);
    let exact = transformed.exact_constant()?;
    if constant { return Some(Value::Integer(transformed)); }
    let translation = if keep { exact - &low } else { exact + &low };
    Some(match source {
        Value::ScaledInteger(value) => {
            let value = if keep { value.clone() } else { value.negated() };
            scaled_value(path, &value.translated(translation))
        }
        Value::IntegerQuotient(value) => {
            let value = if keep { value.clone() } else { value.negated() };
            Value::IntegerQuotient(value.translated(translation))
        }
        _ => {
            let input = as_difference(source)?;
            let output = if keep { input } else { input.negate() };
            difference_value(path, &output.translate(translation))
        }
    })
}

pub(super) fn as_difference(value: &Value) -> Option<Difference> {
    match value {
        Value::Integer(term) => Some(Difference::new(term.clone(), Term::constant(0))),
        Value::IntegerDifference(term) => Some(term.clone()),
        _ => None,
    }
}

pub(super) fn integer_comparison(path: &PathCondition, left: &Value, right: &Value, relation: Relation)
    -> Option<Condition>
{
    if matches!(left, Value::DivisorMultiple(_)) || matches!(right, Value::DivisorMultiple(_)) {
        if matches!((left, right), (Value::DivisorMultiple(a), Value::DivisorMultiple(b)) if a == b) {
            return Some(Condition::Constant(matches!(relation, Relation::Eq | Relation::Le | Relation::Ge)));
        }
        if let Value::DivisorMultiple(value) = left {
            if let Some(test) = value.against(path, right, relation) { return Some(test); }
        }
        if let Value::DivisorMultiple(value) = right {
            if let Some(test) = value.against(path, left, super::scalar_order::reverse_relation(relation)) {
                return Some(test);
            }
        }
        let (a, b) = (integer_bounds(path, left)?, integer_bounds(path, right)?);
        return super::IntegerBounds {
            low: a.low.zip(b.high).map(|(x, y)| x - y),
            high: a.high.zip(b.low).map(|(x, y)| x - y),
        }.decide_zero(relation).map(Condition::Constant);
    }
    if matches!(left, Value::DivisorRemainder(_)) || matches!(right, Value::DivisorRemainder(_)) {
        if matches!((left, right), (Value::DivisorRemainder(a), Value::DivisorRemainder(b)) if a.same_division_on(b, path)) {
            return Some(Condition::Constant(matches!(relation, Relation::Eq | Relation::Le | Relation::Ge)));
        }
        if let Value::DivisorRemainder(value) = left {
            if let Some(test) = value.against(path, right, relation) { return Some(test); }
        }
        if let Value::DivisorRemainder(value) = right {
            if let Some(test) = value.against(path, left, super::scalar_order::reverse_relation(relation)) { return Some(test); }
        }
        let (a, b) = (integer_bounds(path, left)?, integer_bounds(path, right)?);
        return super::IntegerBounds {
            low: a.low.zip(b.high).map(|(x, y)| x - y),
            high: a.high.zip(b.low).map(|(x, y)| x - y),
        }.decide_zero(relation).map(Condition::Constant);
    }
    if matches!(left, Value::ReciprocalQuotient(_)) || matches!(right, Value::ReciprocalQuotient(_)) {
        if let (Value::ReciprocalQuotient(a), Value::ReciprocalQuotient(b)) = (left, right) {
            if a == b { return Some(Condition::Constant(matches!(relation, Relation::Eq | Relation::Le | Relation::Ge))); }
            if let Some(test) = a.compare_related(path, b, relation) { return Some(test); }
        }
        if let Value::ReciprocalQuotient(quotient) = left {
            if let Some(point) = exact_integer_value(path, right) {
                return quotient.compare_constant(path, &point, relation);
            }
            if let Some(test) = quotient.compare_matching_factor(path, right, super::scalar_order::reverse_relation(relation)) {
                return Some(test);
            }
        }
        if let Value::ReciprocalQuotient(quotient) = right {
            if let Some(point) = exact_integer_value(path, left) {
                return quotient.compare_constant(path, &point, super::scalar_order::reverse_relation(relation));
            }
            if let Some(test) = quotient.compare_matching_factor(path, left, relation) { return Some(test); }
        }
        let (a, b) = (integer_bounds(path, left)?, integer_bounds(path, right)?);
        return super::IntegerBounds {
            low: a.low.zip(b.high).map(|(x, y)| x - y),
            high: a.high.zip(b.low).map(|(x, y)| x - y),
        }.decide_zero(relation).map(Condition::Constant);
    }
    if matches!(left, Value::IntegerProduct(_)) || matches!(right, Value::IntegerProduct(_)) {
        if let (Value::IntegerProduct(a), Value::IntegerProduct(b)) = (left, right) {
            if a.same_product(path, b) {
                return Some(Condition::Constant(matches!(relation, Relation::Eq | Relation::Le | Relation::Ge)));
            }
            if let Some(test) = a.compare_squares(path, b, relation) { return Some(test); }
        }
        for (product, point, relation) in [(left, right, relation),
            (right, left, super::scalar_order::reverse_relation(relation))]
        {
            if let Value::IntegerProduct(product) = product {
                if matches!(point, Value::IntegerProduct(_)) { continue; }
                let Some(point) = exact_integer_value(path, point) else { continue; };
                if let Some(test) = product.compare_congruence(&point, relation)
                    .or_else(|| product.square_against_constant(path, &point, relation))
                { return Some(test); }
                if point == BigInt::ZERO && matches!(relation, Relation::Eq | Relation::Ne) {
                    if let Some(zero) = product.zero_condition(path) {
                        return Some(if relation == Relation::Eq { zero } else { Condition::Not(Box::new(zero)) });
                    }
                }
            }
        }
        let affine = |value: &Value| match value {
            Value::IntegerProduct(product) => product.affine_on(path),
            _ => None,
        };
        let lhs = affine(left);
        let rhs = affine(right);
        let fully_affine = (lhs.is_some() || rhs.is_some())
            && !(matches!(left, Value::IntegerProduct(_)) && lhs.is_none())
            && !(matches!(right, Value::IntegerProduct(_)) && rhs.is_none());
        if fully_affine {
            if let Some(test) = integer_comparison(path, lhs.as_ref().unwrap_or(left), rhs.as_ref().unwrap_or(right), relation) {
                return Some(test);
            }
        }
        let left = integer_bounds(path, left)?;
        let right = integer_bounds(path, right)?;
        return super::IntegerBounds {
            low: left.low.zip(right.high).map(|(a, b)| a - b),
            high: left.high.zip(right.low).map(|(a, b)| a - b),
        }.decide_zero(relation).map(Condition::Constant);
    }
    if matches!(left, Value::MachineResidue(_)) || matches!(right, Value::MachineResidue(_)) {
        return super::MachineResidue::compare(path, left, right, relation);
    }
    if matches!(left, Value::IntegerQuotient(_)) || matches!(right, Value::IntegerQuotient(_)) {
        return super::IntegerQuotient::compare(path, left, right, relation);
    }
    if matches!(left, Value::FloatIntegerProjection(_)) || matches!(right, Value::FloatIntegerProjection(_)) {
        return super::FloatIntegerProjection::compare(path, left, right, relation);
    }
    if matches!(left, Value::DependentLayout(_)) || matches!(right, Value::DependentLayout(_)) {
        if matches!((left, right), (Value::DependentLayout(a), Value::DependentLayout(b)) if a == b) {
            return Some(Condition::Constant(matches!(relation, Relation::Eq | Relation::Le | Relation::Ge)));
        }
        if let (Value::DependentLayout(a), Value::DependentLayout(b)) = (left, right) {
            if a.shares_observation(b) && matches!(relation, Relation::Eq | Relation::Ne) {
                // Distinct modular offsets of one value can never coincide.
                return Some(Condition::Constant(relation == Relation::Ne));
            }
        }
        let bounds = |value: &Value| match value {
            Value::DependentLayout(layout) => Some(layout.comparison_bounds()),
            value => integer_bounds(path, value),
        };
        let a = bounds(left)?;
        let b = bounds(right)?;
        return super::IntegerBounds {
            low: a.low.zip(b.high).map(|(left, right)| left - right),
            high: a.high.zip(b.low).map(|(left, right)| left - right),
        }.decide_zero(relation).map(Condition::Constant);
    }
    if matches!(relation, Relation::Eq | Relation::Ne) {
        if let (Value::ScaledInteger(a), Value::ScaledInteger(b)) = (left, right) {
            if a.incompatible_residue(b) { return Some(Condition::Constant(relation == Relation::Ne)); }
        }
    }
    if matches!(left, Value::ScaledInteger(_)) || matches!(right, Value::ScaledInteger(_)) {
        if let Some(delta) = combine_scaled(path, left, right, true) {
            return Some(delta.compare_to(&BigInt::ZERO, relation));
        }
    }
    match (left, right) {
        (Value::ScaledInteger(left), Value::ScaledInteger(right)) if left.scale == right.scale => {
            if let Some(term) = difference(path, &Value::IntegerDifference(left.term.clone()),
                &Value::IntegerDifference(right.term.clone()))
            {
                return Some(super::scaled_integer::compare_scaled(
                    term, left.scale.clone(), &left.bias - &right.bias, relation));
            }
        }
        (Value::ScaledInteger(scaled), _) => {
            if let Some(point) = exact_integer_value(path, right) { return Some(scaled.compare_to(&point, relation)); }
        }
        (_, Value::ScaledInteger(scaled)) => {
            if let Some(point) = exact_integer_value(path, left) {
                let reverse = match relation {
                    Relation::Lt => Relation::Gt, Relation::Le => Relation::Ge,
                    Relation::Gt => Relation::Lt, Relation::Ge => Relation::Le, same => same,
                };
                return Some(scaled.compare_to(&point, reverse));
            }
        }
        _ => (),
    }
    if matches!(left, Value::ScaledInteger(_)) || matches!(right, Value::ScaledInteger(_)) {
        let lhs = integer_bounds(path, left)?;
        let rhs = integer_bounds(path, right)?;
        return super::IntegerBounds {
            low: lhs.low.zip(rhs.high).map(|(left, right)| left - right),
            high: lhs.high.zip(rhs.low).map(|(left, right)| left - right),
        }.decide_zero(relation).map(Condition::Constant);
    }
    if let Some(exact) = difference(path, left, right) {
        return Some(Condition::Compare(exact, relation));
    }
    if let Some(exact) = combine_scaled(path, left, right, true) {
        return Some(exact.compare_to(&BigInt::ZERO, relation));
    }
    let left = as_difference(left)?;
    let right = as_difference(right)?;
    // (a-b) - (c-d) can be bounded either directly or as
    // (a-c) + (d-b). Use both facts from the same arrival, and decide
    // only when a bound is sufficient. Nothing is added to the DBM.
    let enclosure = |p: Difference, q: Difference| {
        let p = path.integers().difference_bounds(&p);
        let q = path.integers().difference_bounds(&q);
        (p.low.zip(q.low).map(|(a, b)| a + b), p.high.zip(q.high).map(|(a, b)| a + b))
    };
    let (direct_low, direct_high) = enclosure(left.clone(), right.negate());
    let (cross_low, cross_high) = enclosure(Difference::new(left.left, right.left),
        Difference::new(right.right, left.right));
    let low = direct_low.into_iter().chain(cross_low).max();
    let high = direct_high.into_iter().chain(cross_high).min();
    super::IntegerBounds { low, high }.decide_zero(relation).map(Condition::Constant)
}

fn known_magnitude(path: &PathCondition, value: &Value) -> Option<Value> {
    let bounds = integer_bounds(path, value)?;
    if bounds.low? >= BigInt::ZERO { return Some(value.clone()); }
    if bounds.high? > BigInt::ZERO { return None; }
    Some(match value {
        Value::ScaledInteger(value) => scaled_value(path, &value.negated()),
        Value::IntegerQuotient(value) => Value::IntegerQuotient(value.negated()),
        _ => difference_value(path, &as_difference(value)?.negate()),
    })
}

/// The exact arithmetic range can constrain the quotient to zero or
/// one without telling us which. Split only on the actual order of the
/// existing numerator and divisor and retain the correct remainder.
fn first_unit_remainder(path: &PathCondition, left: &Value, right: &Value) -> Option<PurePartition> {
    let lhs = integer_bounds(path, left)?;
    let rhs = integer_bounds(path, right)?;
    let (lhs_low, lhs_high, rhs_low, rhs_high) = (lhs.low?, lhs.high?, rhs.low?, rhs.high?);
    let (max_dividend, min_divisor, ordering) = if lhs_low >= BigInt::ZERO && rhs_low > BigInt::ZERO {
        (lhs_high, rhs_low, Relation::Ge)
    } else if lhs_high < BigInt::ZERO && rhs_high < BigInt::ZERO {
        (-lhs_low, -rhs_high, Relation::Le)
    } else { return None; };
    if max_dividend >= min_divisor * 2_u8 { return None; }
    let unit = integer_comparison(path, left, right, ordering)?;
    let mut values: Vec<_> = path.refine(&unit, false).into_iter().map(|row| (row, left.clone())).collect();
    for row in path.refine(&unit, true) {
        let rest = difference(&row, left, right).map(|diff| difference_value(&row, &diff))
            .or_else(|| combine_scaled(&row, left, right, true).map(|rest| scaled_value(&row, &rest)))?;
        values.push((row, rest));
    }
    Some(PurePartition { values, arithmetic_violation: Vec::new() })
}

/// An enclosing magnitude interval can prove a *single* quotient
/// without enumerating either operand or assuming correlation between them.
fn fixed_varying_quotient(ty: &IntegerType, path: &PathCondition, left: &Value, right: &Value) -> Option<BigInt> {
    let signs = |value: &Value| {
        use super::IntegerBounds;
        let IntegerBounds { low, high } = integer_bounds(path, value)?;
        let (low, high) = (low?, high?);
        if low >= BigInt::ZERO { Some((false, low, high)) }
        else if high < BigInt::ZERO { Some((true, -high, -low)) }
        else { None }
    };
    let (left_negative, left_low, left_high) = signs(left)?;
    let (right_negative, right_low, right_high) = signs(right)?;
    if right_low <= BigInt::ZERO { return None; }
    let smallest = left_low / right_high;
    if smallest != left_high / right_low { return None; }
    let quotient = if left_negative != right_negative { -smallest } else { smallest };
    (&quotient >= ty.low() && &quotient <= ty.high()).then_some(quotient)
}

/// A positive contiguous mask selects an actual bit run. Arithmetic floor
/// reduces the original signed coordinate before the low Euclidean residue;
/// using signed truncating division here would lose negative inputs.
fn contiguous_bit_run(path: &PathCondition, ty: &IntegerType, mask: &BigInt, input: &Value)
    -> Option<PurePartition>
{
    if mask <= &BigInt::ZERO || mask > ty.high() { return None; }
    let offset = usize::try_from(mask.magnitude().trailing_zeros()?).ok()?;
    let low_mask = mask >> offset;
    let period = &low_mask + 1_u8;
    if (&low_mask & &period) != BigInt::ZERO { return None; }
    let factor = BigInt::from(1_u8) << offset;
    let shifted = if offset == 0 {
        PurePartition { values: vec![(path.clone(), input.clone())], arithmetic_violation: Vec::new() }
    } else {
        shifts(path, BinaryOperator::ShiftRight, ty, input, &Value::Integer(Term::constant(offset)))?
    };
    let mut values = Vec::with_capacity(shifted.values.len());
    for (row, value) in shifted.values {
        let masked = if let Some(exact) = exact_integer_value(&row, &value) {
            Value::Integer(Term::constant((exact & &low_mask) * &factor))
        } else {
            let selected = super::MachineResidue::remainder(&value, &period, false)?;
            Value::MachineResidue(if offset == 0 { selected }
                else { selected.affine_image(&factor, &BigInt::ZERO)? })
        };
        values.push((row, masked));
    }
    Some(PurePartition { values, arithmetic_violation: shifted.arithmetic_violation })
}

fn shifts(path: &PathCondition, operator: BinaryOperator, ty: &IntegerType,
    left: &Value, right: &Value) -> Option<PurePartition>
{
    // This bounds the cases by the language's machine shift width, not by
    // an analysis quota or the full (up to 128-bit) count value domain.
    let width = usize::try_from((ty.high() - ty.low() + 1_u8).bits()).ok()?.checked_sub(1)?;
    let count = integer_bounds(path, right)?;
    let max_count = BigInt::from(width.checked_sub(1)?);
    let mut rows = PurePartition::default();
    let allowed = match (count.low.as_ref(), count.high.as_ref()) {
        (Some(low), Some(high)) if low >= &BigInt::ZERO && high <= &max_count => vec![path.clone()],
        _ => {
            let integer = |value| Value::Integer(Term::constant(value));
            let valid = Condition::And(
                Box::new(integer_comparison(path, right, &integer(BigInt::ZERO), Relation::Ge)?),
                Box::new(integer_comparison(path, right, &integer(max_count.clone()), Relation::Le)?),
            );
            // An out-of-range mechanical operation supplies no value.
            // Keep its paths pending for the ordinary authored std policy;
            // this is not itself a requirement or a runtime check.
            rows.arithmetic_violation = path.refine(&valid, false);
            path.refine(&valid, true)
        }
    };
    // With no legal arrival there is no mechanical result at all.
    // The caller keeps this entire state unresolved without an authored
    // std verdict, as it did before mixed legal lanes became observable.
    if allowed.is_empty() { return None; }
    for arrival in allowed {
        let bounds = integer_bounds(&arrival, right)?;
        let low = usize::try_from(bounds.low.unwrap_or_default().max(BigInt::ZERO)).ok()?;
        let high = usize::try_from(bounds.high.unwrap_or_else(|| max_count.clone()).min(max_count.clone())).ok()?;
        for count in low..=high {
            let selected = integer_comparison(&arrival, right, &Value::Integer(Term::constant(count)), Relation::Eq)?;
            for path in arrival.refine(&selected, true) {
                if count != 0 && operator == BinaryOperator::ShiftLeft {
                    let factor = Value::Integer(Term::constant(BigInt::from(1) << count));
                    rows.values.extend(PureOp::MulWrapping(ty.clone()).transfer(&path, &[left.clone(), factor])?.values);
                    continue;
                }
                let value = if count == 0 {
                    left.clone()
                } else {
                    let value = match operator {
                        BinaryOperator::ShiftRight => {
                            let bounds = integer_bounds(&path, left)?;
                            let (min, max) = (bounds.low? >> count, bounds.high? >> count);
                            if min == max { min } else {
                                let divisor = BigInt::from(1_u8) << count;
                                match left {
                                    Value::IntegerQuotient(quotient) =>
                                        rows.values.extend(quotient.floor_again(&path, divisor)?.into_iter()
                                            .map(|(path, floor)| (path, Value::IntegerQuotient(floor)))),
                                    Value::MachineResidue(image) =>
                                        rows.values.push((path, Value::MachineResidue(image.shift_right_aligned(&divisor)?))),
                                    Value::ScaledInteger(affine) if &affine.scale % &divisor == BigInt::ZERO => {
                                        let fractional = ((&affine.bias % &divisor) + &divisor) % &divisor;
                                        let floor = ScaledInteger { term: affine.term.clone(), scale: &affine.scale / &divisor,
                                            bias: (&affine.bias - fractional) / divisor };
                                        let value = scaled_value(&path, &floor);
                                        rows.values.push((path, value));
                                    }
                                    Value::ScaledInteger(affine) => {
                                        let floor = super::IntegerQuotient::floor_affine(affine, divisor)?;
                                        rows.values.push((path, Value::IntegerQuotient(floor)));
                                    }
                                    _ => {
                                        let floor = super::IntegerQuotient::floor(as_difference(left)?, divisor)?;
                                        rows.values.push((path, Value::IntegerQuotient(floor)));
                                    }
                                }
                                continue;
                            }
                        }
                        _ => return None,
                    };
                    Value::Integer(wrap_constant(ty, value))
                };
                rows.values.push((path, value));
            }
        }
    }
    Some(rows)
}

pub(super) fn integer_bounds(path: &PathCondition, value: &Value) -> Option<super::IntegerBounds> {
    match value {
        Value::Integer(term) => Some(path.integers().bounds(term)),
        Value::IntegerDifference(term) => Some(path.integers().difference_bounds(term)),
        Value::IntegerQuotient(value) => Some(value.bounds(path)),
        Value::IntegerProduct(value) => value.bounds(path),
        Value::ReciprocalQuotient(value) => value.bounds(path),
        Value::DivisorRemainder(value) => value.bounds(path),
        Value::DivisorMultiple(value) => value.bounds(path),
        Value::MachineResidue(value) => Some(value.bounds(path)),
        Value::ScaledInteger(value) => Some(value.bounds(path)),
        Value::FloatIntegerProjection(value) => value.bounds(path),
        _ => None,
    }
}

/// Reflect a mathematical observation coordinate, not a Wosy machine
/// integer. The consuming float conversion still checks its own domain.
pub(super) fn reflected_integer_relation(path: &PathCondition, value: &Value) -> Option<Value> {
    Some(match value {
        Value::ScaledInteger(scaled) => scaled_value(path, &scaled.negated()),
        _ => difference_value(path, &as_difference(value)?.negate()),
    })
}

/// Bounds on lhs-rhs in mathematical integers, not a typed subtraction.
pub(super) fn integer_separation(path: &PathCondition, left: &Value, right: &Value)
    -> Option<super::IntegerBounds>
{
    if let Some(delta) = difference(path, left, right) {
        return Some(path.integers().difference_bounds(&delta));
    }
    Some(combine_scaled(path, left, right, true)?.bounds(path))
}

pub(super) fn exact_integer_value(path: &PathCondition, value: &Value) -> Option<BigInt> {
    let bounds = integer_bounds(path, value)?;
    let low = bounds.low?;
    (bounds.high? == low).then_some(low)
}

/// Coerce a typed coordinate into a consumer that needs one DBM term.
/// Keep an existing symbolic term. For another carrier only an exact
/// singleton on the live path may become an index/extent constant.
pub(super) fn coordinate_term(path: &PathCondition, value: &Value) -> Option<Term> {
    match value {
        Value::Integer(term) => Some(term.clone()),
        _ => exact_integer_value(path, value).map(Term::constant),
    }
}

fn sum(path: &PathCondition, left: &Value, right: &Value) -> Option<Difference> {
    // Reuse the same exact cancellation and DBM relation as subtraction
    // rather than de-correlating two interval endpoints.
    difference(path, left, &Value::IntegerDifference(as_difference(right)?.negate()))
}

fn difference(path: &PathCondition, left: &Value, right: &Value) -> Option<Difference> {
    if let (Value::Integer(left), Value::Integer(right)) = (left, right) {
        return Some(Difference::new(left.clone(), right.clone()));
    }
    let lhs = as_difference(left)?;
    let rhs = as_difference(right)?;
    if let Some(value) = exact_integer_value(path, right) {
        return Some(lhs.translate(-value));
    }
    if let Some(value) = exact_integer_value(path, left) {
        return Some(rhs.negate().translate(value));
    }
    // Cancellation of a common term is exact even when neither original
    // value is concrete. Other sums remain open, not guessed as intervals.
    {
        let shared_positive = path.integers().difference_bounds(&Difference::new(lhs.left.clone(), rhs.left.clone()));
        if let Some(offset) = shared_positive.low.filter(|low| Some(low) == shared_positive.high.as_ref()) {
            return Some(Difference::new(rhs.right.translate(offset), lhs.right));
        }
        let shared_negative = path.integers().difference_bounds(&Difference::new(rhs.right.clone(), lhs.right.clone()));
        if let Some(offset) = shared_negative.low.filter(|low| Some(low) == shared_negative.high.as_ref()) {
            return Some(Difference::new(lhs.left.translate(offset), rhs.left));
        }
    }
    None
}

pub(super) fn difference_value(path: &PathCondition, difference: &Difference) -> Value {
    let bounds = path.integers().difference_bounds(difference);
    if let Some(constant) = bounds.low.filter(|low| Some(low) == bounds.high.as_ref()) {
        return Value::Integer(Term::constant(constant));
    }
    if let Some(constant) = exact(path, &difference.right) {
        return Value::Integer(difference.left.translate(-constant));
    }
    Value::IntegerDifference(difference.clone())
}

fn affine(value: &Value) -> Option<ScaledInteger> {
    match value {
        Value::ScaledInteger(value) => Some(value.clone()),
        _ => Some(ScaledInteger { term: as_difference(value)?, scale: 1.into(), bias: 0.into() }),
    }
}

/// Difference between two affine coordinates, only when their two
/// corresponding endpoints have proved singleton displacements.
fn affine_displacement(path: &PathCondition, from: &Difference, to: &Difference) -> Option<BigInt> {
    let delta = |a: &Term, b: &Term| {
        exact_integer_value(path, &Value::IntegerDifference(Difference::new(a.clone(), b.clone())))
    };
    Some(delta(&from.left, &to.left)? - delta(&from.right, &to.right)?)
}

fn correlated_divisor(ty: &IntegerType, path: &PathCondition, left: &Value, right: &Value)
    -> Option<(BigInt, BigInt)>
{
    let (lhs, rhs) = (affine(left)?, affine(right)?);
    let (scale, displacement) = if let Some(offset) = affine_displacement(path, &rhs.term, &lhs.term) {
        (rhs.scale.clone(), offset)
    } else {
        (-&rhs.scale, affine_displacement(path, &rhs.term, &lhs.term.negate())?)
    };
    if scale == BigInt::ZERO || &lhs.scale % &scale != BigInt::ZERO { return None; }
    let quotient = &lhs.scale / scale;
    let offset = rhs.bias + rhs.scale * displacement;
    let residue = lhs.bias - &quotient * offset;
    if [&quotient, &residue].into_iter().any(|value| value < ty.low() || value > ty.high()) { return None; }
    if residue != BigInt::ZERO {
        // A mathematical identity alone is insufficient for truncation:
        // the residual must have the correct sign and a smaller magnitude.
        let sign = if residue > BigInt::ZERO { Relation::Gt } else { Relation::Lt };
        let zero = Value::Integer(Term::constant(0));
        let accepts = |left: &Value, right: &Value, relation|
            integer_comparison(path, left, right, relation)
                .is_some_and(|condition| path.fact(&condition) == super::ConditionFact::AlwaysTrue);
        if !accepts(left, &zero, sign) { return None; }
        let magnitude = known_magnitude(path, right)?;
        let residual_magnitude = Value::Integer(Term::constant(BigInt::from(residue.magnitude().clone())));
        if !accepts(&magnitude, &residual_magnitude, Relation::Gt) { return None; }
    }
    Some((quotient, residue))
}

fn combine_scaled(path: &PathCondition, left: &Value, right: &Value, subtract: bool) -> Option<ScaledInteger> {
    let left_exact = exact_integer_value(path, left);
    let right_exact = exact_integer_value(path, right);
    let lhs = affine(left)?;
    let rhs = affine(right)?;
    let rhs = if subtract { rhs.negated() } else { rhs };
    if let Some(offset) = right_exact {
        return Some(lhs.translated(if subtract { -offset } else { offset }));
    }
    if let Some(offset) = left_exact { return Some(rhs.translated(offset)); }

    // Express the second coordinate in terms of the first only when each
    // DBM difference is a singleton. Equal ranges alone do not correlate
    // two inputs; e.g. independent u8 variables cannot be treated as 2*x.
    let shift = |base: &Difference| affine_displacement(path, &rhs.term, base);
    let (scale, bias) = if let Some(delta) = shift(&lhs.term) {
        (&lhs.scale + &rhs.scale, &lhs.bias + &rhs.bias + &rhs.scale * delta)
    } else {
        let delta = shift(&lhs.term.negate())?;
        (&lhs.scale - &rhs.scale, &lhs.bias + &rhs.bias + &rhs.scale * delta)
    };
    Some(ScaledInteger { term: lhs.term, scale, bias })
}

/// Divide an affine value without enumerating the input. If the varying
/// coefficient is a multiple of the divisor, only the fixed remainder and
/// the sign of the actual numerator determine truncation.
/// A fixed residue keeps the sign of its dividend, independently of
/// the sign of its divisor and the carrier that established the residue.
fn fixed_residue_remainder(
    path: &PathCondition, offset: &BigInt, modulus: &BigInt, negative: &Condition,
) -> PurePartition {
    let residue = ((offset % modulus) + modulus) % modulus;
    let values = if residue == BigInt::ZERO {
        vec![(path.clone(), Value::Integer(Term::constant(0)))]
    } else {
        [false, true].into_iter().flat_map(|sign| {
            let value = if sign { &residue - modulus } else { residue.clone() };
            path.refine(negative, sign).into_iter().map(move |path|
                (path, Value::Integer(Term::constant(value.clone()))))
        }).collect()
    };
    PurePartition { values, arithmetic_violation: Vec::new() }
}

fn divide_affine(
    path: &PathCondition, value: &ScaledInteger, divisor: &BigInt, remainder: bool,
) -> Option<PurePartition> {
    let negative_divisor = divisor < &BigInt::ZERO;
    let magnitude = if negative_divisor { -divisor } else { divisor.clone() };
    if &value.scale % &magnitude != BigInt::ZERO { return None; }
    if remainder {
        let negative = value.compare_to(&BigInt::ZERO, Relation::Lt);
        return Some(fixed_residue_remainder(path, &value.bias, &magnitude, &negative));
    }
    let residue = ((&value.bias % &magnitude) + &magnitude) % &magnitude;
    let floor = ScaledInteger {
        term: value.term.clone(), scale: &value.scale / &magnitude, bias: (&value.bias - &residue) / &magnitude,
    };
    let result = |row: &PathCondition, correction: bool| {
        let truncated = if correction { floor.translated(1.into()) } else { floor.clone() };
        let truncated = if negative_divisor { truncated.negated() } else { truncated };
        scaled_value(row, &truncated)
    };
    let values = if residue == BigInt::ZERO {
        vec![(path.clone(), result(path, false))]
    } else {
        let negative_numerator = value.compare_to(&BigInt::ZERO, Relation::Lt);
        [false, true].into_iter().flat_map(|negative| {
            let result = &result;
            path.refine(&negative_numerator, negative).into_iter().map(move |row| {
                let value = result(&row, negative);
                (row, value)
            })
        }).collect()
    };
    Some(PurePartition { values, arithmetic_violation: vec![] })
}

pub(super) fn single_machine_wrap_shift(ty: &IntegerType, bounds: &super::IntegerBounds) -> Option<BigInt> {
    let period = ty.high() - ty.low() + 1_u8;
    let band = |value: &BigInt| super::scaled_integer::floor_quotient(value - ty.low(), &period);
    let first = band(bounds.low.as_ref()?);
    (first == band(bounds.high.as_ref()?)).then(|| first * period)
}

fn reciprocal_arithmetic(ty: &IntegerType, path: &PathCondition, value: super::ReciprocalQuotient, wraps: bool)
    -> Option<PurePartition>
{
    if wraps {
        use super::ReciprocalQuotient;
        return wrap_monotone_integer(ty, path, value, ReciprocalQuotient::bounds,
            ReciprocalQuotient::translated, ReciprocalQuotient::compare_constant,
            |_, value| Value::ReciprocalQuotient(std::sync::Arc::new(value.clone())));
    }
    let invalid = Condition::Or(
        Box::new(value.compare_constant(path, ty.low(), Relation::Lt)?),
        Box::new(value.compare_constant(path, ty.high(), Relation::Gt)?),
    );
    let value = std::sync::Arc::new(value);
    Some(PurePartition {
        values: path.refine(&invalid, false).into_iter().map(|row|
            (row, Value::ReciprocalQuotient(std::sync::Arc::clone(&value)))).collect(),
        arithmetic_violation: path.refine(&invalid, true),
    })
}

fn wrap_scaled(ty: &IntegerType, path: &PathCondition, mut scaled: ScaledInteger) -> Option<PurePartition> {
    let cardinality = ty.high() - ty.low() + 1_u8;
    // A coefficient or offset shift by the machine period preserves the
    // value for every integral input. Normalize before counting bands:
    // e.g. (2^128 - 1) * x is exactly -x mod 2^128, not 2^128 bands.
    scaled.scale = centered_modulo(&scaled.scale, &cardinality);
    scaled.bias = centered_modulo(&scaled.bias, &cardinality);
    let narrow_bands = wrap_monotone_integer(ty, path, scaled.clone(), |value, row| Some(value.bounds(row)),
        ScaledInteger::translated, |value, _, point, relation| Some(value.compare_to(point, relation)), scaled_value);
    Some(narrow_bands.unwrap_or_else(|| PurePartition {
        values: vec![(path.clone(), Value::MachineResidue(super::MachineResidue::new(ty, scaled)))],
        arithmetic_violation: Vec::new(),
    }))
}

fn checked_quotient(ty: &IntegerType, path: &PathCondition, quotient: super::IntegerQuotient) -> PurePartition {
    let invalid = Condition::Or(
        Box::new(quotient.against_constant(ty.low(), Relation::Lt)),
        Box::new(quotient.against_constant(ty.high(), Relation::Gt)),
    );
    PurePartition {
        values: path.refine(&invalid, false).into_iter().map(|path| (path, Value::IntegerQuotient(quotient.clone()))).collect(),
        arithmetic_violation: path.refine(&invalid, true),
    }
}

fn centered_modulo(value: &BigInt, cardinality: &BigInt) -> BigInt {
    let residue = ((value % cardinality) + cardinality) % cardinality;
    if &residue * 2_u8 > *cardinality { residue - cardinality } else { residue }
}

fn wrap_quotient(ty: &IntegerType, path: &PathCondition, quotient: super::IntegerQuotient) -> Option<PurePartition> {
    use super::IntegerQuotient;
    let cardinality = ty.high() - ty.low() + 1_u8;
    let (basis, step, offset) = quotient.affine_parts();
    let step = centered_modulo(step, &cardinality);
    let offset = centered_modulo(offset, &cardinality);
    let Some(quotient) = basis.scaled(&step) else {
        return Some(PurePartition {
            values: vec![(path.clone(), Value::Integer(wrap_constant(ty, offset)))],
            arithmetic_violation: Vec::new(),
        });
    };
    let quotient = quotient.translated(offset);
    let narrow_bands = wrap_monotone_integer(ty, path, quotient.clone(), |value, row| Some(value.bounds(row)),
        IntegerQuotient::translated, |value, _, point, relation| Some(value.against_constant(point, relation)),
        |_, value| Value::IntegerQuotient(value.clone()));
    Some(narrow_bands.unwrap_or_else(|| PurePartition {
        values: vec![(path.clone(), Value::MachineResidue(super::MachineResidue::from_quotient(ty, &quotient)))],
        arithmetic_violation: Vec::new(),
    }))
}

// Wrap after partitioning the original numeric coordinate. Both scalar
// affine values and observed quotients keep their relationship to input.
fn wrap_monotone_integer<T>(
    ty: &IntegerType,
    path: &PathCondition,
    expression: T,
    bounds: impl Fn(&T, &PathCondition) -> Option<super::IntegerBounds>,
    translate: impl Fn(&T, BigInt) -> T,
    compare: impl Fn(&T, &PathCondition, &BigInt, Relation) -> Option<Condition>,
    observed: impl Fn(&PathCondition, &T) -> Value,
) -> Option<PurePartition> {
    let cardinality = ty.high() - ty.low() + 1_u8;
    let bounds = bounds(&expression, path)?;
    let first = bounds.low?;
    let last = bounds.high?;
    if first == last {
        return Some(PurePartition { values: vec![(path.clone(), Value::Integer(wrap_constant(ty, first)))],
            arithmetic_violation: vec![] });
    }
    let lower = wrap_constant(ty, first.clone());
    let upper = wrap_constant(ty, last.clone());
    let low_shift = lower.exact_constant()? - first;
    let high_shift = upper.exact_constant()? - last;
    let low_band = translate(&expression, low_shift.clone());
    if high_shift == low_shift {
        return Some(PurePartition { values: vec![(path.clone(), observed(path, &low_band))],
            arithmetic_violation: vec![] });
    }
    // A proved single modular boundary splits without enumerating
    // inputs. Quotients of the same actual machine type always have
    // domain width no greater than its cardinality.
    if &low_shift - high_shift != cardinality { return None; }
    let before = compare(&low_band, path, ty.high(), Relation::Le)?;
    let high_band = translate(&low_band, -cardinality);
    let mut values = Vec::new();
    for (when, value) in [(true, low_band), (false, high_band)] {
        values.extend(path.refine(&before, when).into_iter().map(|row| {
            let output = observed(&row, &value);
            (row, output)
        }));
    }
    Some(PurePartition { values, arithmetic_violation: vec![] })
}

fn scaled_value(path: &PathCondition, value: &ScaledInteger) -> Value {
    if value.scale == BigInt::ZERO { return Value::Integer(Term::constant(value.bias.clone())); }
    if value.scale == BigInt::from(1) { return difference_value(path, &value.term.translate(value.bias.clone())); }
    if value.scale == BigInt::from(-1) {
        return difference_value(path, &value.term.negate().translate(value.bias.clone()));
    }
    let bounds = value.bounds(path);
    if let Some(exact) = bounds.low.filter(|low| Some(low) == bounds.high.as_ref()) {
        return Value::Integer(Term::constant(exact));
    }
    Value::ScaledInteger(value.clone())
}

fn numeric_bounds(ty: &IntegerType, value: &Difference) -> (Condition, Condition) {
    (Condition::Compare(value.translate(-ty.low()), Relation::Lt),
     Condition::Compare(value.translate(-ty.high()), Relation::Gt))
}

fn checked_difference(ty: &IntegerType, path: &PathCondition, value: Difference) -> PurePartition {
    let (below, above) = numeric_bounds(ty, &value);
    let invalid = Condition::Or(Box::new(below), Box::new(above));
    PurePartition {
        values: path.refine(&invalid, false).into_iter().map(|path| {
            let output = difference_value(&path, &value);
            (path, output)
        }).collect(),
        arithmetic_violation: path.refine(&invalid, true),
    }
}

fn wrap_difference(ty: &IntegerType, path: &PathCondition, value: Difference) -> Option<PurePartition> {
    let width = ty.high() - ty.low() + BigInt::from(1);
    let endpoints = path.integers().difference_bounds(&value);
    let first = endpoints.low?;
    let last = endpoints.high?;
    // Normalize the lowest reachable wrap band, even if its displacement
    // is far larger than the destination's entire machine range.
    let base = wrap_constant(ty, first.clone());
    let shift = base.exact_constant()? - first;
    if last + &shift > ty.high() + &width {
        let value = super::MachineResidue::new(ty, ScaledInteger {
            term: value, scale: BigInt::from(1), bias: BigInt::ZERO,
        });
        return Some(PurePartition { values: vec![(path.clone(), Value::MachineResidue(value))],
            arithmetic_violation: vec![] });
    }
    let direct = value.translate(shift);
    let fits = Condition::Compare(direct.translate(-ty.high()), Relation::Le);
    let wrapped = direct.translate(-width);
    let mut rows = Vec::new();
    for (keep, outcome) in [(true, direct), (false, wrapped)] {
        rows.extend(path.refine(&fits, keep).into_iter().map(|path| {
            let value = difference_value(&path, &outcome);
            (path, value)
        }));
    }
    Some(PurePartition { values: rows, arithmetic_violation: vec![] })
}

fn exact(path: &PathCondition, value: &Term) -> Option<BigInt> {
    if let Some(value) = value.exact_constant() { return Some(value.clone()); }
    let bounds = path.integers().bounds(value);
    let low = bounds.low?;
    (bounds.high? == low).then_some(low)
}

/// Normalize a concrete mathematical integer to the actual machine range.
pub(super) fn wrap_constant(ty: &IntegerType, value: BigInt) -> Term {
    let width = ty.high() - ty.low() + BigInt::from(1);
    let unsigned = ((value - ty.low()) % &width + &width) % &width;
    Term::constant(unsigned + ty.low())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::SemanticPrimitive;

    #[test]
    fn checked_overflow_and_the_wrapped_value_are_distinct_transfers() {
        let ty = IntegerType::from_primitive(SemanticPrimitive::U8).unwrap();
        let path = PathCondition::default();
        let arguments = [Value::Integer(Term::constant(255)), Value::Integer(Term::constant(1))];
        let checked = PureOp::AddChecked(ty.clone()).transfer(&path, &arguments).unwrap();
        assert!(checked.values.is_empty());
        assert_eq!(checked.arithmetic_violation.len(), 1);
        let wrapped = PureOp::AddWrapping(ty).transfer(&path, &arguments).unwrap();
        assert!(wrapped.arithmetic_violation.is_empty());
        assert!(matches!(&wrapped.values[..], [(_, Value::Integer(value))] if value == &Term::constant(0)));
    }
}

#[cfg(test)]
mod numeric_tests {
    use super::*;
    use crate::SemanticPrimitive;

    fn integer_result(op: PureOp, path: &PathCondition, inputs: &[Value]) -> Term {
        let mut rows = op.transfer(path, inputs).expect("resolved core transfer").values;
        assert_eq!(rows.len(), 1);
        let Value::Integer(value) = rows.remove(0).1 else { panic!("integer result"); };
        value
    }

    #[test]
    fn congruent_machine_results_preserve_integer_domain_and_sign() {
        let u8_type = IntegerType::from_primitive(SemanticPrimitive::U8).unwrap();
        let i8_type = IntegerType::from_primitive(SemanticPrimitive::I8).unwrap();
        let path = PathCondition::default();
        let n = |value| Value::Integer(Term::constant(value));
        assert_eq!(integer_result(PureOp::MulWrapping(u8_type.clone()), &path, &[n(128), n(3)]),
            Term::constant(128));
        assert_eq!(integer_result(PureOp::DivTrunc(i8_type.clone()), &path, &[n(-7), n(3)]),
            Term::constant(-2));
        assert_eq!(integer_result(PureOp::Remainder(i8_type), &path, &[n(-7), n(3)]),
            Term::constant(-1));
        assert_eq!(integer_result(PureOp::IntTrunc(u8_type), &path, &[n(259)]), Term::constant(3));
    }

    #[test]
    fn wide_complement_remains_related_to_its_unenumerated_input() {
        use crate::symbolic::{ConditionFact, Variable};
        for primitive in [SemanticPrimitive::I128, SemanticPrimitive::U128] {
            let ty = IntegerType::from_primitive(primitive).unwrap();
            let (path, term) = ty.constrain_input(&PathCondition::default(), Variable(0)).unwrap();
            let value = Value::Integer(term);
            let new = PureOp::BitwiseNot(ty.clone()).transfer(&path, std::slice::from_ref(&value)).unwrap();
            let [(_, complement)] = new.values.as_slice() else { panic!("unique exact complement"); };
            let twice = PureOp::BitwiseNot(ty).transfer(&path, std::slice::from_ref(complement)).unwrap();
            let [(_, twice)] = twice.values.as_slice() else { panic!("unique reflected input"); };
            let relation = PureOp::CompareIntegers(Relation::Eq).transfer(&path, &[value, twice.clone()]).unwrap();
            let [(_, Value::Bool(equal))] = relation.values.as_slice() else { panic!("typed relation"); };
            assert_eq!(path.fact(equal), ConditionFact::AlwaysTrue);
        }
        let negated = PureOp::NegateFloat.transfer(&PathCondition::default(), &[Value::Float64(0)]).unwrap();
        assert!(matches!(negated.values.as_slice(), [(_, Value::Float64(bits))] if *bits == (-0.0f64).to_bits()));
    }

    #[test]
    fn independent_u128_operands_partition_an_exact_wrapping_difference() {
        use crate::symbolic::{ConditionFact, Variable};
        let ty = IntegerType::from_primitive(SemanticPrimitive::U128).unwrap();
        let (path, x) = ty.constrain_input(&PathCondition::default(), Variable(0)).unwrap();
        let (path, y) = ty.constrain_input(&path, Variable(1)).unwrap();
        let guard = Condition::Compare(Difference::new(x.clone(), y.clone()), Relation::Lt);
        let part = PureOp::SubWrapping(ty.clone()).transfer(&path, &[Value::Integer(x), Value::Integer(y)]).unwrap();
        assert_eq!(part.values.len(), 2, "one wrapped and one direct state");
        let mut saw_wrap = false;
        let mut saw_direct = false;
        for (state, value) in part.values {
            let bounds = integer_bounds(&state, &value).unwrap();
            assert_eq!(bounds.high.as_ref(), Some(ty.high()));
            match state.fact(&guard) {
                ConditionFact::AlwaysTrue => { saw_wrap = true; assert_eq!(bounds.low, Some(1.into())); }
                ConditionFact::AlwaysFalse => { saw_direct = true; assert_eq!(bounds.low, Some(0.into())); }
                _ => panic!("partition forgot the original relation"),
            }
        }
        assert!(saw_wrap && saw_direct);
    }

    #[test]
    fn wrapping_subtraction_then_readdition_keeps_the_original_u128_input() {
        use crate::symbolic::{ConditionFact, Variable};
        let ty = IntegerType::from_primitive(SemanticPrimitive::U128).unwrap();
        let (path, x) = ty.constrain_input(&PathCondition::default(), Variable(0)).unwrap();
        let (path, y) = ty.constrain_input(&path, Variable(1)).unwrap();
        let (x, y) = (Value::Integer(x), Value::Integer(y));
        let sub = PureOp::SubWrapping(ty.clone()).transfer(&path, &[x.clone(), y.clone()]).unwrap();
        assert_eq!(sub.values.len(), 2);
        for (path, difference) in sub.values {
            let sum = PureOp::AddWrapping(ty.clone()).transfer(&path, &[difference, y.clone()]).unwrap();
            assert_eq!(sum.values.len(), 1);
            let (state, value) = &sum.values[0];
            let compare = PureOp::CompareIntegers(Relation::Eq).transfer(state, &[value.clone(), x.clone()]).unwrap();
            let [(_, Value::Bool(formula))] = compare.values.as_slice() else { panic!("integer equality"); };
            assert_eq!(state.fact(formula), ConditionFact::AlwaysTrue);
        }
    }

    #[test]
    fn finite_float_comparison_uses_numeric_not_bit_order() {
        let partition = PureOp::CompareScalars(Relation::Eq).transfer(&PathCondition::default(), &[
            Value::Float64((-0.0f64).to_bits()), Value::Float64(0.0f64.to_bits()),
        ]).unwrap();
        let [(path, Value::Bool(condition))] = &partition.values[..] else { panic!("float comparison"); };
        assert_eq!(path.fact(condition), super::super::ConditionFact::AlwaysTrue);
    }
}
