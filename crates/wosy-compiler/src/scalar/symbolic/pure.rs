//! Shared mechanical transfers for authored execution and check-only terms.
//! Callers supply already resolved operation semantics, not surface tokens.

use num_bigint::BigInt;
use super::{Condition, Difference, IntegerType, PathCondition, Relation, Term, Value};

#[derive(Clone, Debug)]
pub enum PureOp {
    Not,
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

impl PureOp {
    pub fn transfer(&self, path: &PathCondition, inputs: &[Value]) -> Option<PurePartition> {
        use PureOp::*;
        let one = |value| Some(PurePartition {
            values: vec![(path.clone(), value)],
            arithmetic_violation: vec![],
        });
        match (self, inputs) {
            (Not, [Value::Bool(cond)]) => one(Value::Bool(Condition::Not(Box::new(cond.clone())))),
            (And, [Value::Bool(left), Value::Bool(right)]) =>
                one(Value::Bool(Condition::And(Box::new(left.clone()), Box::new(right.clone())))),
            (Or, [Value::Bool(left), Value::Bool(right)]) =>
                one(Value::Bool(Condition::Or(Box::new(left.clone()), Box::new(right.clone())))),
            (CompareIntegers(op), [Value::Integer(left), Value::Integer(right)]) =>
                one(Value::Bool(Condition::Compare(Difference::new(left.clone(), right.clone()), *op))),
            (CompareScalars(rel), [left, right]) => {
                let order = match (left, right) {
                    (Value::Char(a), Value::Char(b)) => Some(a.cmp(b)),
                    (Value::Float32(a), Value::Float32(b)) =>
                        f32::from_bits(*a).partial_cmp(&f32::from_bits(*b)),
                    (Value::Float64(a), Value::Float64(b)) =>
                        f64::from_bits(*a).partial_cmp(&f64::from_bits(*b)),
                    _ => return None,
                }?;
                let truth = match rel {
                    Relation::Eq => order.is_eq(), Relation::Ne => !order.is_eq(),
                    Relation::Lt => order.is_lt(), Relation::Le => !order.is_gt(),
                    Relation::Gt => order.is_gt(), Relation::Ge => !order.is_lt(),
                };
                one(Value::Bool(Condition::Constant(truth)))
            }
            (CompareBooleans(op @ (Relation::Eq | Relation::Ne)), [Value::Bool(left), Value::Bool(right)]) => {
                let and = |a, b| Box::new(Condition::And(Box::new(a), Box::new(b)));
                let not = |a: &Condition| Condition::Not(Box::new(a.clone()));
                let same = Condition::Or(and(left.clone(), right.clone()), and(not(left), not(right)));
                one(Value::Bool(if *op == Relation::Eq { same } else { Condition::Not(Box::new(same)) }))
            },
            (ComparePointers(op @ (Relation::Eq | Relation::Ne)), [left, right]) => {
                let same = match (left, right) {
                    (Value::Null, Value::Null) => true,
                    (Value::Null, Value::Place(place)) | (Value::Place(place), Value::Null) if place.has_address() => false,
                    (Value::Place(a), Value::Place(b)) if a.same_address(b) => true,
                    _ => return None,
                };
                one(Value::Bool(Condition::Constant(if *op == Relation::Eq { same } else { !same })))
            }
            (AddChecked(ty), [Value::Integer(left), Value::Integer(right)]) => {
                if let Some(displacement) = exact(path, right) {
                    Some(checked(ty, path, left.translate(displacement)))
                } else {
                    Some(checked(ty, path, right.translate(exact(path, left)?)))
                }
            }
            (SubChecked(ty), [Value::Integer(left), Value::Integer(right)]) =>
                Some(checked(ty, path, left.translate(-exact(path, right)?))),
            (AddWrapping(ty), [Value::Integer(left), Value::Integer(right)]) => {
                let added = if let Some(displacement) = exact(path, right) {
                    ty.wrapping_translation(path, left, displacement)?
                } else {
                    ty.wrapping_translation(path, right, exact(path, left)?)?
                };
                Some(wrapping(added))
            }
            (SubWrapping(ty), [Value::Integer(left), Value::Integer(right)]) => {
                if path.fact(&Condition::Compare(Difference::new(left.clone(), right.clone()), Relation::Eq))
                    == super::ConditionFact::AlwaysTrue
                {
                    return one(Value::Integer(Term::constant(0)));
                }
                Some(wrapping(ty.wrapping_translation(path, left, -exact(path, right)?)?))
            }
            (MulWrapping(ty), [Value::Integer(left), Value::Integer(right)]) => {
                let factor = exact(path, left).map(|factor| (factor, right))
                    .or_else(|| exact(path, right).map(|factor| (factor, left)))?;
                let (factor, other) = factor;
                if factor == BigInt::from(0) {
                    return one(Value::Integer(Term::constant(0)));
                }
                if factor == BigInt::from(1) {
                    return one(Value::Integer(other.clone()));
                }
                let result = factor * exact(path, other)?;
                one(Value::Integer(wrap_constant(ty, result)))
            }
            (DivTrunc(ty) | Remainder(ty), [Value::Integer(left), Value::Integer(right)]) => {
                let right = exact(path, right)?;
                if right == BigInt::from(0) { return None; }
                if right == BigInt::from(1) {
                    return one(Value::Integer(if matches!(self, Remainder(_)) { Term::constant(0) } else { left.clone() }));
                }
                let left = exact(path, left)?;
                // The ordinary selected stdlib branch must handle this
                // before executing a signed core division or remainder.
                if ty.low() < &BigInt::from(0) && &left == ty.low() && right == BigInt::from(-1) {
                    return None;
                }
                let result = if matches!(self, DivTrunc(_)) { left / right } else { left % right };
                one(Value::Integer(Term::constant(result)))
            }
            (IntExtend(ty) | IntTrunc(ty), [Value::Integer(input)]) => {
                let bounds = path.integers().bounds(input);
                if bounds.low.as_ref()? >= ty.low() && bounds.high.as_ref()? <= ty.high() {
                    return one(Value::Integer(input.clone()));
                }
                // Exact finite-width conversion of a singleton. Checked
                // casts are still stdlib authority, never inserted here.
                one(Value::Integer(wrap_constant(ty, exact(path, input)?)))
            }
            _ => None,
        }
    }
}

fn exact(path: &PathCondition, value: &Term) -> Option<BigInt> {
    if let Some(value) = value.exact_constant() { return Some(value.clone()); }
    let bounds = path.integers().bounds(value);
    let low = bounds.low?;
    (bounds.high? == low).then_some(low)
}

fn wrap_constant(ty: &IntegerType, value: BigInt) -> Term {
    let width = ty.high() - ty.low() + BigInt::from(1);
    let unsigned = ((value - ty.low()) % &width + &width) % &width;
    Term::constant(unsigned + ty.low())
}

fn checked(ty: &IntegerType, path: &PathCondition, outcome: Term) -> PurePartition {
    let fits = Condition::And(
        Box::new(Condition::Compare(
            Difference::new(outcome.clone(), Term::constant(ty.low().clone())), Relation::Ge,
        )),
        Box::new(Condition::Compare(
            Difference::new(outcome.clone(), Term::constant(ty.high().clone())), Relation::Le,
        )),
    );
    PurePartition {
        values: path.refine(&fits, true).into_iter().map(|path| (path, Value::Integer(outcome.clone()))).collect(),
        arithmetic_violation: path.refine(&fits, false),
    }
}

fn wrapping(outcomes: Vec<(PathCondition, Term)>) -> PurePartition {
    PurePartition {
        values: outcomes.into_iter().map(|(path, term)| (path, Value::Integer(term))).collect(),
        arithmetic_violation: vec![],
    }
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
    fn finite_float_comparison_uses_numeric_not_bit_order() {
        let partition = PureOp::CompareScalars(Relation::Eq).transfer(&PathCondition::default(), &[
            Value::Float64((-0.0f64).to_bits()), Value::Float64(0.0f64.to_bits()),
        ]).unwrap();
        assert!(matches!(&partition.values[..], [(_, Value::Bool(Condition::Constant(true)))]));
    }
}
