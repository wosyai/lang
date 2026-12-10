//! Shared mechanical transfers for authored execution and check-only terms.
//! Callers supply already resolved operation semantics, not surface tokens.

use super::{Condition, Difference, IntegerType, PathCondition, Relation, Term, Value};

#[derive(Clone, Debug)]
pub enum PureOp {
    Not,
    And,
    Or,
    CompareIntegers(Relation),
    CompareBooleans(Relation),
    ComparePointers(Relation),
    AddChecked(IntegerType),
    SubChecked(IntegerType),
    AddWrapping(IntegerType),
    SubWrapping(IntegerType),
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
                if let Some(displacement) = right.exact_constant() {
                    Some(checked(ty, path, left.translate(displacement.clone())))
                } else {
                    Some(checked(ty, path, right.translate(left.exact_constant()?.clone())))
                }
            }
            (SubChecked(ty), [Value::Integer(left), Value::Integer(right)]) =>
                Some(checked(ty, path, left.translate(-right.exact_constant()?))),
            (AddWrapping(ty), [Value::Integer(left), Value::Integer(right)]) => {
                let added = if let Some(displacement) = right.exact_constant() {
                    ty.wrapping_translation(path, left, displacement.clone())?
                } else {
                    ty.wrapping_translation(path, right, left.exact_constant()?.clone())?
                };
                Some(wrapping(added))
            }
            (SubWrapping(ty), [Value::Integer(left), Value::Integer(right)]) => {
                Some(wrapping(ty.wrapping_translation(path, left, -right.exact_constant()?)?))
            }
            _ => None,
        }
    }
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
