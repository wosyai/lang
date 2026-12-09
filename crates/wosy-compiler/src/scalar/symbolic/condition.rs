//! Conditions are values in a particular symbolic activation/state. A
//! proposition with an operation-specific meaning is not interchangeable
//! with a fresh unconstrained input, even when both have type Bool.

use super::{Difference, IntegerSpace, Relation};
use std::collections::BTreeMap;
use super::GeneratedSymbol;

/// Identity of a Boolean input in the current evaluation, not a source site.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct BooleanInput(pub u64);

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum BooleanName {
    Input(BooleanInput),
    Generated(GeneratedSymbol),
}


#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Condition {
    Constant(bool),
    Input(BooleanInput),
    /// A fresh Bool introduced inside this execution, not a user argument ID.
    Generated(GeneratedSymbol),
    Compare(Difference, Relation),
    Not(Box<Self>),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConditionFact {
    AlwaysTrue,
    AlwaysFalse,
    BothPossible,
}

/// One conjunction. Refinement partitions paths only where needed and does
/// not enumerate values from a numeric type's domain.
#[derive(Clone, Debug, Default)]
pub struct PathCondition {
    integers: IntegerSpace,
    booleans: BTreeMap<BooleanName, bool>,
}

impl PathCondition {
    pub fn with_integers(integers: IntegerSpace) -> Option<Self> {
        integers.is_feasible().then_some(Self { integers, booleans: BTreeMap::new() })
    }

    pub fn integers(&self) -> &IntegerSpace { &self.integers }

    pub fn constrain_integer(
        &self, term: &super::Term, low: impl Into<num_bigint::BigInt>, high: impl Into<num_bigint::BigInt>,
    ) -> Option<Self> {
        Some(Self { integers: self.integers.within(term, low, high)?, booleans: self.booleans.clone() })
    }

    pub fn refine(&self, condition: &Condition, truth: bool) -> Vec<Self> {
        match condition {
            Condition::Constant(value) => (*value == truth).then_some(self.clone()).into_iter().collect(),
            Condition::Input(input) => self.with_bool(BooleanName::Input(*input), truth),
            Condition::Generated(id) => self.with_bool(BooleanName::Generated(id.clone()), truth),
            Condition::Compare(terms, op) => self.integers
                .refine(terms, if truth { *op } else { op.negate() })
                .into_iter().map(|integers| Self { integers, booleans: self.booleans.clone() }).collect(),
            Condition::Not(inner) => self.refine(inner, !truth),
            Condition::And(left, right) => {
                if truth { self.rhs(left, true, right, true) }
                else {
                    let mut paths = self.refine(left, false);
                    paths.extend(self.rhs(left, true, right, false));
                    paths
                }
            }
            Condition::Or(left, right) => {
                if !truth { self.rhs(left, false, right, false) }
                else {
                    let mut paths = self.refine(left, true);
                    paths.extend(self.rhs(left, false, right, true));
                    paths
                }
            }
        }
    }

    fn with_bool(&self, name: BooleanName, truth: bool) -> Vec<Self> {
        if self.booleans.get(&name).is_some_and(|value| *value != truth) { return vec![]; }
        let mut state = self.clone();
        state.booleans.insert(name, truth);
        vec![state]
    }

    fn rhs(&self, left: &Condition, left_truth: bool, right: &Condition, right_truth: bool) -> Vec<Self> {
        self.refine(left, left_truth).into_iter()
            .flat_map(|state| state.refine(right, right_truth)).collect()
    }

    /// Valid only for conditions represented exactly in this domain. An
    /// operation a domain cannot interpret must not become a fresh input here.
    pub fn fact(&self, condition: &Condition) -> ConditionFact {
        if self.refine(condition, false).is_empty() { ConditionFact::AlwaysTrue }
        else if self.refine(condition, true).is_empty() { ConditionFact::AlwaysFalse }
        else { ConditionFact::BothPossible }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{Term, Variable};

    #[test]
    fn mutually_exclusive_numeric_conditions_do_not_leave_a_true_path() {
        let i = Term::variable(Variable(1));
        let n = Term::variable(Variable(2));
        let forward = Difference::new(i, n);
        let below = Box::new(Condition::Compare(forward.clone(), Relation::Lt));
        let above = Box::new(Condition::Compare(forward, Relation::Ge));
        assert_eq!(PathCondition::default().fact(&Condition::And(below, above)), ConditionFact::AlwaysFalse);
    }

    #[test]
    fn false_and_partitions_into_disjoint_short_circuit_paths() {
        let a = Condition::Input(BooleanInput(1));
        let b = Condition::Input(BooleanInput(2));
        let c = Condition::And(Box::new(a.clone()), Box::new(b.clone()));
        let states = PathCondition::default().refine(&c, false);
        assert_eq!(states.len(), 2);
        assert_eq!(states[0].fact(&a), ConditionFact::AlwaysFalse);
        assert_eq!(states[0].fact(&b), ConditionFact::BothPossible);
        assert_eq!(states[1].fact(&a), ConditionFact::AlwaysTrue);
        assert_eq!(states[1].fact(&b), ConditionFact::AlwaysFalse);
    }
}
