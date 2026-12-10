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

impl Condition {
    pub(super) fn complements(&self, other: &Self) -> bool {
        if matches!(self, Self::Not(inside) if inside.as_ref() == other)
            || matches!(other, Self::Not(inside) if inside.as_ref() == self)
        { return true; }
        match (self, other) {
            (Self::Compare(a, lhs), Self::Compare(b, rhs)) => a == b && lhs.negate() == *rhs,
            (Self::Constant(a), Self::Constant(b)) => a != b,
            _ => false,
        }
    }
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

    /// Add the declared domain of the same observed scalar identity.
    /// No fresh input is created and the current branch's observations
    /// are not widened or discarded.
    pub fn with_typed_observed_domain(
        &self, ty: &super::super::SemanticType, value: &super::Value,
    ) -> Option<Self> {
        use super::super::{SemanticPrimitive as Primitive, SemanticType};
        if let super::Value::OpaqueCheckedReference(reference) = value {
            // The existing checked port has the full two-valued presence
            // domain. It carries neither a referent nor a life certificate.
            return (reference.ty() == ty).then(|| self.clone());
        }
        let SemanticType::Primitive(primitive) = ty else { return None; };
        if let Some(integer) = super::IntegerType::from_primitive(*primitive) {
            let super::Value::Integer(term) = value else { return None; };
            return self.constrain_integer(term, integer.low().clone(), integer.high().clone());
        }
        if *primitive == Primitive::Bool { return value.as_bool().map(|_| self.clone()); }
        if *primitive == Primitive::Unit {
            return matches!(value, super::Value::Unit).then(|| self.clone());
        }
        let expected = match primitive {
            Primitive::Char => super::FiniteOrder::Char,
            Primitive::F32 => super::FiniteOrder::F32,
            Primitive::F64 => super::FiniteOrder::F64,
            _ => return None,
        };
        let term = expected.constrain_origin(value)?;
        let (low, high) = expected.domain();
        self.constrain_integer(&term, low, high)
    }

    pub fn constrain_integer(
        &self, term: &super::Term, low: impl Into<num_bigint::BigInt>, high: impl Into<num_bigint::BigInt>,
    ) -> Option<Self> {
        Some(Self { integers: self.integers.within(term, low, high)?, booleans: self.booleans.clone() })
    }

    /// Register the address representation of a port already proved
    /// nonnull in this row. Its generated identity is shared by all
    /// subsequent comparisons and is never exposed as an integer Value.
    pub(super) fn with_raw_address(&self, origin: &GeneratedSymbol, width: u32) -> Option<Self> {
        if self.fact(&Condition::Generated(origin.clone())) != ConditionFact::AlwaysTrue { return None; }
        let high = (num_bigint::BigInt::from(1_u8) << width) - 1_u8;
        self.constrain_integer(&super::Term::generated(origin.clone()), 1_u8, high)
    }

    pub(super) fn raw_address(&self, origin: &GeneratedSymbol) -> Option<super::Term> {
        if self.fact(&Condition::Generated(origin.clone())) != ConditionFact::AlwaysTrue { return None; }
        let term = super::Term::generated(origin.clone());
        let bounds = self.integers.bounds(&term);
        (bounds.low? > num_bigint::BigInt::ZERO && bounds.high.is_some()).then_some(term)
    }

    pub fn intersection(&self, other: &Self) -> Option<Self> {
        let mut booleans = self.booleans.clone();
        for (name, value) in &other.booleans {
            if booleans.insert(name.clone(), *value).is_some_and(|before| before != *value) {
                return None;
            }
        }
        Some(Self { integers: self.integers.intersection(&other.integers)?, booleans })
    }

    /// True iff every valuation allowed by `other` is also allowed by
    /// `self`. This compares correlations as well as scalar endpoints.
    pub fn covers(&self, other: &Self) -> bool {
        self.booleans.iter().all(|(name, value)| other.booleans.get(name) == Some(value))
            && self.integers.covers(&other.integers)
    }

    /// Uncovered states after removing the union of the given disjuncts.
    /// All conjunctions are interpreted in the same variable space. For
    /// existential summaries, project auxiliary variables before using this.
    pub fn uncovered_by<'a>(&self, union: impl IntoIterator<Item = &'a Self>) -> Vec<Self> {
        let mut residual = vec![self.clone()];
        for removed in union {
            if residual.is_empty() { break; }
            residual = residual.into_iter().flat_map(|state| state.subtract(removed)).collect();
        }
        residual
    }

    fn subtract(self, removed: &Self) -> Vec<Self> {
        let mut still_matching = self;
        let mut residual = Vec::new();
        for (name, want) in &removed.booleans {
            match still_matching.booleans.get(name) {
                Some(value) if value == want => {},
                Some(_) => {
                    residual.push(still_matching);
                    return residual;
                }
                None => {
                    residual.extend(still_matching.with_bool(name.clone(), !want));
                    still_matching.booleans.insert(name.clone(), *want);
                }
            }
        }
        residual.extend(still_matching.integers.subtract(&removed.integers).into_iter().map(
            |integers| Self { integers, booleans: still_matching.booleans.clone() }));
        residual
    }

    /// Existentially forget a fresh input introduced by `EvaluationIds`.
    /// Arithmetic/boolean expressions are not accepted as binders.
    pub fn project_input_out(&self, input: &super::Value) -> Option<Self> {
        let mut projected = self.clone();
        match input {
            super::Value::Bool(Condition::Generated(id)) => {
                projected.booleans.remove(&BooleanName::Generated(id.clone()));
            },
            super::Value::OpaqueRawPointer(id) => {
                projected.booleans.remove(&BooleanName::Generated(id.clone()));
                projected.integers = self.integers.project_input_out(&super::Term::generated(id.clone()))?;
            },
            super::Value::OpaqueCheckedReference(reference) => {
                projected.booleans.remove(&BooleanName::Generated(reference.origin().clone()));
            },
            super::Value::Integer(term) | super::Value::OrderedScalar { rank: term, .. } => {
                projected.integers = self.integers.project_input_out(term)?;
            },
            _ => return None,
        }
        Some(projected)
    }

    pub fn mentions_input_since(&self, boundary: &super::InputBoundary) -> bool {
        self.mentions_generated_input(|symbol| boundary.includes(symbol))
    }

    pub(super) fn mentions_generated_input(&self, mut select: impl FnMut(&GeneratedSymbol) -> bool) -> bool {
        self.booleans.keys().any(|name| matches!(name,
            BooleanName::Generated(symbol) if select(symbol)))
            || self.integers.mentions_generated_input(select)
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
                if left == right { return self.refine(left, truth); }
                if left.complements(right) { return (!truth).then_some(self.clone()).into_iter().collect(); }
                if truth { self.rhs(left, true, right, true) }
                else {
                    let mut paths = self.refine(left, false);
                    paths.extend(self.rhs(left, true, right, false));
                    paths
                }
            }
            Condition::Or(left, right) => {
                if left == right { return self.refine(left, truth); }
                if left.complements(right) { return truth.then_some(self.clone()).into_iter().collect(); }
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
        use ConditionFact::{AlwaysFalse, AlwaysTrue, BothPossible};
        let classify = |truth| match truth {
            Some(true) => AlwaysTrue,
            Some(false) => AlwaysFalse,
            None => BothPossible,
        };
        match condition {
            Condition::Constant(truth) => classify(Some(*truth)),
            Condition::Input(input) => classify(self.booleans.get(&BooleanName::Input(*input)).copied()),
            Condition::Generated(id) => classify(self.booleans.get(&BooleanName::Generated(id.clone())).copied()),
            Condition::Compare(difference, relation) => {
                // This is a feasible integer difference-constraints graph.
                // Its projection to one difference is the entire interval
                // between the two exact shortest-path bounds (including an
                // unbounded endpoint). No successor graphs are necessary.
                classify(self.integers.difference_bounds(difference).decide_zero(*relation))
            }
            Condition::Not(inner) => match self.fact(inner) {
                AlwaysTrue => AlwaysFalse,
                AlwaysFalse => AlwaysTrue,
                BothPossible => BothPossible,
            },
            Condition::And(..) | Condition::Or(..) => {
                // Correlated compound predicates still need partitioning.
                if self.refine(condition, false).is_empty() { AlwaysTrue }
                else if self.refine(condition, true).is_empty() { AlwaysFalse }
                else { BothPossible }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{Term, Variable};

    #[test]
    fn projecting_an_existential_preserves_transitive_endpoints() {
        use super::super::{EvaluationIds, Term, Value, Variable};
        let mut ids = EvaluationIds::default();
        let x = Term::variable(Variable(0));
        let y = Term::variable(Variable(1));
        let witness = Term::generated(ids.next());
        let path = PathCondition::default()
            .refine(&Condition::Compare(Difference::new(x.clone(), witness.clone()), Relation::Lt), true)
            .remove(0)
            .refine(&Condition::Compare(Difference::new(witness.clone(), y.clone()), Relation::Lt), true)
            .remove(0);
        let projected = path.project_input_out(&Value::Integer(witness)).unwrap();
        let less_by_two = Condition::Compare(Difference::new(x.translate(2), y), Relation::Le);
        assert_eq!(projected.fact(&less_by_two), ConditionFact::AlwaysTrue);
    }

    #[test]
    fn inclusion_and_intersection_respect_correlations_and_literals() {
        use super::super::{Term, Variable};
        let x = Term::variable(Variable(0));
        let y = Term::variable(Variable(1));
        let lt = Condition::Compare(Difference::new(x, y), Relation::Lt);
        let predicate = Condition::Input(BooleanInput(3));
        let unrestricted = PathCondition::default();
        let related = unrestricted.refine(&lt, true).remove(0);
        let enabled = unrestricted.refine(&predicate, true).remove(0);
        let disabled = unrestricted.refine(&predicate, false).remove(0);
        let combined = related.intersection(&enabled).unwrap();
        assert!(related.covers(&combined));
        assert!(!combined.covers(&related));
        assert!(!related.covers(&unrestricted));
        assert!(enabled.covers(&combined));
        assert!(combined.intersection(&disabled).is_none());
        assert!(combined.intersection(&unrestricted.refine(&lt, false).remove(0)).is_none());
        let not_related = unrestricted.refine(&lt, false).remove(0);
        assert!(unrestricted.uncovered_by([&related, &not_related]).is_empty());
        let residual = unrestricted.uncovered_by([&related]);
        assert!(matches!(&residual[..], [only] if only.covers(&not_related) && not_related.covers(only)));
        assert!(unrestricted.uncovered_by([&disabled, &enabled]).is_empty());
    }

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
