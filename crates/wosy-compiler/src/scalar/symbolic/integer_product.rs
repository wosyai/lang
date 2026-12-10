//! A mathematically exact product when the active typed path excludes wrap.
//! Bounds are evidence about the retained factors, not a fresh result.
use super::{Condition, ConditionFact, IntegerBounds, IntegerType, PathCondition, Relation, Value};
use num_bigint::BigInt;
use std::{collections::{HashMap, HashSet, VecDeque}, sync::Arc};

#[derive(Debug)]
pub struct IntegerProduct {
    factors: [Value; 2],
}

impl IntegerProduct {
    pub(super) fn without_wrap(path: &PathCondition, ty: &IntegerType, left: &Value, right: &Value)
        -> Option<Arc<Self>>
    {
        let bounds = multiply(super::pure::integer_bounds(path, left)?,
            super::pure::integer_bounds(path, right)?)?;
        if bounds.low.as_ref()? < ty.low() || bounds.high.as_ref()? > ty.high() { return None; }
        Some(Arc::new(Self { factors: [left.clone(), right.clone()] }))
    }

    pub(super) fn same_product(&self, path: &PathCondition, other: &Self) -> bool {
        if std::ptr::eq(self, other) { return true; }
        let same_factor = |left: &Value, right: &Value| match (left, right) {
            (Value::IntegerProduct(a), Value::IntegerProduct(b)) => Arc::ptr_eq(a, b),
            (Value::IntegerProduct(_), _) | (_, Value::IntegerProduct(_)) => false,
            (a, b) => super::pure::integer_comparison(path, a, b, super::Relation::Eq)
                .is_some_and(|test| path.fact(&test) == super::ConditionFact::AlwaysTrue),
        };
        (same_factor(&self.factors[0], &other.factors[0]) && same_factor(&self.factors[1], &other.factors[1]))
            || (same_factor(&self.factors[0], &other.factors[1]) && same_factor(&self.factors[1], &other.factors[0]))
    }

    /// A later predicate can fix one factor without evaluating either
    /// operand again. Only the exact retained affine factor is forwarded.
    pub(super) fn affine_on(&self, path: &PathCondition) -> Option<Value> {
        let [a, b] = &self.factors;
        for (fixed, variable) in [(a, b), (b, a)] {
            let Some(factor) = super::pure::exact_integer_value(path, fixed) else { continue; };
            if factor == BigInt::ZERO { return Some(Value::Integer(super::Term::constant(0))); }
            return Some(Value::ScaledInteger(match variable {
                Value::ScaledInteger(value) => super::ScaledInteger {
                    term: value.term.clone(), scale: &value.scale * &factor, bias: &value.bias * &factor,
                },
                value => super::ScaledInteger {
                    term: super::pure::as_difference(value)?, scale: factor, bias: BigInt::ZERO,
                },
            }));
        }
        None
    }

    pub(super) fn zero_condition(&self, path: &PathCondition) -> Option<Condition> {
        // Every node is a mathematical, non-wrapping product. A single
        // zero factor is sufficient; no opaque operand is assumed nonzero.
        let mut pending = self.factors.iter().collect::<Vec<_>>();
        let mut seen = HashSet::new();
        let mut conditions = VecDeque::new();
        let mut unknown = false;
        let zero = Value::Integer(super::Term::constant(0));
        while let Some(factor) = pending.pop() {
            if let Value::IntegerProduct(nested) = factor {
                if seen.insert(Arc::as_ptr(nested)) { pending.extend(nested.factors.iter()); }
                continue;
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

    pub(super) fn bounds(&self, path: &PathCondition) -> Option<IntegerBounds> {
        if !self.factors.iter().any(|factor| matches!(factor, Value::IntegerProduct(_))) {
            return multiply(super::pure::integer_bounds(path, &self.factors[0])?,
                super::pure::integer_bounds(path, &self.factors[1])?);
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
                let result = multiply(bounds(&product.factors[0])?, bounds(&product.factors[1])?)?;
                observed.insert(key, result);
            } else {
                work.push((product, true));
                for value in &product.factors {
                    if let Value::IntegerProduct(child) = value {
                        work.push((child.as_ref(), false));
                    }
                }
            }
        }
        observed.remove(&std::ptr::from_ref(self))
    }
}

fn multiply(left: IntegerBounds, right: IntegerBounds) -> Option<IntegerBounds> {
    let (a, b, c, d) = (left.low?, left.high?, right.low?, right.high?);
    let endpoints: [BigInt; 4] = [&a * &c, &a * &d, &b * &c, &b * &d];
    Some(IntegerBounds {
        low: endpoints.iter().min().cloned(),
        high: endpoints.into_iter().max(),
    })
}
