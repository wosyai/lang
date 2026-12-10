//! A mathematically exact product when the active typed path excludes wrap.
//! Bounds are evidence about the retained factors, not a fresh result.
use super::{IntegerBounds, IntegerType, PathCondition, Value};
use num_bigint::BigInt;
use std::{collections::HashMap, sync::Arc};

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

    pub(super) fn bounds(&self, path: &PathCondition) -> Option<IntegerBounds> {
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
