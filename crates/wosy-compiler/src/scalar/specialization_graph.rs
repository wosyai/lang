//! A specialization graph grows without bound only when a wrapping
//! substitution can flow back to its source formal. Identity and
//! permutation cycles do not construct new type shapes.

use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn has_expanding_cycle<T: Ord>(
    flows: &BTreeMap<T, BTreeSet<T>>,
    wrapping: &BTreeSet<(T, T)>,
) -> bool {
    wrapping.iter().any(|(origin, destination)| {
        let mut seen = BTreeSet::new();
        let mut work = vec![destination];
        while let Some(slot) = work.pop() {
            if slot == origin {
                return true;
            }
            if seen.insert(slot) {
                work.extend(flows.get(slot).into_iter().flatten());
            }
        }
        false
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn permutation_cycles_do_not_grow_but_a_wrapped_flow_back_does() {
        let flows = BTreeMap::from([(0, BTreeSet::from([1])), (1, BTreeSet::from([0, 2]))]);
        assert!(!has_expanding_cycle(&flows, &BTreeSet::new()));
        assert!(!has_expanding_cycle(&flows, &BTreeSet::from([(1, 2)])));
        assert!(has_expanding_cycle(&flows, &BTreeSet::from([(0, 1)])));
    }
}
