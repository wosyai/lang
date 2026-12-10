//! Compositional counts for exactly the resource identity selected by
//! the caller. A callee's terminal effects never flow down its normal
//! return edges. The graph is assembled from authenticated Prepare
//! selections by the ownership consumer, not from emitter text.

use super::ownership_origins::Point;
use super::ownership_resources::{EffectCount, Topology};
use std::collections::{BTreeMap, BTreeSet};

pub(super) type EffectCounts = BTreeSet<EffectCount>;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct CallOutcomes {
    pub(super) normal: EffectCounts,
    pub(super) terminal: EffectCounts,
}

pub(super) struct ForwardedCall<K> {
    pub(super) exec: Point,
    pub(super) normal_edges: Vec<usize>,
    pub(super) explicit_terminal_edges: Vec<usize>,
    pub(super) target: K,
}

pub(super) struct CountedBody<'a, K> {
    pub(super) topology: &'a Topology,
    pub(super) completion: Point,
    pub(super) terminal: Option<Point>,
    pub(super) effects: BTreeMap<usize, u8>,
    pub(super) forwarded: Vec<ForwardedCall<K>>,
}

/// For each port, all effects observed on each exit class. Fixpoints
/// start with no outcomes and only add supported classes. An absent
/// callee input is an incomplete derivation, not a zero-effect helper.
pub(super) fn compose<K: Clone + Ord>(
    bodies: &BTreeMap<K, CountedBody<'_, K>>,
) -> Option<BTreeMap<K, CallOutcomes>> {
    type Inbound<K> = BTreeMap<K, BTreeSet<K>>;
    let mut callers = Inbound::new();
    let mut consumers = BTreeMap::<&K, BTreeMap<usize, &K>>::new();
    let mut observations = BTreeMap::<&K, Vec<Point>>::new();
    let mut blocked = BTreeMap::<&K, BTreeSet<usize>>::new();
    for (key, body) in bodies {
        let by_edge = consumers.entry(key).or_default();
        let points = observations.entry(key).or_default();
        let blocked = blocked.entry(key).or_default();
        points.push(body.completion);
        points.extend(body.terminal);
        for call in &body.forwarded {
            if !bodies.contains_key(&call.target) { return None; }
            callers.entry(call.target.clone()).or_default().insert(key.clone());
            points.push(call.exec);
            blocked.extend(call.explicit_terminal_edges.iter().copied());
            for &edge in &call.normal_edges {
                if by_edge.insert(edge, &call.target).is_some() { return None; }
            }
        }
        points.sort_unstable();
        points.dedup();
    }

    let mut result = BTreeMap::<K, CallOutcomes>::new();
    let mut agenda = bodies.keys().cloned().collect::<BTreeSet<_>>();
    while let Some(key) = agenda.pop_first() {
        let body = &bodies[&key];
        let by_edge = &consumers[&key];
        let at = body.topology.count_masks_by_exit(&observations[&key], |edge| {
            // This transfer is accounted by the called body's terminal
            // outcomes below, not by the pool of ordinary continuations.
            if blocked[&key].contains(&edge) { return 0; }
            let local = body.effects.get(&edge).copied().unwrap_or_else(|| EffectCount::None.bit());
            let Some(target) = by_edge.get(&edge) else { return local; };
            let Some(child) = result.get(*target) else { return 0; };
            EffectCount::ALL.into_iter().filter(|count| local & count.bit() != 0)
                .fold(0, |mask, left| child.normal.iter().fold(mask, |mask, &right| mask | left.then(right).bit()))
        });
        let completion = at[&body.completion].iter().copied();
        let mut terminal = body.terminal.map(|at_point| at[&at_point].clone()).unwrap_or_default();
        for call in &body.forwarded {
            if let Some(child) = result.get(&call.target) {
                for &prefix in &at[&call.exec] {
                    terminal.extend(child.terminal.iter().map(|&suffix| prefix.then(suffix)));
                }
            }
        }
        let old = result.entry(key.clone()).or_default();
        let old_sizes = (old.normal.len(), old.terminal.len());
        old.normal.extend(completion);
        old.terminal.extend(terminal);
        if old_sizes != (old.normal.len(), old.terminal.len()) {
            agenda.extend(callers.get(&key).into_iter().flatten().cloned());
        }
    }
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar::ownership_origins::{Edge, Graph};

    fn graph(points: usize, rows: &[(usize, usize)]) -> Topology {
        Topology::prepared(&Graph { points, origins: 0, entry: Point(0),
            incoming_loans: Vec::new(), impossible: Default::default(), uses: Vec::new(),
            edges: rows.iter().map(|&(from, to)| Edge { from: Point(from), to: Point(to),
                issues: Vec::new(), assignments: Vec::new() }).collect(),
        })
    }

    #[test]
    fn caller_keeps_normal_and_terminal_helper_effects_separate() {
        let entry = CountedBody { topology: &graph(4, &[(0, 1), (1, 2), (1, 3)]),
            completion: Point(2), terminal: Some(Point(3)), effects: BTreeMap::new(),
            forwarded: vec![ForwardedCall { exec: Point(1), normal_edges: vec![1],
                explicit_terminal_edges: vec![2], target: 1 }],
        };
        let helper = CountedBody { topology: &graph(3, &[(0, 1), (0, 2)]),
            completion: Point(1), terminal: Some(Point(2)),
            effects: BTreeMap::from([(1, EffectCount::Once.bit())]), forwarded: Vec::new(),
        };
        let result = compose(&BTreeMap::from([(0, entry), (1, helper)])).expect("closed graph");
        assert_eq!(result[&0].normal, BTreeSet::from([EffectCount::None]));
        assert_eq!(result[&0].terminal, BTreeSet::from([EffectCount::Once]));
    }

    #[test]
    fn recursive_forwarding_retains_only_produced_return_counts() {
        let body = CountedBody { topology: &graph(4, &[(0, 1), (0, 2), (1, 3), (2, 3)]),
            completion: Point(3), terminal: None,
            effects: BTreeMap::from([(2, EffectCount::Once.bit())]),
            forwarded: vec![ForwardedCall { exec: Point(2), normal_edges: vec![3],
                explicit_terminal_edges: Vec::new(), target: 0 }],
        };
        let result = compose(&BTreeMap::from([(0, body)])).expect("closed recursive graph");
        assert_eq!(result[&0].normal, BTreeSet::from([EffectCount::Once]));
        assert!(result[&0].terminal.is_empty());
    }
}
