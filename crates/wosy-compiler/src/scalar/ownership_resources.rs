//! Ownership obligations over prepared evaluation edges. Each analysis tracks
//! one resource identity and every possible state reaching a point. Transfer
//! and release are actions on that identity, not descriptions in backend IR.

use super::ownership_origins::{Graph, Point};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct Holder(pub(super) usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ReleasePolicy {
    Individual,
    IndividualAndRegion,
    Region { transferable: bool },
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum State {
    Unmaterialized,
    Owned(Holder),
    Borrowed,
    Discharged,
    Transferred,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Effect {
    /// Only an edge on which storage actually materializes issues this effect.
    Materialize(Holder),
    Move { from: Holder, to: Holder },
    /// No language lifetime is changed by merely observing a reference.
    Observe,
    ExplicitRelease(Holder),
    ReleaseRegion(Holder),
    TransferToCaller(Holder),
    EndScope(Holder),
}

/// Shared topology in the original prepared-edge order. Resource actions
/// remain a sparse overlay instead of copying this graph for every owner.
pub(super) struct Topology {
    pub(super) entry: Point,
    offsets: Vec<usize>,
    outgoing: Vec<usize>,
    destinations: Vec<Point>,
}

impl Topology {
    pub(super) fn prepared(graph: &Graph) -> Self {
        Self::from_edges(graph.points, graph.entry, graph.edges.iter().map(|row| (row.from, row.to)))
    }

    fn from_edges(points: usize, entry: Point, edges: impl Iterator<Item = (Point, Point)> + Clone) -> Self {
        assert!(entry.0 < points);
        let mut offsets = vec![0; points + 1];
        for (from, to) in edges.clone() {
            assert!(from.0 < points && to.0 < points);
            offsets[from.0 + 1] += 1;
        }
        for index in 1..offsets.len() {
            offsets[index] += offsets[index - 1];
        }
        let mut cursor = offsets[..points].to_vec();
        let mut outgoing = vec![0; offsets[points]];
        let mut destinations = Vec::with_capacity(outgoing.len());
        for (index, (from, destination)) in edges.enumerate() {
            outgoing[cursor[from.0]] = index;
            cursor[from.0] += 1;
            destinations.push(destination);
        }
        Self { entry, offsets, outgoing, destinations }
    }

    fn outgoing(&self, point: Point) -> &[usize] {
        &self.outgoing[self.offsets[point.0]..self.offsets[point.0 + 1]]
    }
}

#[cfg(test)]
struct Edge {
    from: Point,
    to: Point,
    effects: Vec<Effect>,
}

#[cfg(test)]
struct ResourceFlow {
    points: usize,
    entry: Point,
    entry_state: State,
    edges: Vec<Edge>,
    normal_exits: Vec<Point>,
    policy: ReleasePolicy,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Violation {
    OverwriteUndischargedOwner,
    MoveNotOwned,
    ExplicitReleaseNotOwned,
    WrongReleasePolicy,
    TransferNotOwned,
    RegionCannotTransfer,
    UndischargedRegion,
    UndischargedOwner,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct EdgeIssue {
    pub(super) edge: usize,
    pub(super) action: usize,
    pub(super) problem: Violation,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
/// A release transition for the specified current holder. It is not an
/// unconditional instruction when a different state traverses the same edge.
pub(super) struct ScopedRelease {
    pub(super) edge: usize,
    pub(super) action: usize,
    pub(super) holder: Holder,
}

pub(super) struct Obligations {
    pub(super) at: BTreeMap<Point, BTreeSet<State>>,
    pub(super) release: BTreeSet<ScopedRelease>,
    pub(super) edge_issues: BTreeSet<EdgeIssue>,
    pub(super) exit_issues: BTreeSet<(Point, Violation)>,
}

fn step(
    policy: ReleasePolicy,
    state: State,
    effect: Effect,
) -> Result<(State, Option<Holder>), Violation> {
    use Effect as E;
    use State as S;
    use Violation as V;
    let next = match effect {
        E::Materialize(owner) => match state {
            S::Owned(_) | S::Borrowed => return Err(V::OverwriteUndischargedOwner),
            S::Unmaterialized | S::Discharged | S::Transferred => S::Owned(owner),
        },
        E::Move { from, to } if state == S::Owned(from) => S::Owned(to),
        E::Move { .. } => return Err(V::MoveNotOwned),
        E::Observe => state,
        E::ExplicitRelease(holder) | E::ReleaseRegion(holder) => {
            if state != S::Owned(holder) {
                return Err(V::ExplicitReleaseNotOwned);
            }
            if !matches!((effect, policy),
                (E::ExplicitRelease(_), ReleasePolicy::Individual | ReleasePolicy::IndividualAndRegion)
                | (E::ReleaseRegion(_), ReleasePolicy::Region { .. } | ReleasePolicy::IndividualAndRegion))
            {
                return Err(V::WrongReleasePolicy);
            }
            S::Discharged
        }
        E::TransferToCaller(holder) => {
            if state != S::Owned(holder) {
                return Err(V::TransferNotOwned);
            }
            if policy == (ReleasePolicy::Region { transferable: false }) {
                return Err(V::RegionCannotTransfer);
            }
            S::Transferred
        }
        E::EndScope(holder) if state == S::Owned(holder) => match policy {
            ReleasePolicy::Individual | ReleasePolicy::IndividualAndRegion => return Ok((S::Discharged, Some(holder))),
            ReleasePolicy::Region { .. } => return Err(V::UndischargedRegion),
        },
        E::EndScope(_) => state,
    };
    Ok((next, None))
}

pub(super) fn validate_anchored(
    topology: &Topology,
    entry_state: State,
    policy: ReleasePolicy,
    normal_exits: &[Point],
    actions: &BTreeMap<usize, Vec<Effect>>,
) -> Obligations {
    assert!(actions.keys().all(|&edge| edge < topology.destinations.len()));
    validate_with(topology, entry_state, policy, normal_exits,
        |edge| actions.get(&edge).map_or(&[], Vec::as_slice))
}

fn validate_with<'a>(
    topology: &Topology,
    entry_state: State,
    policy: ReleasePolicy,
    normal_exits: &[Point],
    actions: impl Fn(usize) -> &'a [Effect],
) -> Obligations {
    let mut facts = Obligations {
        at: BTreeMap::new(),
        release: BTreeSet::new(),
        edge_issues: BTreeSet::new(),
        exit_issues: BTreeSet::new(),
    };
    facts.at.entry(topology.entry).or_default().insert(entry_state);
    let mut queue = VecDeque::from([(topology.entry, entry_state)]);
    while let Some((point, state)) = queue.pop_front() {
        'edge: for &index in topology.outgoing(point) {
            let mut advanced = state;
            for (action, effect) in actions(index).iter().copied().enumerate() {
                match step(policy, advanced, effect) {
                    Ok((next, release)) => {
                        if let Some(holder) = release {
                            facts.release.insert(ScopedRelease { edge: index, action, holder });
                        }
                        advanced = next;
                    }
                    Err(problem) => {
                        facts.edge_issues.insert(EdgeIssue { edge: index, action, problem });
                        continue 'edge;
                    }
                }
            }
            let destination = topology.destinations[index];
            if facts.at.entry(destination).or_default().insert(advanced) {
                queue.push_back((destination, advanced));
            }
        }
    }
    for &point in normal_exits {
        if facts.at.get(&point).into_iter().flatten().any(|state| matches!(state, State::Owned(_))) {
            let issue = match policy {
                ReleasePolicy::Individual | ReleasePolicy::IndividualAndRegion => Violation::UndischargedOwner,
                ReleasePolicy::Region { .. } => Violation::UndischargedRegion,
            };
            facts.exit_issues.insert((point, issue));
        }
    }
    // Release projections are not an acceptance ticket. If an obligation has
    // any issue, the entire resource has no publishable release plan.
    if !facts.edge_issues.is_empty() || !facts.exit_issues.is_empty() {
        facts.release.clear();
    }
    facts
}

#[cfg(test)]
fn validate(flow: &ResourceFlow) -> Obligations {
    let topology = Topology::from_edges(flow.points, flow.entry, flow.edges.iter().map(|row| (row.from, row.to)));
    validate_with(&topology, flow.entry_state, flow.policy, &flow.normal_exits,
        |edge| flow.edges[edge].effects.as_slice())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn edge(from: usize, to: usize, effects: Vec<Effect>) -> Edge {
        Edge { from: Point(from), to: Point(to), effects }
    }

    #[test]
    fn chosen_owner_is_released_on_scope_end_without_releasing_previous_holder() {
        let flow = ResourceFlow {
            points: 5,
            entry: Point(0),
            entry_state: State::Unmaterialized,
            policy: ReleasePolicy::Individual,
            normal_exits: vec![Point(4)],
            edges: vec![
                edge(0, 1, vec![Effect::Materialize(Holder(0))]),
                edge(1, 2, vec![Effect::Move { from: Holder(0), to: Holder(1) }]),
                edge(1, 3, vec![Effect::Observe]),
                edge(2, 4, vec![Effect::EndScope(Holder(0)), Effect::EndScope(Holder(1))]),
                edge(3, 4, vec![Effect::EndScope(Holder(0)), Effect::EndScope(Holder(1))]),
            ],
        };
        let result = validate(&flow);
        assert!(result.edge_issues.is_empty() && result.exit_issues.is_empty());
        assert_eq!(result.at[&Point(4)], BTreeSet::from([State::Discharged]));
        assert_eq!(result.release, BTreeSet::from([
            ScopedRelease { edge: 3, action: 1, holder: Holder(1) },
            ScopedRelease { edge: 4, action: 0, holder: Holder(0) },
        ]));
    }

    #[test]
    fn failure_edge_leaves_destination_unwritten_and_owned_edge_can_transfer() {
        let flow = ResourceFlow {
            points: 4,
            entry: Point(0),
            entry_state: State::Unmaterialized,
            policy: ReleasePolicy::Region { transferable: true },
            normal_exits: vec![Point(3)],
            edges: vec![
                edge(0, 1, vec![Effect::Materialize(Holder(0))]),
                edge(0, 2, vec![]),
                edge(1, 3, vec![Effect::TransferToCaller(Holder(0))]),
                edge(2, 3, vec![]),
            ],
        };
        let result = validate(&flow);
        assert!(result.edge_issues.is_empty() && result.exit_issues.is_empty());
        assert!(result.release.is_empty());
        assert_eq!(result.at[&Point(3)], BTreeSet::from([State::Unmaterialized, State::Transferred]));
    }

    #[test]
    fn allocator_with_both_selectors_can_use_either_release_route() {
        let flow = ResourceFlow {
            points: 4,
            entry: Point(0),
            entry_state: State::Unmaterialized,
            policy: ReleasePolicy::IndividualAndRegion,
            normal_exits: vec![Point(3)],
            edges: vec![
                edge(0, 1, vec![Effect::Materialize(Holder(0))]),
                edge(1, 2, vec![Effect::ReleaseRegion(Holder(0))]),
                edge(1, 3, vec![Effect::EndScope(Holder(0))]),
                edge(2, 3, vec![Effect::EndScope(Holder(0))]),
            ],
        };
        let result = validate(&flow);
        assert!(result.edge_issues.is_empty() && result.exit_issues.is_empty());
        assert_eq!(result.at[&Point(3)], BTreeSet::from([State::Discharged]));
        assert_eq!(result.release, BTreeSet::from([ScopedRelease {
            edge: 2, action: 0, holder: Holder(0),
        }]));
    }

    #[test]
    fn normal_region_discharge_preserves_borrowed_ownership_across_scope() {
        let flow = ResourceFlow {
            points: 4,
            entry: Point(0),
            entry_state: State::Unmaterialized,
            policy: ReleasePolicy::Region { transferable: false },
            normal_exits: vec![Point(3)],
            edges: vec![
                edge(0, 1, vec![Effect::Materialize(Holder(0))]),
                edge(1, 2, vec![Effect::ReleaseRegion(Holder(0))]),
                edge(2, 3, vec![Effect::EndScope(Holder(0))]),
            ],
        };
        let result = validate(&flow);
        assert!(result.edge_issues.is_empty() && result.exit_issues.is_empty());
        assert!(result.release.is_empty());
        assert_eq!(result.at[&Point(3)], BTreeSet::from([State::Discharged]));
        assert_eq!(step(ReleasePolicy::Individual, State::Borrowed, Effect::EndScope(Holder(0))),
            Ok((State::Borrowed, None)));
        assert_eq!(step(ReleasePolicy::Individual, State::Owned(Holder(1)), Effect::ExplicitRelease(Holder(1))),
            Ok((State::Discharged, None)));
    }
}
