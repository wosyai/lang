//! Ownership obligations over prepared evaluation edges. Each analysis tracks
//! one resource identity and every possible state reaching a point. Transfer
//! and release are actions on that identity, not descriptions in backend IR.

pub(super) mod previous;
pub(super) mod frame;

use super::ownership_flow::{reaching_loans, BodyObservations, LocalOriginFacts, OriginKey, TransferTarget};
use super::ownership_origins::{Graph, Loan, Origin, Origins, Point};
use super::ownership_prepare::{AccessIntent, AllocatorSelection, PlaceRoot, ResourceIntent, ValueSource};
use super::ownership_subplaces::{place_path, FieldDestination, Path};
use super::{ScalarReferenceMutability, SemanticFlowPoint, SemanticLocalSlot, SemanticNode, SemanticStorageFact, SemanticType};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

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
    // A static event anchor for the latest backing operation. A loop
    // can execute that event more than once, so equality of this state
    // is not equality of two dynamic addresses or allocation epochs.
    Rebound { owner: Holder, at: Point },
    Borrowed,
    Discharged,
    Transferred,
}

impl State {
    fn owner(self) -> Option<Holder> {
        match self {
            Self::Owned(owner) | Self::Rebound { owner, .. } => Some(owner),
            _ => None,
        }
    }

    fn move_owner(self, to: Holder) -> Self {
        match self {
            Self::Owned(_) => Self::Owned(to),
            Self::Rebound { at, .. } => Self::Rebound { owner: to, at },
            _ => self,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Effect {
    /// Only an edge on which storage actually materializes issues this effect.
    Materialize(Holder),
    /// Receive backing already allocated by a selected callee.
    AcquireTransferred(Holder),
    /// The callee supplied an actual optional owner receipt. This is a
    /// dataflow choice, not a new pointer test and not an allocation.
    AcquireTransferredIfPresent(Holder),
    Move { from: Holder, to: Holder },
    /// Projection of a validated move onto one allocation. Other
    /// allocations may occupy that slot along other control-flow paths.
    ProjectMove { from: Holder, to: Holder },
    /// No language lifetime is changed by merely observing a reference.
    Observe,
    /// An authored value read of a uniquely tracked backing. Taking
    /// its potentially-null checked address is not this operation.
    ReadOwned(Holder),
    ObserveOwnedInstance,
    ExplicitRelease(Holder),
    /// The authored free must consume a receipt carried by a result
    /// ABI, rather than using a stock release of its public pointer.
    ReleaseTransportedReceipt(Holder),
    ReleaseRegion(Holder),
    /// Project the verified allocator discharge onto one member. A
    /// member may be absent or already individually freed. The
    /// allocator itself is tracked separately, where release is strict.
    DischargeRegionMember,
    /// Already released by the author; do not emit a second release.
    Invalidate(Holder),
    Rebind { owner: Holder, at: Point },
    TransferToCaller(Holder),
    /// A prepared publication carries this holder on only its
    /// contributing paths. An absent owner does not transfer twice.
    PublishIfOwned(Holder),
    EndScope(Holder),
    /// An arena object can leave its declaration scope while the allocator
    /// instance still retains its obligation. This is not EndScope.
    LeaveRegionMember(Holder),
}

/// Shared topology in the original prepared-edge order. Resource actions
/// remain a sparse overlay instead of copying this graph for every owner.
pub(super) struct Topology {
    pub(super) entry: Point,
    offsets: Vec<usize>,
    outgoing: Vec<usize>,
    destinations: Vec<Point>,
    predecessors: std::sync::OnceLock<IncomingTopology>,
    reachable: std::sync::OnceLock<Vec<bool>>,
}

struct IncomingTopology {
    offsets: Vec<usize>,
    rows: Vec<(usize, Point)>,
}

impl IncomingTopology {
    fn at(&self, point: Point) -> &[(usize, Point)] {
        &self.rows[self.offsets[point.0]..self.offsets[point.0 + 1]]
    }
}

impl LocalOriginFacts {
    /// Shared after edge evidence has finished refining this body.
    pub(super) fn topology(&self) -> &Topology {
        self.topology.get_or_init(|| Topology::prepared(&self.graph))
    }
}

impl Topology {
    pub(super) fn prepared(graph: &Graph) -> Self {
        Self::from_masked_edges(graph.points, graph.entry, graph.edges.iter().map(|row| (row.from, row.to)), &graph.impossible)
    }

    fn from_edges(points: usize, entry: Point, edges: impl Iterator<Item = (Point, Point)> + Clone) -> Self {
        Self::from_masked_edges(points, entry, edges, &BTreeSet::new())
    }

    fn from_masked_edges(
        points: usize,
        entry: Point,
        edges: impl Iterator<Item = (Point, Point)> + Clone,
        impossible: &BTreeSet<usize>,
    ) -> Self {
        assert!(entry.0 < points);
        let mut offsets = vec![0; points + 1];
        let mut edge_count = 0;
        for (index, (from, to)) in edges.clone().enumerate() {
            assert!(from.0 < points && to.0 < points);
            edge_count += 1;
            if !impossible.contains(&index) { offsets[from.0 + 1] += 1; }
        }
        for index in 1..offsets.len() {
            offsets[index] += offsets[index - 1];
        }
        let mut cursor = offsets[..points].to_vec();
        let mut outgoing = vec![0; offsets[points]];
        // Destination indices are the original Prepare edge numbers, even
        // when some outgoing edges are proven dead in this activation.
        let mut destinations = Vec::with_capacity(edge_count);
        for (index, (from, destination)) in edges.enumerate() {
            if !impossible.contains(&index) {
                outgoing[cursor[from.0]] = index;
                cursor[from.0] += 1;
            }
            destinations.push(destination);
        }
        Self { entry, offsets, outgoing, destinations, predecessors: std::sync::OnceLock::new(),
            reachable: std::sync::OnceLock::new() }
    }

    pub(super) fn outgoing(&self, point: Point) -> &[usize] {
        &self.outgoing[self.offsets[point.0]..self.offsets[point.0 + 1]]
    }

    pub(super) fn reachable_points(&self) -> &[bool] {
        self.reachable.get_or_init(|| self.reachable_from(self.entry))
    }

    pub(super) fn reachable_from(&self, start: Point) -> Vec<bool> {
        let mut reached = vec![false; self.offsets.len() - 1];
        let mut queue = vec![start];
        while let Some(point) = queue.pop() {
            if std::mem::replace(&mut reached[point.0], true) { continue; }
            queue.extend(self.outgoing(point).iter().map(|&edge| self.destinations[edge]));
        }
        reached
    }

    pub(super) fn reachable_avoiding(&self, from: Point, to: Point, cut: &[Point]) -> bool {
        let mut pending = vec![from];
        let mut seen = vec![false; self.offsets.len() - 1];
        while let Some(point) = pending.pop() {
            if cut.contains(&point) || std::mem::replace(&mut seen[point.0], true) { continue; }
            if point == to { return true; }
            pending.extend(self.outgoing(point).iter().map(|&edge| self.destinations[edge]));
        }
        false
    }

    fn incoming(&self) -> &IncomingTopology {
        self.predecessors.get_or_init(|| {
            let mut offsets = vec![0; self.offsets.len()];
            for &edge in &self.outgoing {
                offsets[self.destinations[edge].0 + 1] += 1;
            }
            for index in 1..offsets.len() { offsets[index] += offsets[index - 1]; }
            let mut rows = vec![(0, self.entry); self.outgoing.len()];
            let mut cursor = offsets[..offsets.len() - 1].to_vec();
            for (source, range) in self.offsets.windows(2).enumerate() {
                for &edge in &self.outgoing[range[0]..range[1]] {
                    let position = &mut cursor[self.destinations[edge].0];
                    rows[*position] = (edge, Point(source));
                    *position += 1;
                }
            }
            IncomingTopology { offsets, rows }
        })
    }

    pub(super) fn only_reachable_incoming(&self, to: Point) -> Option<usize> {
        // Entering the root does not traverse any of its explicit incoming edges.
        if to == self.entry { return None; }
        let reaches = self.reachable_points();
        let mut incoming = self.incoming().at(to).iter().filter(|(_, source)| reaches[source.0]);
        let &(edge, _) = incoming.next()?;
        incoming.next().is_none().then_some(edge)
    }

    fn predecessors_avoiding(incoming: &IncomingTopology, to: Point, cut: &[Point]) -> Vec<bool> {
        Self::predecessors_of_any(incoming, vec![to], cut)
    }

    fn predecessors_of_any(incoming: &IncomingTopology, mut queue: Vec<Point>, cut: &[Point]) -> Vec<bool> {
        let mut reached = vec![false; incoming.offsets.len() - 1];
        while let Some(point) = queue.pop() {
            if cut.contains(&point) || std::mem::replace(&mut reached[point.0], true) { continue; }
            queue.extend(incoming.at(point).iter().map(|&(_, source)| source));
        }
        reached
    }

    #[cfg(test)]
    fn reaches_after_cut(&self, from: Point, to: Point, cut: &[Point]) -> bool {
        // Each state records whether this precise path crossed a version
        // boundary after the first selection and before the second.
        let mut queue = VecDeque::from([(from, false)]);
        let mut reached = BTreeSet::new();
        while let Some((point, crossed)) = queue.pop_front() {
            if !reached.insert((point, crossed)) { continue; }
            if point == to && crossed { return true; }
            for &edge in self.outgoing(point) {
                let next = self.destinations[edge];
                queue.push_back((next, crossed || cut.contains(&next)));
            }
        }
        false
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
    BackingChangeNotOwned,
    BackingReadNotOwned,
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

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct ScopedHandoff {
    pub(super) edge: usize,
    pub(super) action: usize,
    pub(super) holder: Holder,
}

pub(super) struct Obligations {
    pub(super) at: BTreeMap<Point, BTreeSet<State>>,
    pub(super) release: BTreeSet<ScopedRelease>,
    /// Edges where some reached state discharges this holder and another
    /// reached state does not. These must not become unconditional
    /// release instructions or ad hoc nullable-pointer tests.
    pub(super) conditional_release: BTreeSet<ScopedRelease>,
    /// A sparse partition where authored incoming edges already
    /// distinguish release vs no release. Missing keys still need a
    /// richer path proof before either optimizer or emitter may act.
    pub(super) release_predecessors: BTreeMap<ScopedRelease, BTreeSet<usize>>,
    pub(super) handoffs: BTreeSet<ScopedHandoff>,
    pub(super) conditional_handoffs: BTreeSet<ScopedHandoff>,
    pub(super) handoff_predecessors: BTreeMap<ScopedHandoff, BTreeSet<usize>>,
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
        E::AcquireTransferredIfPresent(_) => unreachable!("optional receipt selected before a concrete step"),
        E::Materialize(owner) | E::AcquireTransferred(owner) => match state {
            S::Owned(_) | S::Rebound { .. } | S::Borrowed => return Err(V::OverwriteUndischargedOwner),
            S::Unmaterialized | S::Discharged | S::Transferred => S::Owned(owner),
        },
        E::Move { from, to } if state.owner() == Some(from) => state.move_owner(to),
        E::Move { .. } => return Err(V::MoveNotOwned),
        E::ProjectMove { from, to } => if state.owner() == Some(from) { state.move_owner(to) } else { state },
        E::Observe => state,
        E::ReadOwned(holder) if state.owner() == Some(holder) => state,
        E::ReadOwned(_) => return Err(V::BackingReadNotOwned),
        E::ObserveOwnedInstance if state.owner().is_some() => state,
        E::ObserveOwnedInstance => return Err(V::BackingReadNotOwned),
        E::ExplicitRelease(holder) | E::ReleaseTransportedReceipt(holder) | E::ReleaseRegion(holder) => {
            if state.owner() != Some(holder) {
                return Err(V::ExplicitReleaseNotOwned);
            }
            if !matches!((effect, policy),
                (E::ExplicitRelease(_) | E::ReleaseTransportedReceipt(_), ReleasePolicy::Individual | ReleasePolicy::IndividualAndRegion)
                | (E::ReleaseRegion(_), ReleasePolicy::Region { .. } | ReleasePolicy::IndividualAndRegion))
            {
                return Err(V::WrongReleasePolicy);
            }
            if matches!(effect, E::ReleaseTransportedReceipt(_)) {
                return Ok((S::Discharged, Some(holder)));
            }
            S::Discharged
        }
        E::DischargeRegionMember => {
            if !matches!(policy, ReleasePolicy::Region { .. } | ReleasePolicy::IndividualAndRegion) {
                return Err(V::WrongReleasePolicy);
            }
            match state {
                S::Unmaterialized | S::Discharged => state,
                S::Owned(_) | S::Rebound { .. } => S::Discharged,
                S::Borrowed | S::Transferred => return Err(V::ExplicitReleaseNotOwned),
            }
        }
        E::Invalidate(holder) if state.owner() == Some(holder) => S::Discharged,
        E::Rebind { owner, at } if state.owner() == Some(owner) => S::Rebound { owner, at },
        E::Invalidate(_) | E::Rebind { .. } => return Err(V::BackingChangeNotOwned),
        E::PublishIfOwned(holder) if state.owner() != Some(holder) => state,
        E::TransferToCaller(holder) | E::PublishIfOwned(holder) => {
            if state.owner() != Some(holder) {
                return Err(V::TransferNotOwned);
            }
            if policy == (ReleasePolicy::Region { transferable: false }) {
                return Err(V::RegionCannotTransfer);
            }
            S::Transferred
        }
        E::EndScope(holder) if state.owner() == Some(holder) => match policy {
            ReleasePolicy::Individual | ReleasePolicy::IndividualAndRegion => return Ok((S::Discharged, Some(holder))),
            ReleasePolicy::Region { .. } => return Err(V::UndischargedRegion),
        },
        E::EndScope(_) => state,
        E::LeaveRegionMember(holder) if state.owner() == Some(holder)
            && !matches!(policy, ReleasePolicy::Region { .. }) => return Err(V::WrongReleasePolicy),
        E::LeaveRegionMember(_) => state,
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

/// Finite cardinality for an authored effect on one resource identity.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum EffectCount {
    None,
    Once,
    Multiple,
}

impl EffectCount {
    pub(super) const ALL: [Self; 3] = [Self::None, Self::Once, Self::Multiple];

    pub(super) fn bit(self) -> u8 {
        match self {
            Self::None => 1,
            Self::Once => 2,
            Self::Multiple => 4,
        }
    }

    pub(super) fn then(self, next: Self) -> Self {
        match (self, next) {
            (Self::None, count) | (count, Self::None) => count,
            _ => Self::Multiple,
        }
    }
}

impl Topology {
    /// Compose positive producer counts along prepared edges. Missing
    /// events mean no *selected* effect; callers must supply all live
    /// opaque alternatives separately and cannot use this as their proof.
    /// Loops converge on the same three states; no trip-count ceiling.
    pub(super) fn counts_by_exit(
        &self,
        effects: &BTreeMap<usize, BTreeSet<EffectCount>>,
        exits: &[Point],
    ) -> BTreeMap<Point, BTreeSet<EffectCount>> {
        self.count_masks_by_exit(exits, |edge| effects.get(&edge).map_or(
            EffectCount::None.bit(), |selected| selected.iter().fold(0, |mask, state| mask | state.bit()),
        ))
    }

    pub(super) fn count_masks_by_exit(
        &self,
        exits: &[Point],
        mask_at: impl Fn(usize) -> u8,
    ) -> BTreeMap<Point, BTreeSet<EffectCount>> {
        let mut reached = vec![0u8; self.offsets.len() - 1];
        reached[self.entry.0] = EffectCount::None.bit();
        let mut queue = VecDeque::from([(self.entry, EffectCount::None)]);
        while let Some((point, previous)) = queue.pop_front() {
            for &edge in self.outgoing(point) {
                let receiver = self.destinations[edge];
                let mask = mask_at(edge);
                for effect in EffectCount::ALL.into_iter().filter(|effect| mask & effect.bit() != 0) {
                    let count = previous.then(effect);
                    let previous = &mut reached[receiver.0];
                    let bit = count.bit();
                    if *previous & bit == 0 {
                        *previous |= bit;
                        queue.push_back((receiver, count));
                    }
                }
            }
        }
        exits.iter().map(|&point| {
            let states = EffectCount::ALL.into_iter().filter(|state| reached[point.0] & state.bit() != 0).collect();
            (point, states)
        }).collect()
    }
}


/// Exactly-once resource obligations for the allocator instance, not
/// the number of allocations in it. Every transition is anchored by the
/// caller's independent identity/ownership evidence before use.
#[derive(Clone, Copy)]
pub(super) enum RegionTransition {
    Acquire(Holder),
    Receive(Holder),
    ObserveMember,
    Move { from: Holder, to: Holder },
    EndOwner(Holder),
    Discharge(Holder),
    Publish(Holder),
}

pub(super) fn region_obligations(
    topology: &Topology,
    transferable: bool,
    initial: State,
    terminating: &[Point],
    anchored: &BTreeMap<usize, Vec<RegionTransition>>,
) -> Obligations {
    let actions = anchored.iter().map(|(&edge, transitions)| {
        let effects = transitions.iter().map(|transition| match *transition {
            RegionTransition::Acquire(holder) => Effect::Materialize(holder),
            RegionTransition::Receive(holder) => Effect::AcquireTransferred(holder),
            RegionTransition::ObserveMember => Effect::ObserveOwnedInstance,
            RegionTransition::Move { from, to } => Effect::Move { from, to },
            RegionTransition::EndOwner(holder) => Effect::EndScope(holder),
            RegionTransition::Discharge(holder) => Effect::ReleaseRegion(holder),
            RegionTransition::Publish(holder) => Effect::TransferToCaller(holder),
        }).collect::<Vec<_>>();
        (edge, effects)
    }).collect();
    validate_anchored(topology, initial, ReleasePolicy::Region { transferable }, terminating, &actions)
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
        conditional_release: BTreeSet::new(),
        release_predecessors: BTreeMap::new(),
        handoffs: BTreeSet::new(), conditional_handoffs: BTreeSet::new(),
        handoff_predecessors: BTreeMap::new(),
        edge_issues: BTreeSet::new(),
        exit_issues: BTreeSet::new(),
    };
    facts.at.entry(topology.entry).or_default().insert(entry_state);
    let mut without_release = BTreeSet::new();
    let mut without_handoff = BTreeSet::new();
    let mut queue = VecDeque::from([(topology.entry, entry_state)]);
    while let Some((point, state)) = queue.pop_front() {
        for &index in topology.outgoing(point) {
            let row = actions(index);
            let mut optional = row.iter().enumerate().filter_map(|(index, effect)|
                matches!(effect, Effect::AcquireTransferredIfPresent(_)).then_some(index));
            let optional_index = optional.next();
            // The overlay represents one physical backing, and one call
            // receipt determines its arrival on the typed continuation.
            if let Some(action) = optional.next() {
                facts.edge_issues.insert(EdgeIssue { edge: index, action, problem: Violation::OverwriteUndischargedOwner });
                continue;
            }
            let arrivals: &[bool] = if optional_index.is_some() { &[false, true] } else { &[true] };
            'arrival: for &present in arrivals {
                let mut advanced = state;
                for (action, effect) in row.iter().copied().enumerate() {
                    let effect = match effect {
                        Effect::AcquireTransferredIfPresent(owner) if present => Effect::AcquireTransferred(owner),
                        Effect::AcquireTransferredIfPresent(_) => Effect::Observe,
                        _ => effect,
                    };
                    match step(policy, advanced, effect) {
                        Ok((next, release)) => {
                            if let Some(holder) = release {
                                facts.release.insert(ScopedRelease { edge: index, action, holder });
                            } else if let Effect::EndScope(holder) = effect {
                                without_release.insert(ScopedRelease { edge: index, action, holder });
                            }
                            if let Effect::TransferToCaller(holder) | Effect::PublishIfOwned(holder) = effect {
                                let action = ScopedHandoff { edge: index, action, holder };
                                if advanced.owner() == Some(holder) && next == State::Transferred {
                                    facts.handoffs.insert(action);
                                } else {
                                    without_handoff.insert(action);
                                }
                            }
                            advanced = next;
                        }
                        Err(problem) => {
                            facts.edge_issues.insert(EdgeIssue { edge: index, action, problem });
                            continue 'arrival;
                        }
                    }
                }
                let destination = topology.destinations[index];
                if facts.at.entry(destination).or_default().insert(advanced) {
                    queue.push_back((destination, advanced));
                }
            }
        }
    }
    for &point in normal_exits {
        if facts.at.get(&point).into_iter().flatten().any(|state| state.owner().is_some()) {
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
    facts.conditional_release = facts.release.intersection(&without_release).copied().collect();
    facts.conditional_handoffs = facts.handoffs.intersection(&without_handoff).copied().collect();
    let transitions = facts.conditional_release.iter().map(|row| (row.edge, row.action, row.holder, false))
        .chain(facts.conditional_handoffs.iter().map(|row| (row.edge, row.action, row.holder, true)))
        .collect::<Vec<_>>();
    if !transitions.is_empty() {
        let mut conditioned = BTreeMap::<usize, Vec<_>>::new();
        for row in transitions { conditioned.entry(row.0).or_default().push(row); }
        let incoming = topology.incoming();
        let advance = |state, effects: &[Effect]| effects.iter().try_fold(state, |state, &effect|
            step(policy, state, effect).map(|(next, _)| next).ok());
        for source in (0..topology.offsets.len() - 1).map(Point).filter(|&source| source != topology.entry) {
            for &(edge, action, holder, publish) in topology.outgoing(source).iter()
                .flat_map(|edge| conditioned.get(edge).into_iter().flatten())
            {
                let mut partition = BTreeSet::new();
                let mut exact = true;
                for &(predecessor, from) in incoming.at(source) {
                    if facts.at.get(&from).is_none_or(BTreeSet::is_empty) { continue; }
                    if actions(predecessor).iter().chain(&actions(edge)[..action]).any(|effect|
                        matches!(effect, Effect::AcquireTransferredIfPresent(_)))
                    {
                        // An ordinary predecessor is not itself a proof of
                        // the result receipt's boolean value.
                        exact = false;
                        break;
                    }
                    let mut states = facts.at.get(&from).into_iter().flatten().copied().filter_map(|state| {
                        let entered = advance(state, actions(predecessor))?;
                        let prior = advance(entered, &actions(edge)[..action])?;
                        Some(prior.owner() == Some(holder))
                    });
                    let Some(performs) = states.next() else { continue; };
                    if states.any(|row| row != performs) {
                        exact = false;
                        break;
                    }
                    if performs { partition.insert(predecessor); }
                }
                if exact && !partition.is_empty() {
                    if publish {
                        facts.handoff_predecessors.insert(ScopedHandoff { edge, action, holder }, partition);
                    } else {
                        facts.release_predecessors.insert(ScopedRelease { edge, action, holder }, partition);
                    }
                }
            }
        }
    }
    facts
}

/// A separate placement consumer supplies the actual physical operation;
/// this route does not make every destination allocate. Fallible storage
/// must be acquired only on its prepared success edge.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Placement {
    pub(super) receiver: usize,
    pub(super) materialization: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum PendingRoute {
    UnknownPlacement,
    UnknownHolder,
    UnresolvedTransport,
    UnresolvedRelease,
    UnresolvedFalliblePublication { output: usize, why: super::ownership_origins::BirthMismatch },
    IndependentFieldPublication { output: usize },
    Escape,
    DependentLoan,
}

/// This is about the outer automatic allocation, never an explicit
/// core.alloc and never an allocator call that survives materialization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ScalarPlacement {
    ValueOnly,
    NeedsStorageProof,
}

/// A local scalar or fixed tree of scalar cells needs only value semantics
/// when the prepared body cannot observe its backing. An unused borrow
/// expression does not materialize storage; its initializer still runs.
/// Runtime-length and owning-member aggregates need separate disposition.
pub(super) fn scalar_placements(
    facts: &LocalOriginFacts,
    solver: &mut Origins<'_>,
    reborrow_grants: &BTreeMap<Loan, Vec<Loan>>,
    direct_reads: &mut super::ownership_direct_receipt::DirectReads,
) -> Vec<ScalarPlacement> {
    let mut placements = facts.bindings.iter().map(|binding| {
        if (matches!(binding.ty, super::SemanticType::Primitive(_)) || super::ownership_prepare::fixed_scalar_array(&binding.ty))
            && matches!(binding.storage, SemanticStorageFact::Local(_))
            && binding.initializes_value && binding.lexical_exit.is_some()
        {
            ScalarPlacement::ValueOnly
        } else {
            ScalarPlacement::NeedsStorageProof
        }
    }).collect::<Vec<_>>();
    let mut bindings = HashMap::new();
    for (index, site) in facts.bindings.iter().enumerate() {
        match bindings.entry(&site.storage) {
            std::collections::hash_map::Entry::Vacant(entry) => { entry.insert(Some(index)); }
            std::collections::hash_map::Entry::Occupied(mut entry) => {
                if let Some(first) = entry.insert(None) { placements[first] = ScalarPlacement::NeedsStorageProof; }
                placements[index] = ScalarPlacement::NeedsStorageProof;
            }
        }
    }
    let binding = |place: &PlaceRoot| match place {
        PlaceRoot::Storage(storage) => bindings.get(storage).copied().flatten(),
        _ => None,
    };
    // An aggregate read can send the value to an ABI or owner handoff.
    // Keep that separate from scalar operations on a statically sized
    // local slot. Unresolved aggregate storage is never evidence of no use.
    let mut unknown_array_read = false;
    for row in facts.value_sources.iter().filter(|row| super::ownership_prepare::fixed_scalar_array(&row.ty)
        && solver.is_reachable(facts.points[&row.point]))
    {
        match &row.source {
            ValueSource::Named(root) | ValueSource::Place(super::ownership_prepare::PreparedPlace { root, .. }) => {
                if let Some(index) = binding(root) { placements[index] = ScalarPlacement::NeedsStorageProof; }
            }
            ValueSource::UnresolvedStorage => unknown_array_read = true,
            _ => {}
        }
    }
    if unknown_array_read {
        for (index, _) in facts.bindings.iter().enumerate().filter(|(_, row)| super::ownership_prepare::fixed_scalar_array(&row.ty)) {
            placements[index] = ScalarPlacement::NeedsStorageProof;
        }
    }
    for access in facts.places.iter().filter(|access| access.intent == AccessIntent::ExposeRawAddress
        && solver.is_reachable(facts.points[&access.point])) {
        if let Some(index) = binding(&access.place.root) {
            placements[index] = ScalarPlacement::NeedsStorageProof;
        }
    }
    for cell in facts.closures.iter().filter(|row| solver.is_reachable(row.at))
        .flat_map(|row| &row.construction.cells)
    {
        if cell.owner == facts.root {
            if let Some(index) = bindings.get(&cell.storage).copied().flatten() {
                placements[index] = ScalarPlacement::NeedsStorageProof;
            }
        }
    }
    let physical = facts.sites.iter().filter_map(|site| {
        let index = binding(&site.place.root)?;
        (placements[index] == ScalarPlacement::ValueOnly).then_some((site.loan, index))
    }).collect::<HashMap<_, _>>();
    if !physical.is_empty() {
        // Direct uses may refer to the issued loan, or an access through
        // a reborrow may observe that same backing. First limit candidates
        // to this body's actual backed families without re-walking each.
        let family = (!reborrow_grants.is_empty()).then(||
            ReborrowIndex::new(reborrow_grants).family(physical.keys().copied()));
        let mut observed = HashSet::new();
        let mut candidates = Vec::new();
        for &(point, origin) in &facts.graph.uses {
            candidates.extend(solver.candidate_loans(point, origin).filter(|loan| {
                family.as_ref().map_or_else(
                    || physical.get(loan).is_some_and(|&index| placements[index] == ScalarPlacement::ValueOnly),
                    |family| family.contains(loan) && !observed.contains(loan),
                )
            }));
            for loan in candidates.drain(..) {
                use super::ownership_origins::{Candidate, OriginVerdict};
                // candidate_loans above already demands a live use. A direct
                // grant at exactly that operand proves observation of its
                // own slot; it can require backing, never eliminate backing.
                if family.is_none() && direct_reads.read_for_placement(point, origin) == Some(loan) {
                    if let (Some(site), Some(&index)) = (facts.sites.get(loan.0), physical.get(&loan)) {
                        if site.loan == loan && site.place.owner == facts.root
                            && matches!(&site.place.root, PlaceRoot::Storage(slot) if slot == &facts.bindings[index].storage)
                            && !solver.can_reissue(point) && !solver.can_reissue(site.creation)
                        {
                            placements[index] = ScalarPlacement::NeedsStorageProof;
                            continue;
                        }
                    }
                }
                if solver.resolve_live(Candidate { point, origin, loan }) == OriginVerdict::ReachesPoint {
                    if family.is_some() {
                        observed.insert(loan);
                    } else if let Some(&index) = physical.get(&loan) {
                        placements[index] = ScalarPlacement::NeedsStorageProof;
                    }
                }
            }
        }
        if family.is_some() {
            for loan in frame::observed_ancestors(reborrow_grants, observed) {
                if let Some(&index) = physical.get(&loan) {
                    placements[index] = ScalarPlacement::NeedsStorageProof;
                }
            }
        }
    }
    placements
}

/// Nominal protocol equality cannot establish instance identity. This
/// witness pins both selections to one lexical allocator version. The
/// release still separately needs an obligation for each live allocation.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct AllocatorVersion {
    pub(super) binding: usize,
    pub(super) installed_at: Point,
}

struct AllocatorSelections<'a> {
    installs: HashMap<&'a SemanticStorageFact, Option<usize>>,
    changes: HashMap<&'a SemanticStorageFact, BTreeSet<Point>>,
    incoming: &'a IncomingTopology,
    reachable: &'a [bool],
    exact_checked: HashMap<Point, Option<&'a SemanticStorageFact>>,
}

impl<'a> AllocatorSelections<'a> {
    fn new(facts: &'a LocalOriginFacts, observed: &'a BodyObservations, topology: &'a Topology) -> Self {
        let mut installs = HashMap::new();
        for (index, site) in facts.bindings.iter().enumerate() {
            installs.entry(&site.storage).and_modify(|old| *old = None).or_insert(Some(index));
        }
        let mut changes = HashMap::<_, BTreeSet<_>>::new();
        for access in &facts.places {
            if let PlaceRoot::Storage(storage) = &access.place.root {
                if matches!(access.intent, AccessIntent::Write | AccessIntent::ExposeRawAddress
                    | AccessIntent::Borrow(ScalarReferenceMutability::Mutable))
                {
                    changes.entry(storage).or_default().insert(facts.points[&access.point]);
                }
            }
        }
        for moved in &observed.moved_storage {
            if let PlaceRoot::Storage(storage) = &moved.place.root {
                changes.entry(storage).or_default().insert(moved.at);
            }
        }
        for closure in &facts.closures {
            for cell in closure.construction.cells.iter().filter(|cell| cell.owner == facts.root) {
                changes.entry(&cell.storage).or_default().insert(closure.at);
            }
        }
        let mut exact_checked = HashMap::new();
        for site in &facts.sites {
            let PlaceRoot::Storage(storage @ SemanticStorageFact::Local(_)) = &site.place.root else { continue; };
            if !site.place.steps.is_empty() { continue; }
            exact_checked.entry(site.creation)
                .and_modify(|old| *old = None).or_insert(Some(storage));
        }
        Self { installs, changes, exact_checked, incoming: topology.incoming(),
            reachable: topology.reachable_points() }
    }

    fn stable_at(&self, storage: &SemanticStorageFact, at: Point, epoch: &[Point]) -> bool {
        if !self.reachable[at.0] { return false; }
        let Some(changes) = self.changes.get(storage) else { return true; };
        let predecessors = Topology::predecessors_avoiding(self.incoming, at, epoch);
        !changes.iter().any(|point| self.reachable[point.0] && predecessors[point.0])
    }
}

fn lexical_allocator_version(
    facts: &LocalOriginFacts,
    selections: &AllocatorSelections<'_>,
    topology: &Topology,
    selection: &AllocatorSelection,
) -> Option<AllocatorVersion> {
    if selection.projection.is_some() {
        return None;
    }
    let at = *facts.points.get(&SemanticFlowPoint::Execute(selection.operand))?;
    let storage = if selection.via_checked_reference {
        // Only a direct checked place at this actual operand evaluation
        // is identified here. An alias, projected reference, returned loan
        // or possibly null allocator handle needs another version proof.
        selections.exact_checked.get(&at).copied().flatten()?
    } else {
        let Some(PlaceRoot::Storage(storage @ SemanticStorageFact::Local(_))) = &selection.storage
            else { return None; };
        storage
    };
    lexical_allocator_storage_at(facts, selections, topology, storage, at)
}

fn lexical_allocator_storage_at(
    facts: &LocalOriginFacts,
    selections: &AllocatorSelections<'_>,
    topology: &Topology,
    storage: &SemanticStorageFact,
    at: Point,
) -> Option<AllocatorVersion> {
    let binding = selections.installs.get(storage).copied().flatten()?;
    let site = &facts.bindings[binding];
    if site.success_edge.is_some() || !site.initializes_value {
        return None;
    }
    let exit = site.lexical_exit?;
    // A write, move, escaped pointer, or shared lexical cell can replace
    // the value supplying callable fields. Compare actual stable versions,
    // never an allocator's type or its variable spelling.
    if !selections.stable_at(storage, at, &[site.install, exit])
        || topology.reachable_avoiding(topology.entry, at, &[site.install])
        || !topology.reachable_avoiding(site.install, at, &[exit])
    {
        return None;
    }
    Some(AllocatorVersion { binding, installed_at: site.install })
}

/// A qualifier does not by itself cause physical allocation. It records
/// the member that would belong to this version if actually acquired.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum RegionSubject {
    Binding(usize),
    QualifiedField(usize),
}

/// One proof per local allocator version, even when no qualified member
/// is acquired, or a member only exists on one path. Do not multiply
/// free_all by the count of members.
#[derive(Debug, Default, Eq, PartialEq)]
pub(super) struct RegionDemand {
    pub(super) members: BTreeSet<RegionSubject>,
    pub(super) members_by_discharge: BTreeMap<usize, BTreeSet<RegionSubject>>,
    pub(super) without_individual_release: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct BorrowedRegionMember {
    pub(super) subject: RegionSubject,
    pub(super) formal: usize,
    pub(super) chosen_at: Point,
    pub(super) region_only: bool,
}

fn exact_borrowed_allocator_formal(
    facts: &LocalOriginFacts,
    selections: &AllocatorSelections<'_>,
    selector: &AllocatorSelection,
) -> Option<usize> {
    if !selector.via_checked_reference || selector.projection.is_some() { return None; }
    let Some(PlaceRoot::Storage(storage @ SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position }))) =
        &selector.storage else { return None; };
    let SemanticNode::Expression(occurrence) = selector.operand else { return None; };
    let at = *facts.points.get(&SemanticFlowPoint::Execute(selector.operand))?;
    if !selections.stable_at(storage, at, &[facts.graph.entry]) { return None; }
    // Naming a formal is not enough for a projected or computed
    // allocator. Require the actual frozen value to be this parameter.
    facts.value_sources.iter().find(|row| row.occurrence == occurrence)
        .filter(|row| matches!(&row.source,
            ValueSource::Named(PlaceRoot::Storage(candidate)) if candidate == storage))
        .map(|_| *position)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ActualRegionAllocator {
    Local(AllocatorVersion),
    BorrowedFormal(usize),
    Unresolved,
}

/// Reuse the caller's prepared selection index and CFG. Actual sampled
/// arguments, not equal allocator types across functions, identify the
/// instance that retains a borrowed return's obligation.
pub(super) struct ActualRegionArguments<'a> {
    facts: &'a LocalOriginFacts,
    selections: AllocatorSelections<'a>,
    topology: &'a Topology,
    sources: HashMap<usize, &'a ValueSource>,
}

impl<'a> ActualRegionArguments<'a> {
    pub(super) fn new(facts: &'a LocalOriginFacts, observed: &'a BodyObservations) -> Self {
        let sources = facts.value_sources.iter().map(|row| (row.occurrence, &row.source)).collect();
        let topology = facts.topology();
        let selections = AllocatorSelections::new(facts, observed, topology);
        Self { facts, selections, topology, sources }
    }

    pub(super) fn resolve(&self, operand: SemanticNode, invocation: SemanticFlowPoint) -> ActualRegionAllocator {
        let SemanticNode::Expression(occurrence) = operand else { return ActualRegionAllocator::Unresolved; };
        let Some(&at) = self.facts.points.get(&SemanticFlowPoint::Execute(operand))
            else { return ActualRegionAllocator::Unresolved; };
        let Some(&used) = self.facts.points.get(&invocation) else { return ActualRegionAllocator::Unresolved; };
        if self.topology.reachable_avoiding(self.facts.graph.entry, used, &[at]) {
            return ActualRegionAllocator::Unresolved;
        }
        if let Some(storage) = self.selections.exact_checked.get(&at).copied().flatten() {
            // The argument can be a borrowed address, not a snapshot of
            // the allocator value. Later operands can replace the cell
            // before the selected callee sees it. Both actual points
            // must identify the same active version.
            let captured = lexical_allocator_storage_at(self.facts, &self.selections, &self.topology, storage, at);
            let used = lexical_allocator_storage_at(self.facts, &self.selections, &self.topology, storage, used);
            return captured.filter(|version| Some(*version) == used)
                .map_or(ActualRegionAllocator::Unresolved, ActualRegionAllocator::Local);
        }
        match self.sources.get(&occurrence) {
            Some(ValueSource::Named(PlaceRoot::Storage(storage @ SemanticStorageFact::Local(
                SemanticLocalSlot::Parameter { position }))))
                if self.selections.stable_at(storage, at, &[self.facts.graph.entry])
                    && self.selections.stable_at(storage, used, &[self.facts.graph.entry]) =>
                    ActualRegionAllocator::BorrowedFormal(*position),
            _ => ActualRegionAllocator::Unresolved,
        }
    }
}

#[derive(Debug, Default, Eq, PartialEq)]
pub(super) struct RegionInventory {
    pub(super) demands: BTreeMap<AllocatorVersion, RegionDemand>,
    pub(super) by_discharge: BTreeMap<usize, AllocatorVersion>,
    pub(super) borrowed_discharges: BTreeMap<usize, usize>,
    pub(super) unknown_releases: BTreeSet<usize>,
    pub(super) unknown_members: BTreeSet<RegionSubject>,
    pub(super) borrowed_members: Vec<BorrowedRegionMember>,
}

pub(super) fn region_demands(facts: &LocalOriginFacts, observed: &BodyObservations) -> RegionInventory {
    let mut inventory = RegionInventory::default();
    let mut receivers = facts.bindings.iter().enumerate().filter_map(|(index, site)|
        site.allocator.as_ref().map(|allocator| (RegionSubject::Binding(index), allocator)))
        .chain(facts.qualified_fields.iter().enumerate().map(|(index, site)|
            (RegionSubject::QualifiedField(index), &site.allocator)))
        .filter(|(_, allocator)| allocator.protocol.free_all.is_some()).peekable();
    if facts.region_releases.is_empty() && receivers.peek().is_none() { return inventory; }
    let topology = facts.topology();
    let selections = AllocatorSelections::new(facts, observed, topology);
    let reachable = &selections.reachable;
    let mut acquisitions = BTreeMap::<AllocatorVersion, Vec<(RegionSubject, Point)>>::new();
    for (subject, allocator) in receivers {
        let Some(at) = facts.points.get(&SemanticFlowPoint::Execute(allocator.operand)).copied()
            else { inventory.unknown_members.insert(subject); continue; };
        if !reachable[at.0] { continue; }
        let Some(version) = lexical_allocator_version(facts, &selections, topology, allocator) else {
            if let Some(formal) = exact_borrowed_allocator_formal(facts, &selections, allocator) {
                inventory.borrowed_members.push(BorrowedRegionMember { subject, formal, chosen_at: at,
                    region_only: allocator.protocol.free.is_none() });
            }
            // Candidate caller ownership proves neither disjointness
            // from this body's local allocators nor release authority.
            inventory.unknown_members.insert(subject);
            continue;
        };
        let demand = inventory.demands.entry(version).or_default();
        demand.members.insert(subject);
        demand.without_individual_release |= allocator.protocol.free.is_none();
        acquisitions.entry(version).or_default().push((subject, at));
    }
    for (operation, event) in facts.resource_observations.iter().enumerate() {
        if !reachable[event.point.0] || !matches!(event.intent, ResourceIntent::ReleaseAll { .. }) { continue; }
        let Some(selector) = event.region_selection.and_then(|index| facts.region_releases.get(index)) else {
            inventory.unknown_releases.insert(operation);
            continue;
        };
        let Some(instance) = lexical_allocator_version(facts, &selections, topology, selector) else {
            if let Some(position) = exact_borrowed_allocator_formal(facts, &selections, selector) {
                inventory.borrowed_discharges.insert(operation, position);
            }
            // A different spelling or formal slot is not itself proof of
            // disjoint physical allocator identities.
            inventory.unknown_releases.insert(operation);
            continue;
        };
        let Some(exit) = facts.bindings[instance.binding].lexical_exit
            else { inventory.unknown_releases.insert(operation); continue; };
        inventory.by_discharge.insert(operation, instance);
        let demand = inventory.demands.entry(instance).or_default();
        demand.without_individual_release |= selector.protocol.free.is_none();
        let version_boundary = [instance.installed_at, exit];
        let members = demand.members_by_discharge.entry(operation).or_default();
        if let Some(sites) = acquisitions.get(&instance) {
            let predecessors = Topology::predecessors_avoiding(selections.incoming, event.point, &version_boundary);
            // The member need not dominate free_all. A path where the
            // other arm allocated nothing still discharges this owner.
            members.extend(sites.iter().filter_map(|&(subject, at)| predecessors[at.0].then_some(subject)));
        }
    }
    inventory
}

/// Candidate local region proof. Acquisition is supplied by the checked
/// placement decision, not inferred from constructing an allocator value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct FieldPlacement {
    pub(super) qualification: usize,
    pub(super) materialization: usize,
}

/// Selected publication of the actual local instance, with a declared
/// result slot through which the caller can discharge the region.
pub(super) type RegionOutputPath = (usize, Vec<super::ownership_subplaces::Segment>);

pub(super) struct RegionPublication {
    pub(super) taken: Point,
    pub(super) owner_output: usize,
    pub(super) returned_checked: BTreeMap<RegionOutputPath, BTreeSet<super::ownership_origins::Loan>>,
}

pub(super) struct LocalRegionPlacements<'a> {
    pub(super) acquisitions: &'a [usize],
    pub(super) members: &'a [Placement],
    pub(super) fields: &'a [FieldPlacement],
    pub(super) value_only: &'a [ScalarPlacement],
}

pub(super) struct LocalRegionRoute {
    pub(super) obligations: Obligations,
    pub(super) discharges: BTreeSet<usize>,
    pub(super) delegated_discharges: BTreeSet<usize>,
}

// Known grants keep the whole region's backing alive. A child with
// several possible parents is a potential dependency of every parent;
// the anchored use/release check still tests flow reachability.
pub(super) fn region_loan_family(
    issued: impl IntoIterator<Item = super::ownership_origins::Loan>,
    parents: &BTreeMap<super::ownership_origins::Loan, Vec<super::ownership_origins::Loan>>,
) -> BTreeSet<super::ownership_origins::Loan> {
    ReborrowIndex::new(parents).family(issued)
}

struct ReborrowIndex {
    children: BTreeMap<Loan, Vec<Loan>>,
}

impl ReborrowIndex {
    fn new(parents: &BTreeMap<Loan, Vec<Loan>>) -> Self {
        let mut children = BTreeMap::<_, Vec<_>>::new();
        for (&child, grants) in parents {
            for &parent in grants {
                children.entry(parent).or_default().push(child);
            }
        }
        Self { children }
    }

    fn family(&self, issued: impl IntoIterator<Item = Loan>) -> BTreeSet<Loan> {
        let mut family = issued.into_iter().collect::<BTreeSet<_>>();
        let mut pending = VecDeque::from_iter(family.iter().copied());
        while let Some(parent) = pending.pop_front() {
            for &child in self.children.get(&parent).into_iter().flatten() {
                if family.insert(child) { pending.push_back(child); }
            }
        }
        family
    }
}

pub(super) fn local_region_lifetime(
    facts: &LocalOriginFacts,
    observed: &BodyObservations,
    instance: AllocatorVersion,
    inventory: &RegionInventory,
    placements: LocalRegionPlacements<'_>,
    publication: Option<&RegionPublication>,
    imported_members: Option<&BTreeSet<super::ownership_origins::Loan>>,
    verified_delegations: &BTreeSet<Point>,
) -> Result<LocalRegionRoute, PendingRoute> {
    let LocalRegionPlacements { acquisitions, members, fields, value_only } = placements;
    let region = inventory.demands.get(&instance).ok_or(PendingRoute::UnknownHolder)?;
    let site = facts.bindings.get(instance.binding).ok_or(PendingRoute::UnknownHolder)?;
    if acquisitions.is_empty() || site.install != instance.installed_at
        || !region.without_individual_release
        || acquisitions.iter().any(|&edge| facts.graph.edges.get(edge)
            .is_none_or(|row| row.from != site.install))
    {
        return Err(PendingRoute::UnknownPlacement);
    }
    let scope_end = site.lexical_exit.ok_or(PendingRoute::UnknownHolder)?;
    let mut overlay = BTreeMap::<usize, Vec<RegionTransition>>::new();
    let holder = Holder(instance.binding);
    for &edge in acquisitions {
        let acquire = if imported_members.is_some() { RegionTransition::Receive(holder) } else { RegionTransition::Acquire(holder) };
        overlay.entry(edge).or_default().push(acquire);
    }
    let topology = facts.topology();
    if imported_members.is_none() {
        let initializer = site.initializer_construction.ok_or(PendingRoute::UnknownPlacement)?;
        if topology.reachable_avoiding(facts.graph.entry, site.install, &[initializer]) {
            return Err(PendingRoute::UnknownPlacement);
        }
    }
    let reachable = topology.reachable_points();
    if publication.is_some_and(|publish| topology.reachable_avoiding(
        facts.graph.entry, facts.completion, &[publish.taken]))
    {
        return Err(PendingRoute::Escape);
    }
    if !inventory.unknown_members.is_empty() {
        return Err(PendingRoute::UnresolvedRelease);
    }
    let mut concrete = HashMap::<SemanticStorageFact, Vec<Path>>::new();
    let mut supplied = members.iter().map(|placement| (placement.receiver, *placement)).collect::<BTreeMap<_, _>>();
    let mut supplied_fields = fields.iter().map(|placement| (placement.qualification, *placement))
        .collect::<BTreeMap<_, _>>();
    if supplied.len() != members.len() || supplied_fields.len() != fields.len() {
        return Err(PendingRoute::UnknownPlacement);
    }
    for &subject in &region.members {
        let (path, materialization) = match subject {
            RegionSubject::Binding(index) => {
                let binding = facts.bindings.get(index).ok_or(PendingRoute::UnknownHolder)?;
                let Some(placement) = supplied.remove(&index) else {
                    if value_only.get(index) == Some(&ScalarPlacement::ValueOnly) { continue; }
                    return Err(PendingRoute::UnknownPlacement);
                };
                let edge = facts.graph.edges.get(placement.materialization).ok_or(PendingRoute::UnknownPlacement)?;
                if binding.success_edge.map_or(edge.from != binding.install, |success| success != placement.materialization) {
                    return Err(PendingRoute::UnknownPlacement);
                }
                (Path::stored(&binding.storage), placement.materialization)
            }
            RegionSubject::QualifiedField(index) => {
                let placement = supplied_fields.remove(&index).ok_or(PendingRoute::UnknownPlacement)?;
                let field = facts.qualified_fields.get(index).ok_or(PendingRoute::UnknownHolder)?;
                if facts.graph.edges.get(placement.materialization).is_none_or(|edge| edge.from != field.at) {
                    return Err(PendingRoute::UnknownPlacement);
                }
                let route = facts.qualified_field_routes.get(index)
                    .filter(|route| route.qualification == index && !route.open)
                    .ok_or(PendingRoute::UnresolvedTransport)?;
                let [destination] = route.destinations.as_slice() else { return Err(PendingRoute::UnresolvedTransport); };
                let FieldDestination::Installed(path) = &destination.destination
                    else { return Err(PendingRoute::Escape); };
                (path.clone(), placement.materialization)
            }
        };
        let Some(storage @ SemanticStorageFact::Local(_)) = path.storage_root()
            else { return Err(PendingRoute::UnknownHolder); };
        concrete.entry(storage.clone()).or_default().push(path);
        overlay.entry(materialization).or_default().push(RegionTransition::ObserveMember);
    }
    if !supplied.is_empty() || !supplied_fields.is_empty() {
        return Err(PendingRoute::UnknownPlacement);
    }
    let member_storage = |root: &PlaceRoot| matches!(root,
        PlaceRoot::Storage(storage) if concrete.contains_key(storage));
    let member_place = |place: &super::ownership_prepare::PreparedPlace| -> Option<bool> {
        let PlaceRoot::Storage(storage) = &place.root else { return Some(false); };
        let Some(fields) = concrete.get(storage) else { return Some(false); };
        let path = place_path(place)?;
        Some(fields.iter().any(|member| member.overlaps(&path)))
    };
    if facts.places.iter().any(|row| reachable[facts.points[&row.point].0]
        && member_place(&row.place).is_none())
    {
        return Err(PendingRoute::UnresolvedTransport);
    }
    let direct_members = facts.sites.iter()
        .filter(|site| member_place(&site.place).unwrap_or(true)).map(|site| site.loan)
        .chain(imported_members.into_iter().flatten().copied());
    let member_loans = region_loan_family(direct_members, &observed.reborrow_grants);
    let member_loan = |loan: super::ownership_origins::Loan| member_loans.contains(&loan);
    let mut solver = Origins::new(&facts.graph);
    solver.demand(observed.captured_call_values.iter().filter_map(|row| row.origin.map(|origin| (row.point, origin))));
    solver.demand(observed.captured_publications.iter().filter_map(|row| row.origin.map(|origin| (row.point, origin))));
    if observed.moved_storage.iter().any(|row| member_place(&row.place).unwrap_or(true))
        || observed.call_ports.arguments.iter().flat_map(|ports| ports.values().flatten()).copied().any(member_loan)
        || observed.call_ports.projected_arguments(facts).flat_map(|(_, ports)| ports).copied().any(member_loan)
        || observed.captured_call_values.iter().flat_map(|row| &row.possible_loans).copied().any(member_loan)
        || observed.escaping_captures().flat_map(|row| &row.possible_loans).copied().any(member_loan)
        || observed.call_ports.outputs.iter().any(|(output, loans)| loans.iter().copied().any(|loan|
            member_loan(loan) && !publication.is_some_and(|publish|
                publish.returned_checked.get(&(*output, Vec::new())).is_some_and(|allowed| allowed.contains(&loan)))))
        || observed.call_ports.projected_outputs(facts).any(|(demand, loans)| loans.iter().copied().any(|loan|
            member_loan(loan) && !publication.is_some_and(|publish|
                publish.returned_checked.get(&(demand.output, demand.suffix.clone()))
                    .is_some_and(|allowed| allowed.contains(&loan)))))
        || observed.environment_cells.iter().any(|cell| cell.cell.owner == facts.root
            && concrete.contains_key(&cell.cell.storage))
        || facts.places.iter().any(|row| row.intent == AccessIntent::ExposeRawAddress
            && member_place(&row.place).unwrap_or(true) && reachable[facts.points[&row.point].0])
    {
        return Err(PendingRoute::Escape);
    }
    let selected_reads: BTreeSet<_> = facts.places.iter().filter(|row| member_place(&row.place) == Some(true))
        .map(|row| facts.points[&row.point])
        .chain(facts.value_sources.iter().filter(|row| match &row.source {
            ValueSource::Named(root) => member_storage(root),
            ValueSource::Place(place) => member_place(place).unwrap_or(true),
            _ => false,
        }).map(|row| facts.points[&row.point]))
        .chain(observed.referent_uses.iter().filter(|row|
            reaching_loans(&mut solver, row.at, row.origin).into_iter().any(member_loan))
            .map(|row| row.at))
        .filter(|point| reachable[point.0]).collect();
    for at in selected_reads {
        for &edge in topology.outgoing(at) {
            overlay.entry(edge).or_default().push(RegionTransition::ObserveMember);
        }
    }
    let known_free_continuation = |loan, solver: &mut Origins<'_>| {
        if member_loan(loan) { return false; }
        super::ownership_conflicts::resolved_loan_place(facts, solver, loan)
            .is_some_and(|place| matches!(place.root,
                PlaceRoot::Storage(SemanticStorageFact::Local(_))) && member_place(&place) == Some(false))
    };
    let mut discharges = BTreeSet::new();
    for (index, event) in facts.resource_observations.iter().enumerate() {
        if !reachable[event.point.0] { continue; }
        if !matches!(event.intent, ResourceIntent::ReleaseAll { .. }) {
            // An explicit member epoch change needs its own proof. A
            // missing selector cannot be treated as proof of no effect
            // on this region's existing materialized members.
            match event.intent {
                ResourceIntent::AllocateRaw { .. } => continue,
                ResourceIntent::ReleaseChecked { .. } | ResourceIntent::Invalidate { .. }
                | ResourceIntent::Rebind { .. } => {
                    let trace = observed.resources.get(index)
                        .and_then(|(_, trace)| trace.as_ref())
                        .filter(|trace| !trace.incomplete && trace.external.is_empty() && !trace.roots.is_empty())
                        .ok_or(PendingRoute::UnresolvedRelease)?;
                    if trace.roots.iter().copied().any(member_loan) {
                        return Err(PendingRoute::UnresolvedRelease);
                    }
                }
                _ => return Err(PendingRoute::UnresolvedRelease),
            }
            continue;
        }
        // An unresolved selector may be this same region. In this local
        // lane, only already matched operations can justify discharge.
        match inventory.by_discharge.get(&index) {
            Some(owner) if *owner == instance => {}
            // Different lexical slots alone do not establish different
            // allocator instances. Call or copy identity needs evidence.
            Some(_) | None => return Err(PendingRoute::UnresolvedRelease),
        }
        let mut traversed = false;
        for row in observed.continuations_at(index) {
            traversed = true;
            let all_local_nonmembers = row.live_after.iter().copied()
                .all(|loan| known_free_continuation(loan, &mut solver));
            if !all_local_nonmembers { return Err(PendingRoute::DependentLoan); }
            discharges.insert(row.edge);
        }
        if !traversed {
            return Err(PendingRoute::UnresolvedRelease);
        }
    }
    for &edge in &discharges {
        overlay.entry(edge).or_default().push(RegionTransition::Discharge(holder));
    }
    let mut delegated_discharges = BTreeSet::new();
    for &point in verified_delegations {
        let edges = topology.outgoing(point);
        if !reachable[point.0] || edges.is_empty() { return Err(PendingRoute::UnresolvedRelease); }
        for &edge in edges {
            let successor = facts.graph.edges[edge].to;
            if Some(successor) == facts.terminal || discharges.contains(&edge) {
                return Err(PendingRoute::UnresolvedRelease);
            }
            let live = solver.candidates_at(successor).collect::<Vec<_>>();
            for (loan, origin) in live {
                if solver.reaches_via(edge, origin, loan) && !known_free_continuation(loan, &mut solver) {
                    return Err(PendingRoute::DependentLoan);
                }
            }
            overlay.entry(edge).or_default().push(RegionTransition::Discharge(holder));
            delegated_discharges.insert(edge);
        }
    }
    let exported = Holder(facts.bindings.len());
    for (edge, row) in facts.graph.edges.iter().enumerate() {
        if let Some(publication) = publication {
            if row.from == publication.taken {
                overlay.entry(edge).or_default().push(RegionTransition::Move { from: holder, to: exported });
            }
            if row.to == facts.completion {
                overlay.entry(edge).or_default().push(RegionTransition::Publish(exported));
            }
        }
        if row.to == scope_end {
            overlay.entry(edge).or_default().push(RegionTransition::EndOwner(holder));
        }
    }
    let endpoints = std::iter::once(facts.completion).chain(facts.terminal).collect::<Vec<_>>();
    let obligations = region_obligations(topology, publication.is_some(), State::Unmaterialized, &endpoints, &overlay);
    Ok(LocalRegionRoute { obligations, discharges, delegated_discharges })
}

/// A candidate backend projection for a fully local route, still separate
/// from global ownership validation and from the necessity of allocation.
pub(super) struct LocalReleaseRoute {
    pub(super) holders: BTreeSet<usize>,
    pub(super) published: Option<usize>,
    /// Authored checked address, which is not necessarily the allocation base.
    pub(super) returned_addresses: Vec<Path>,
    pub(super) returned_alias_outputs: Vec<usize>,
    pub(super) returned_allocator_version: Option<AllocatorVersion>,
    pub(super) argument: Option<ArgumentDeparture>,
    pub(super) obligations: Obligations,
    /// Domain states seen on a real Prepare transfer to Terminal. Do not
    /// merge a terminal call with an ordinary published return or invent a
    /// scope exit/release that execution does not reach.
    pub(super) terminal_states: BTreeSet<State>,
}

/// The body topology and origin dataflow are reused for every
/// materialized owner. Only the effects for an individual backing are
/// a per-plan overlay.
pub(super) struct ReleaseInputs<'a> {
    facts: &'a LocalOriginFacts,
    observed: &'a BodyObservations,
    topology: &'a Topology,
    bindings: HashMap<&'a SemanticStorageFact, Option<usize>>,
    formals: Vec<SemanticStorageFact>,
    by_source: HashMap<&'a SemanticStorageFact, Vec<usize>>,
    uncertain_moves: BTreeSet<usize>,
    reborrows: std::cell::OnceCell<ReborrowIndex>,
    solver: Origins<'a>,
}

impl<'a> ReleaseInputs<'a> {
    pub(super) fn new(facts: &'a LocalOriginFacts, observed: &'a BodyObservations) -> Self {
        let mut bindings = HashMap::new();
        for (index, binding) in facts.bindings.iter().enumerate() {
            bindings.entry(&binding.storage).and_modify(|index| *index = None).or_insert(Some(index));
        }
        let mut by_source = HashMap::<_, Vec<_>>::new();
        for (index, event) in observed.moved_storage.iter().enumerate() {
            if let PlaceRoot::Storage(storage) = &event.place.root {
                by_source.entry(storage).or_default().push(index);
            }
        }
        let mut solver = Origins::new(&facts.graph);
        solver.demand(observed.captured_call_values.iter().filter_map(|row| row.origin.map(|origin| (row.point, origin))));
        solver.demand(observed.captured_publications.iter().filter_map(|row| row.origin.map(|origin| (row.point, origin))));
        let formals = (0..facts.formal_types.len()).map(|position|
            SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position })).collect();
        Self { facts, observed, topology: facts.topology(), bindings, by_source, formals,
            uncertain_moves: observed.moved_uses.iter().map(|row| row.moved).collect(),
            reborrows: std::cell::OnceCell::new(), solver }
    }
    fn loan_family(&self, issued: impl IntoIterator<Item = Loan>) -> BTreeSet<Loan> {
        self.reborrows.get_or_init(|| ReborrowIndex::new(&self.observed.reborrow_grants)).family(issued)
    }
}

/// One individually releasable qualified member. The container's
/// lifetime determines its endpoint; the field's own allocator still
/// determines its release operation.
pub(super) struct LocalFieldRelease {
    pub(super) holders: Vec<Path>,
    pub(super) snapshots: BTreeMap<Holder, (Point, Path)>,
    pub(super) obligations: Obligations,
    pub(super) live_terminal_owner: bool,
    /// The descriptor holder, not the checked element address, supplies
    /// the original pointer and allocator callback at publication.
    pub(super) published_descriptor: Option<(Path, Path, AllocatorVersion)>,
}

pub(super) fn local_qualified_field_release(
    input: &mut ReleaseInputs<'_>, placement: FieldPlacement,
) -> Result<LocalFieldRelease, PendingRoute> {
    local_qualified_field_route(input, placement, None, &HashSet::new())
}

/// The caller has checked the authored field is a runtime-array
/// descriptor. Here prove that a published checked address denotes
/// its independently backed element, never the containing descriptor.
pub(super) fn local_qualified_element_publication(
    input: &mut ReleaseInputs<'_>, placement: FieldPlacement, output: usize,
    confined_reads: &HashSet<SemanticStorageFact>,
) -> Result<LocalFieldRelease, PendingRoute> {
    local_qualified_field_route(input, placement, Some(output), confined_reads)
}

fn local_qualified_field_route(
    input: &mut ReleaseInputs<'_>, placement: FieldPlacement, published_output: Option<usize>,
    confined_reads: &HashSet<SemanticStorageFact>,
) -> Result<LocalFieldRelease, PendingRoute> {
    let facts = input.facts;
    let observed = input.observed;
    let site = facts.qualified_fields.get(placement.qualification).ok_or(PendingRoute::UnknownPlacement)?;
    let birth = facts.graph.edges.get(placement.materialization).ok_or(PendingRoute::UnknownPlacement)?;
    if birth.from != site.at || site.allocator.protocol.free.is_none()
        || site.allocator.protocol.free_all.is_some()
    {
        return Err(PendingRoute::UnknownPlacement);
    }
    let qualifier = facts.qualified_field_routes.get(placement.qualification)
        .filter(|route| !route.open).ok_or(PendingRoute::UnresolvedTransport)?;
    let [destination] = qualifier.destinations.as_slice() else { return Err(PendingRoute::UnresolvedTransport); };
    let FieldDestination::Installed(path) = &destination.destination else { return Err(PendingRoute::Escape); };
    let Some(storage @ SemanticStorageFact::Local(_)) = path.storage_root()
        else { return Err(PendingRoute::UnknownHolder); };
    let container = input.bindings.get(storage).copied().flatten()
        .and_then(|index| facts.bindings.get(index)).ok_or(PendingRoute::UnknownHolder)?;
    if container.install != destination.commit || container.success_edge.is_some() {
        return Err(PendingRoute::UnresolvedTransport);
    }
    let transfers = super::ownership_transport::installed_backing_moves(
        path.clone(), facts, &observed.moved_storage, &input.uncertain_moves);
    if !transfers.unresolved.is_empty() { return Err(PendingRoute::UnresolvedTransport); }
    let holders = transfers.holders.iter().enumerate().map(|(index, path)| (path, Holder(index)))
        .collect::<HashMap<_, _>>();
    let binding = |path: &Path| input.bindings.get(path.storage_root()?).copied().flatten()
        .and_then(|index| facts.bindings.get(index));
    let mut endpoints = BTreeMap::<Point, Vec<Holder>>::new();
    for path in &transfers.holders {
        let site = binding(path).ok_or(PendingRoute::UnknownHolder)?;
        let end = site.lexical_exit.ok_or(PendingRoute::UnknownHolder)?;
        endpoints.entry(end).or_default().push(holders[path]);
    }
    let overlaps = |place: &super::ownership_prepare::PreparedPlace| match &place.root {
        PlaceRoot::Storage(candidate) => {
            let selected = place_path(place);
            transfers.holders.iter().filter(|path| path.storage_root() == Some(candidate))
                .any(|path| selected.as_ref().is_none_or(|other| path.overlaps(other)))
        }
        _ => false,
    };
    let family = input.loan_family(facts.sites.iter().filter(|borrow| overlaps(&borrow.place)).map(|borrow| borrow.loan));
    let dependent = |loan| family.contains(&loan);
    let publication = if let Some(output) = published_output {
        let mut slot = facts.checked_returns.iter().filter(|&&(position, _, _)| position == output);
        let Some(&(_, at, origin)) = slot.next() else {
            return Err(PendingRoute::IndependentFieldPublication { output });
        };
        if slot.next().is_some() || at != facts.completion {
            return Err(PendingRoute::IndependentFieldPublication { output });
        }
        // Multiple independent fields may move on one edge. A second
        // lane aliasing this backing cannot acquire its own receipt.
        // Likewise an unconstrained return supplies no disjoint proof.
        for &(position, endpoint, other) in &facts.checked_returns {
            if position == output { continue; }
            let loans = reaching_loans(&mut input.solver, endpoint, other);
            if loans.is_empty() || loans.into_iter().any(dependent) {
                return Err(PendingRoute::IndependentFieldPublication { output });
            }
        }
        let reached = reaching_loans(&mut input.solver, at, origin);
        let [loan] = reached.as_slice() else {
            return Err(PendingRoute::IndependentFieldPublication { output });
        };
        let returned = facts.sites.get(loan.0).filter(|site|
            dependent(*loan) && !input.solver.can_reissue(site.creation)
                && !input.topology.reachable_avoiding(facts.graph.entry, at, &[site.creation]))
            .and_then(|site| place_path(&site.place))
            .ok_or(PendingRoute::IndependentFieldPublication { output })?;
        let mut selected = transfers.holders.iter().filter(|holder| holder.storage_root() == returned.storage_root()
            && matches!(returned.suffix().strip_prefix(holder.suffix()),
                Some([super::ownership_subplaces::Segment::Index(_)])));
        let descriptor = selected.next().ok_or(PendingRoute::IndependentFieldPublication { output })?;
        if selected.next().is_some() {
            return Err(PendingRoute::IndependentFieldPublication { output });
        }
        let selections = AllocatorSelections::new(facts, observed, input.topology);
        let version = lexical_allocator_version(facts, &selections, input.topology, &site.allocator)
            .ok_or(PendingRoute::IndependentFieldPublication { output })?;
        Some((holders[descriptor], (descriptor.clone(), returned, version), *loan))
    } else { None };
    // Only a statically matched whole projection may release the saved
    // field receipt. An overlapping parent or unknown index does not
    // identify the backing the assignment actually replaced.
    let discarded = facts.old_value_discards.iter().filter(|discard| holders.contains_key(&discard.source)
        && input.solver.is_reachable(discard.previous) && input.solver.is_reachable(discard.discarded))
        .collect::<Vec<_>>();
    let mut saved_at = HashMap::new();
    for discard in &discarded {
        if saved_at.insert((discard.previous, &discard.source), ()).is_some() {
            return Err(PendingRoute::UnresolvedTransport);
        }
    }
    let covered_exchange_write = |row: &super::ownership_prepare::AccessOccurrence| {
        if row.intent != AccessIntent::Write { return false; }
        let Some(path) = place_path(&row.place) else { return false; };
        let at = facts.points[&row.point];
        transfers.installed.iter().any(|movement|
            (movement.permutation.is_some() && movement.installed == at && movement.to.overlaps(&path))
            || (movement.retained_overwrite == Some(at) && movement.from.overlaps(&path)))
            || discarded.iter().any(|discard| discard.overwritten == at && discard.source == path)
    };
    if facts.places.iter().any(|row| matches!(row.intent, AccessIntent::ExposeRawAddress | AccessIntent::Write)
            && overlaps(&row.place) && input.solver.is_reachable(facts.points[&row.point])
            && !covered_exchange_write(row))
        || observed.call_ports.outputs.iter().any(|(&output, loans)| loans.iter().copied().any(|loan|
            dependent(loan) && !(published_output == Some(output)
                && publication.as_ref().is_some_and(|(_, _, selected)| *selected == loan))))
        || observed.call_ports.arguments.iter().flat_map(|ports| ports.values().flatten()).copied().any(dependent)
        || observed.call_ports.projected_arguments(facts)
            .flat_map(|(_, loans)| loans).copied().any(dependent)
        || observed.call_ports.projected_outputs(facts).flat_map(|(_, loans)| loans).copied().any(dependent)
        || observed.captured_call_values.iter().flat_map(|row| &row.possible_loans).copied().any(dependent)
        || observed.escaping_captures().flat_map(|row| &row.possible_loans).copied().any(dependent)
        || observed.environment_cells.iter().any(|row| row.cell.owner == facts.root
            && transfers.holders.iter().any(|path| path.storage_root() == Some(&row.cell.storage))
            && !confined_reads.contains(&row.cell.storage))
        || observed.referent_uses.iter().any(|row|
            row.mode == super::ownership_flow::ReferentIntent::RawAddress
                && reaching_loans(&mut input.solver, row.at, row.origin).into_iter().any(dependent))
    {
        return Err(PendingRoute::Escape);
    }
    let temporary = Holder(holders.len());
    let installed_member = holders[path];
    let mut stage = BTreeMap::<Point, Vec<Effect>>::new();
    stage.entry(destination.commit).or_default().push(Effect::ProjectMove { from: temporary, to: installed_member });
    for (operation, (event, trace)) in observed.resources.iter().enumerate() {
        if !input.solver.is_reachable(event.point) { continue; }
        let operand = match event.intent {
            ResourceIntent::ReleaseChecked { reference } | ResourceIntent::Invalidate { reference }
            | ResourceIntent::Rebind { reference, .. } => reference,
            ResourceIntent::AllocateRaw { .. } => continue,
            _ => return Err(PendingRoute::UnresolvedRelease),
        };
        let trace = trace.as_ref().filter(|row| !row.incomplete && row.external.is_empty())
            .ok_or(PendingRoute::UnresolvedRelease)?;
        let mut targets = Vec::with_capacity(trace.roots.len());
        for &loan in &trace.roots {
            let target = if let Some(path) = trace.projected_roots.get(&loan) {
                path.clone()
            } else if let Some(binding) = trace.exact_binding_roots.get(&loan) {
                Path::stored(&facts.bindings[*binding].storage)
            } else { return Err(PendingRoute::UnresolvedRelease); };
            if transfers.holders.iter().any(|path| path.overlaps(&target)) {
                targets.push((loan, target));
            }
        }
        if targets.is_empty() && !trace.roots.is_empty() { continue; }
        let [(loan, target)] = targets.as_slice() else { return Err(PendingRoute::UnresolvedRelease); };
        let holder = *holders.get(target).ok_or(PendingRoute::UnresolvedRelease)?;
        let direct = facts.points.get(&SemanticFlowPoint::Execute(operand)).copied()
            .ok_or(PendingRoute::UnresolvedRelease)?;
        if trace.roots.len() != 1 || trace.operand != [*loan] ||
            facts.sites.get(loan.0).is_none_or(|site| site.creation != direct)
            || input.topology.reachable_avoiding(facts.graph.entry, event.point, &[birth.from])
        {
            return Err(PendingRoute::UnresolvedRelease);
        }
        let mut continuations = observed.continuations_at(operation);
        let Some(first) = continuations.next() else { return Err(PendingRoute::UnresolvedRelease); };
        if std::iter::once(first).chain(continuations).any(|row| row.live_after.iter().copied().any(|loan|
            dependent(loan) || super::ownership_conflicts::resolved_loan_place(facts, &mut input.solver, loan)
                .and_then(|place| place_path(&place)).is_none_or(|other|
                    transfers.holders.iter().any(|path| path.overlaps(&other)))))
        {
            return Err(PendingRoute::DependentLoan);
        }
        let effect = match event.intent {
            ResourceIntent::ReleaseChecked { .. } => Effect::ExplicitRelease(holder),
            ResourceIntent::Invalidate { .. } => Effect::Invalidate(holder),
            ResourceIntent::Rebind { .. } => Effect::Rebind { owner: holder, at: event.point },
            _ => unreachable!("checked operation selected above"),
        };
        stage.entry(event.point).or_default().push(effect);
    }
    for (index, movement) in transfers.installed.iter().enumerate() {
        let receiving = binding(&movement.to).ok_or(PendingRoute::UnknownHolder)?;
        if movement.permutation.is_none()
            && (receiving.install != movement.installed || receiving.success_edge.is_some())
        {
            return Err(PendingRoute::UnresolvedTransport);
        }
        let handoff = Holder(temporary.0 + index + 1);
        stage.entry(movement.taken).or_default().push(Effect::ProjectMove {
            from: holders[&movement.from], to: handoff,
        });
        stage.entry(movement.installed).or_default().push(Effect::ProjectMove {
            from: handoff, to: holders[&movement.to],
        });
    }
    let mut snapshots = BTreeMap::new();
    for (index, discard) in discarded.into_iter().enumerate() {
        let saved = Holder(temporary.0 + transfers.installed.len() + index + 1);
        snapshots.insert(saved, (discard.previous, discard.source.clone()));
        stage.entry(discard.previous).or_default().push(Effect::ProjectMove {
            from: holders[&discard.source], to: saved,
        });
        stage.entry(discard.discarded).or_default().push(Effect::EndScope(saved));
    }
    let mut effects = BTreeMap::<usize, Vec<Effect>>::new();
    effects.entry(placement.materialization).or_default().push(Effect::Materialize(temporary));
    // Overlay only the incident edges of an effect, rather than scan
    // every CFG edge again for each separately qualified field.
    let incoming = input.topology.incoming();
    for (point, moves) in stage {
        for &edge in input.topology.outgoing(point) {
            effects.entry(edge).or_default().extend(moves.iter().copied());
        }
    }
    if let Some((holder, _, _)) = &publication {
        for &(edge, _) in incoming.at(facts.completion) {
            effects.entry(edge).or_default().push(Effect::TransferToCaller(*holder));
        }
    }
    for (endpoint, ends) in endpoints {
        for &(edge, _) in incoming.at(endpoint) {
            effects.entry(edge).or_default().extend(ends.iter().copied().map(Effect::EndScope));
        }
    }
    let obligations = validate_anchored(input.topology, State::Unmaterialized, ReleasePolicy::Individual,
        &[facts.completion], &effects);
    if let (Some(output), Some((holder, _, _))) = (published_output, &publication) {
        if obligations.at.get(&facts.completion) != Some(&BTreeSet::from([State::Transferred]))
            || obligations.handoffs.is_empty() || !obligations.conditional_handoffs.is_empty()
            || obligations.handoffs.iter().any(|handoff| handoff.holder != *holder)
        {
            return Err(PendingRoute::IndependentFieldPublication { output });
        }
    }
    // Check dependent loans only at an actual release of this backing.
    // An earlier lexical scope that no longer owns it cannot discharge it.
    for action in &obligations.release {
        let edge = &facts.graph.edges[action.edge];
        let candidates = input.solver.candidates_at(edge.to).filter(|(loan, _)| dependent(*loan))
            .collect::<Vec<_>>();
        if candidates.into_iter().any(|(loan, origin)| input.solver.reaches_via(action.edge, origin, loan)) {
            return Err(PendingRoute::DependentLoan);
        }
    }
    let live_terminal_owner = facts.terminal.and_then(|point| obligations.at.get(&point))
        .is_some_and(|rows| rows.iter().any(|state| state.owner().is_some()));
    Ok(LocalFieldRelease { holders: transfers.holders, snapshots, obligations, live_terminal_owner,
        published_descriptor: publication.map(|(_, descriptor, _)| descriptor) })
}

/// Schedule one already-materialized backing received into an exact
/// caller binding. There is no caller allocation to repeat; returning the
/// owner again or switching slots requires another matched handoff.
pub(super) struct ImportedReleaseRoute {
    pub(super) route: LocalReleaseRoute,
    pub(super) authored_releases: Vec<Point>,
}

pub(super) fn local_imported_reference_release(
    input: &mut ReleaseInputs<'_>,
    invocation: usize,
    receivers: &[(usize, usize)],
    optional_owner: bool,
    replacement: Option<(Point, Point)>,
) -> Result<ImportedReleaseRoute, PendingRoute> {
    let facts = input.facts;
    let observed = input.observed;
    let call = facts.calls.get(invocation).ok_or(PendingRoute::UnresolvedTransport)?;
    let &(_, primary) = receivers.first().ok_or(PendingRoute::UnknownHolder)?;
    let first = facts.bindings.get(primary).ok_or(PendingRoute::UnknownHolder)?;
    let endpoint = first.lexical_exit.ok_or(PendingRoute::UnknownHolder)?;
    let SemanticFlowPoint::Execute(node @ SemanticNode::Expression(_)) = call.invocation.execution
        else { return Err(PendingRoute::UnresolvedTransport); };
    let normal = *facts.points.get(&SemanticFlowPoint::Leave(node)).ok_or(PendingRoute::UnresolvedTransport)?;
    let installed = if let Some((previous, installed)) = replacement {
        if receivers.len() != 1 || !input.solver.is_reachable(previous)
            || input.topology.reachable_avoiding(facts.graph.entry, installed, &[previous])
            || input.topology.reachable_avoiding(facts.graph.entry, installed, &[normal])
        { return Err(PendingRoute::UnknownPlacement); }
        let origin = *facts.keys.get(&super::ownership_flow::OriginKey::Slot(first.storage.clone()))
            .ok_or(PendingRoute::UnknownPlacement)?;
        if !input.solver.always_resolved_by(previous, origin, &HashSet::new(), Some(&facts.authored_null_values)) {
            return Err(PendingRoute::UnknownPlacement);
        }
        installed
    } else { first.install };

    let mut roots = Vec::new();
    let mut slots = HashSet::new();
    for &(output, receiver) in receivers {
        let site = facts.bindings.get(receiver).ok_or(PendingRoute::UnknownHolder)?;
        if site.success_edge.is_some() || site.allocator.is_some()
            || !matches!(site.storage, SemanticStorageFact::Local(_))
            || !matches!(site.ty, SemanticType::CheckedReference { .. })
            || site.install != first.install || site.lexical_exit != Some(endpoint)
            || !slots.insert(&site.storage)
        {
            return Err(PendingRoute::UnknownPlacement);
        }
        roots.push(facts.call_loans.iter().find(|row|
            row.invocation == invocation && row.output == output && row.projection.is_none())
            .ok_or(PendingRoute::UnresolvedTransport)?.loan);
    }
    let family = input.loan_family(roots);
    let tracks = |candidate: &Loan| family.contains(candidate);
    let mut explicit_releases = BTreeSet::new();
    let mut releasing_calls = HashSet::new();
    for (index, (event, trace)) in observed.resources.iter().enumerate() {
        if !input.solver.is_reachable(event.point) || matches!(event.intent, ResourceIntent::AllocateRaw { .. }) {
            continue;
        }
        let ResourceIntent::ReleaseChecked { reference } = event.intent else {
            return Err(PendingRoute::UnresolvedRelease);
        };
        let Some(trace) = trace.as_ref().filter(|row| !row.incomplete) else {
            return Err(PendingRoute::UnresolvedRelease);
        };
        let direct_standard = !trace.roots.is_empty() && trace.external.is_empty()
            && trace.roots.iter().all(|loan| !tracks(loan)
                && trace.exact_binding_roots.get(loan).and_then(|&index| facts.bindings.get(index))
                    .is_some_and(|site| !slots.contains(&site.storage) && site.allocator.is_none()
                        && matches!(site.storage, SemanticStorageFact::Local(_))
                        && site.initializes_value && (matches!(site.ty, SemanticType::Primitive(_))
                            || super::ownership_prepare::fixed_scalar_array(&site.ty)
                            || matches!(&site.ty, SemanticType::RuntimeArray { element }
                                if matches!(element.as_ref(), SemanticType::Primitive(_))))));
        if direct_standard { continue; }
        let [operand] = trace.operand.as_slice() else { return Err(PendingRoute::UnresolvedRelease); };
        if optional_owner || !tracks(operand) || !trace.roots.is_empty() || trace.external.len() != 1
            || !trace.external.iter().all(tracks)
        {
            return Err(PendingRoute::UnresolvedRelease);
        }
        // This solver already linked the incoming checked result to
        // the caller receipt. Do not derive an address or a release
        // operation from that public reference.
        let mut authored = facts.calls.iter().enumerate().filter(|(_, row)|
            row.point == event.point && row.invocation.resource_intent().ok().flatten()
                == Some(ResourceIntent::ReleaseChecked { reference }));
        let (call_index, _) = authored.next().ok_or(PendingRoute::UnresolvedRelease)?;
        if authored.next().is_some() || !releasing_calls.insert(call_index)
            || !explicit_releases.insert(event.point)
        {
            return Err(PendingRoute::UnresolvedRelease);
        }
        let mut continuations = observed.continuations_at(index);
        let first = continuations.next().ok_or(PendingRoute::UnresolvedRelease)?;
        if std::iter::once(first).chain(continuations).any(|row| row.live_after.iter().any(tracks)
            || !row.unknown_live_origins.is_empty())
        {
            return Err(PendingRoute::DependentLoan);
        }
    }
    if observed.call_ports.outputs.values().flatten().any(tracks)
        || observed.call_ports.projected_outputs(facts).flat_map(|(_, loans)| loans).any(tracks)
        || observed.call_ports.arguments.iter().enumerate()
            .filter(|(index, _)| !releasing_calls.contains(index))
            .flat_map(|(_, ports)| ports.values().flatten()).any(tracks)
        || observed.call_ports.projected_arguments(facts).flat_map(|(_, loans)| loans).any(tracks)
        || observed.captured_call_values.iter().flat_map(|row| &row.possible_loans).any(tracks)
        || observed.escaping_captures().flat_map(|row| &row.possible_loans).any(tracks)
        || observed.environment_cells.iter().any(|row| row.cell.owner == facts.root && slots.contains(&row.cell.storage))
        || observed.moved_storage.iter().any(|row| matches!(&row.place.root,
            PlaceRoot::Storage(storage) if slots.contains(storage)))
        || facts.places.iter().any(|row| matches!(&row.place.root,
            PlaceRoot::Storage(storage) if slots.contains(storage))
            && matches!(row.intent, AccessIntent::Write | AccessIntent::ExposeRawAddress | AccessIntent::Borrow(_))
            && input.solver.is_reachable(facts.points[&row.point])
            && !(replacement.is_some() && row.intent == AccessIntent::Write && facts.points[&row.point] == installed))
        || observed.referent_uses.iter().any(|row| row.mode == super::ownership_flow::ReferentIntent::RawAddress
            && reaching_loans(&mut input.solver, row.at, row.origin).iter().any(tracks))
    {
        return Err(PendingRoute::Escape);
    }
    let temporary = Holder(facts.bindings.len());
    let owner = Holder(primary);
    let mut overlay = BTreeMap::<usize, Vec<Effect>>::new();
    let mut has_normal_return = false;
    for &edge in input.topology.outgoing(call.point) {
        if facts.graph.edges[edge].to != normal { continue; }
        has_normal_return = true;
        overlay.entry(edge).or_default().push(if optional_owner {
            Effect::AcquireTransferredIfPresent(temporary)
        } else { Effect::AcquireTransferred(temporary) });
    }
    if !has_normal_return { return Err(PendingRoute::UnresolvedTransport); }
    for &edge in input.topology.outgoing(installed) {
        overlay.entry(edge).or_default().push(if optional_owner {
            Effect::ProjectMove { from: temporary, to: owner }
        } else { Effect::Move { from: temporary, to: owner } });
    }
    for &execution in &explicit_releases {
        for &edge in input.topology.outgoing(execution) {
            overlay.entry(edge).or_default().push(Effect::ReleaseTransportedReceipt(owner));
        }
    }
    let candidates = input.solver.candidates_at(endpoint).filter(|(candidate, _)| family.contains(candidate))
        .collect::<Vec<_>>();
    for &(edge, _) in input.topology.incoming().at(endpoint) {
        if candidates.iter().any(|&(candidate, origin)| input.solver.reaches_via(edge, origin, candidate)) {
            return Err(PendingRoute::DependentLoan);
        }
        overlay.entry(edge).or_default().push(Effect::EndScope(owner));
    }
    let obligations = validate_anchored(input.topology, State::Unmaterialized, ReleasePolicy::Individual,
        &[facts.completion], &overlay);
    let terminal_states = facts.terminal.and_then(|point| obligations.at.get(&point))
        .cloned().unwrap_or_default();
    Ok(ImportedReleaseRoute { authored_releases: explicit_releases.into_iter().collect(),
        route: LocalReleaseRoute { holders: BTreeSet::from([primary]), published: None, returned_addresses: Vec::new(),
            returned_alias_outputs: Vec::new(), returned_allocator_version: None, argument: None, obligations, terminal_states } })
}

/// The selected result was authored as discarded by the receiver.
/// It gets a short-lived obligation from invocation completion to the
/// actual discard point, with no synthetic lexical slot or allocation.
pub(super) fn local_discarded_reference_release(
    input: &mut ReleaseInputs<'_>,
    invocation: usize,
    output: usize,
    discard: Point,
    optional_owner: bool,
) -> Result<LocalReleaseRoute, PendingRoute> {
    let facts = input.facts;
    let call = facts.calls.get(invocation).ok_or(PendingRoute::UnresolvedTransport)?;
    let SemanticFlowPoint::Execute(node @ SemanticNode::Expression(_)) = call.invocation.execution
        else { return Err(PendingRoute::UnresolvedTransport); };
    let normal = *facts.points.get(&SemanticFlowPoint::Leave(node)).ok_or(PendingRoute::UnresolvedTransport)?;
    let loan = facts.call_loans.iter().find(|row|
        row.invocation == invocation && row.output == output && row.projection.is_none())
        .ok_or(PendingRoute::UnresolvedTransport)?.loan;
    let family = input.loan_family([loan]);
    if input.observed.resources.iter().any(|(event, _)| input.solver.is_reachable(event.point)
        && !matches!(event.intent, ResourceIntent::AllocateRaw { .. }))
    {
        return Err(PendingRoute::UnresolvedRelease);
    }
    let owner = Holder(0); // Private to this single already-materialized backing.
    let mut actions = BTreeMap::<usize, Vec<Effect>>::new();
    let mut got = false;
    let mut dropped = false;
    for (edge, row) in facts.graph.edges.iter().enumerate() {
        if facts.graph.impossible.contains(&edge) || !input.solver.is_reachable(row.from) { continue; }
        if row.from == call.point && row.to == normal {
            actions.entry(edge).or_default().push(if optional_owner {
                Effect::AcquireTransferredIfPresent(owner)
            } else { Effect::AcquireTransferred(owner) });
            got = true;
        }
        if row.from == discard {
            let live = input.solver.candidates_at(row.to).filter(|(loan, _)| family.contains(loan))
                .collect::<Vec<_>>();
            if live.into_iter().any(|(loan, origin)| input.solver.reaches_via(edge, origin, loan)) {
                return Err(PendingRoute::DependentLoan);
            }
            actions.entry(edge).or_default().push(Effect::EndScope(owner));
            dropped = true;
        }
    }
    if !got || !dropped { return Err(PendingRoute::UnresolvedTransport); }
    let obligations = validate_anchored(input.topology, State::Unmaterialized, ReleasePolicy::Individual,
        &[facts.completion], &actions);
    let terminal_states = facts.terminal.and_then(|point| obligations.at.get(&point))
        .cloned().unwrap_or_default();
    Ok(LocalReleaseRoute { holders: BTreeSet::from([0]), published: None, returned_addresses: Vec::new(), returned_alias_outputs: Vec::new(), returned_allocator_version: None, argument: None,
        obligations, terminal_states })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ArgumentDeparture {
    pub(super) selection: Point,
    pub(super) execution: Point,
    pub(super) position: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum OwnerDeparture {
    Return(usize),
    ThroughReference(usize),
    Argument(ArgumentDeparture),
}

#[derive(Clone, Copy)]
enum OwnerEntry {
    Binding(Placement),
    StandardFormal(usize),
}

pub(super) fn local_release_route(
    facts: &LocalOriginFacts,
    observed: &BodyObservations,
    placement: Placement,
) -> Result<LocalReleaseRoute, PendingRoute> {
    local_release_route_with(&mut ReleaseInputs::new(facts, observed), placement)
}

pub(super) fn local_release_route_with(
    input: &mut ReleaseInputs<'_>,
    placement: Placement,
) -> Result<LocalReleaseRoute, PendingRoute> {
    route_owner(input, OwnerEntry::Binding(placement), None)
}

/// Candidate standard-allocator handoff through a selected by-value
/// result. It cannot be used to prove a custom allocator/captured region
/// survives the same publication.
pub(super) fn standard_owner_handoff(
    input: &mut ReleaseInputs<'_>,
    placement: Placement,
    output: usize,
) -> Result<LocalReleaseRoute, PendingRoute> {
    route_owner(input, OwnerEntry::Binding(placement), Some(OwnerDeparture::Return(output)))
}

/// An escaping checked-reference output carries the backing, not the
/// local reference slot. Select this route only for the exact returned
/// address of a whole binding; branch joins and projected outputs are
/// deliberately not reduced to an unconditional handoff.
pub(super) fn standard_reference_handoff(
    input: &mut ReleaseInputs<'_>,
    placement: Placement,
    output: usize,
) -> Result<LocalReleaseRoute, PendingRoute> {
    route_owner(input, OwnerEntry::Binding(placement), Some(OwnerDeparture::ThroughReference(output)))
}

/// The caller has already transferred this standard backing into the
/// selected value parameter. The callee does not allocate it again.
pub(super) fn standard_formal_route(
    input: &mut ReleaseInputs<'_>,
    position: usize,
    publish: Option<usize>,
) -> Result<LocalReleaseRoute, PendingRoute> {
    route_owner(input, OwnerEntry::StandardFormal(position), publish.map(OwnerDeparture::Return))
}

/// Candidate transfer through a known value-call boundary. The callee
/// needs an independent entry obligation for this same selected formal.
pub(super) fn standard_argument_handoff(
    input: &mut ReleaseInputs<'_>,
    placement: Placement,
    departure: ArgumentDeparture,
) -> Result<LocalReleaseRoute, PendingRoute> {
    route_owner(input, OwnerEntry::Binding(placement), Some(OwnerDeparture::Argument(departure)))
}

struct PublishedReference {
    loans: HashSet<Loan>,
    origin: Origin,
    holder: usize,
    optional: bool,
    addresses: Vec<Path>,
}

fn route_owner(
    input: &mut ReleaseInputs<'_>,
    entry: OwnerEntry,
    departure: Option<OwnerDeparture>,
) -> Result<LocalReleaseRoute, PendingRoute> {
    let facts = input.facts;
    let observed = input.observed;
    let local_count = facts.bindings.len();
    let binding = |storage: &SemanticStorageFact| match storage {
        SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position }) if *position < input.formals.len()
            => Some(local_count + position),
        _ => input.bindings.get(storage).copied().flatten(),
    };
    let storage = |index: usize| {
        if let Some(site) = facts.bindings.get(index) { return Some(&site.storage); }
        input.formals.get(index.checked_sub(local_count)?)
    };
    let (receiver, birth_edge, initial, policy, returned_allocator_version) = match entry {
        OwnerEntry::Binding(placement) => {
            let birth = facts.bindings.get(placement.receiver).ok_or(PendingRoute::UnknownPlacement)?;
            let edge = facts.graph.edges.get(placement.materialization).ok_or(PendingRoute::UnknownPlacement)?;
            if birth.success_edge.map_or(edge.from != birth.install, |edge| edge != placement.materialization) {
                return Err(PendingRoute::UnknownPlacement);
            }
            let returned_allocator_version = if let (Some(departure), Some(allocator)) = (departure, birth.allocator.as_ref()) {
                // A region-owning result has a different token and
                // transfer rule. This path certifies only an individual
                // allocation and its exact sampled callback.
                if !matches!(departure, OwnerDeparture::ThroughReference(_) | OwnerDeparture::Return(_))
                    || allocator.protocol.free.is_none() || allocator.protocol.free_all.is_some()
                {
                    return Err(PendingRoute::Escape);
                }
                let selections = AllocatorSelections::new(facts, observed, input.topology);
                Some(lexical_allocator_version(facts, &selections, input.topology, allocator)
                    .ok_or(PendingRoute::Escape)?)
            } else { None };
            let policy = match birth.allocator.as_ref().map(|allocator| &allocator.protocol) {
                None => ReleasePolicy::Individual,
                Some(row) if row.free.is_some() && row.free_all.is_some() => ReleasePolicy::IndividualAndRegion,
                Some(row) if row.free.is_some() => ReleasePolicy::Individual,
                Some(_) => return Err(PendingRoute::UnresolvedRelease),
            };
            (placement.receiver, Some(placement.materialization), State::Unmaterialized, policy, returned_allocator_version)
        }
        OwnerEntry::StandardFormal(position) if position < input.formals.len() => {
            let receiver = local_count + position;
            (receiver, None, State::Owned(Holder(receiver)), ReleasePolicy::Individual, None)
        }
        OwnerEntry::StandardFormal(_) => return Err(PendingRoute::UnknownHolder),
    };
    let base = local_count + input.formals.len();

    let mut reached_holders = BTreeSet::new();
    let mut forwarded = Vec::new();
    let mut publications = Vec::new();
    let mut work = vec![receiver];
    while let Some(index) = work.pop() {
        if !reached_holders.insert(index) {
            continue;
        }
        for &moved in input.by_source.get(storage(index).ok_or(PendingRoute::UnknownHolder)?).into_iter().flatten() {
            let entry = &observed.moved_storage[moved];
            let mut consumers = entry.destinations.iter();
            let output = consumers.next().copied().ok_or(PendingRoute::UnresolvedTransport)?;
            if consumers.next().is_some() || !entry.place.steps.is_empty() || input.uncertain_moves.contains(&moved) {
                return Err(PendingRoute::UnresolvedTransport);
            }
            let transfer = &facts.transfers[output];
            match &transfer.target {
                TransferTarget::Binding(target) => {
                    let destination = binding(target).ok_or(PendingRoute::UnknownHolder)?;
                    forwarded.push((entry.at, transfer.commit, index, destination));
                    work.push(destination);
                }
                TransferTarget::Published { output, .. } if transfer.commit == facts.completion
                    && departure == Some(OwnerDeparture::Return(*output)) =>
                    publications.push((entry.at, index, None)),
                TransferTarget::Argument { selection, position }
                    if departure == Some(OwnerDeparture::Argument(ArgumentDeparture {
                        selection: *selection, execution: transfer.commit, position: *position,
                    })) => publications.push((entry.at, index, Some(transfer.commit))),
                TransferTarget::Published { .. } if transfer.commit == facts.completion => return Err(PendingRoute::Escape),
                _ => return Err(PendingRoute::UnresolvedTransport),
            }
        }
    }

    let address_guards = facts.bindings.get(receiver).filter(|site| site.success_edge.is_some()).map(|binding| {
        facts.allocation_address_guards.iter().filter_map(|(&edge, (slot, live))|
            (slot == &binding.storage).then_some((edge, *live))).collect::<HashMap<_, _>>()
    });
    let mut birth_paths = None;
    let qualified_paths = std::cell::OnceCell::new();
    let mut prove_reference_output = |position| -> Result<PublishedReference, PendingRoute> {
        let mut producers = facts.checked_returns.iter().filter(|&&(index, _, _)| index == position);
        let &(_, at, origin) = producers.next().ok_or(PendingRoute::Escape)?;
        if producers.next().is_some() || at != facts.completion {
            return Err(PendingRoute::Escape);
        }
        let Some(occurrence) = facts.keys.iter().find_map(|(key, &value)| match key {
            OriginKey::Value { occurrence, output: 0 } if value == origin => Some(*occurrence),
            _ => None,
        }) else { return Err(PendingRoute::Escape); };
        let creation = facts.points.get(&SemanticFlowPoint::Execute(SemanticNode::Expression(occurrence)))
            .ok_or(PendingRoute::Escape)?;
        let reaching = reaching_loans(&mut input.solver, at, origin);
        let loans = reaching.iter().copied().collect::<HashSet<_>>();
        let mut addresses = reaching.iter().map(|&loan| {
            let site = facts.sites.get(loan.0).ok_or(PendingRoute::Escape)?;
            if input.solver.can_reissue(site.creation) { return Err(PendingRoute::Escape); }
            let address = place_path(&site.place).ok_or(PendingRoute::Escape)?;
            if !facts.qualified_field_routes.is_empty() {
                let (installed, open) = qualified_paths.get_or_init(|| {
                    let mut installed = HashMap::<_, Vec<_>>::new();
                    let mut open = HashSet::new();
                    for route in &facts.qualified_field_routes {
                        let mut unresolved = route.open;
                        for moved in &route.destinations {
                            let FieldDestination::Installed(path) = &moved.destination else { continue; };
                            let transfers = super::ownership_transport::installed_backing_moves(
                                path.clone(), facts, &observed.moved_storage, &input.uncertain_moves,
                            );
                            unresolved |= !transfers.unresolved.is_empty();
                            for holder in transfers.holders {
                                if let Some(root) = holder.storage_root().cloned() {
                                    installed.entry(root).or_default().push(holder);
                                }
                            }
                        }
                        if unresolved {
                            if let Some(super::SemanticProjection::Field { owner, name, .. }) =
                                facts.qualified_fields.get(route.qualification).map(|site| &site.field) {
                                open.insert((owner, name.as_str()));
                            }
                        }
                    }
                    (installed, open)
                });
                let installed_field = address.storage_root().and_then(|root| installed.get(root))
                    .is_some_and(|paths| paths.iter().any(|path| path.contains(&address) || address.contains(path)));
                let unresolved = !open.is_empty() && site.place.steps.iter().any(|step| match step {
                    super::ownership_prepare::PlaceStep::Field(super::SemanticProjection::Field { owner, name, .. }) =>
                        open.contains(&(owner, name.as_str())),
                    _ => false,
                });
                if installed_field || unresolved {
                    // A returned subplace can borrow this backing; a
                    // returned ancestor can carry its entire descriptor.
                    // Neither relationship authenticates the field's
                    // independent release via the outer binding receipt.
                    return Err(PendingRoute::IndependentFieldPublication { output: position });
                }
            }
            Ok((site.creation, address))
        });
        let (first_birth, address) = addresses.next().ok_or(PendingRoute::Escape)??;
        let mut paths = vec![address];
        let source = paths[0].storage_root().ok_or(PendingRoute::Escape)?;
        let holder = binding(source).filter(|holder| reached_holders.contains(holder)).ok_or(PendingRoute::Escape)?;
        for alternative in addresses {
            let (_, other) = alternative?;
            if other.storage_root() != paths[0].storage_root() { return Err(PendingRoute::Escape); }
            if !paths.contains(&other) { paths.push(other); }
        }
        let direct = loans.len() == 1 && first_birth == *creation
            && !input.topology.reachable_avoiding(facts.graph.entry, at, &[*creation]);
        // Returning an address of a fallible binding can publish the
        // original owner only on paths where it materialized. A projected
        // address must prove this correlation for the exact public lane.
        let mut optional = false;
        if let Some(success) = facts.bindings.get(receiver).and_then(|site| site.success_edge) {
            let materialized = input.topology.destinations[success];
            optional = input.topology.only_reachable_incoming(materialized) != Some(success)
                || loans.iter().any(|loan| input.topology.reachable_avoiding(facts.graph.entry,
                    facts.sites[loan.0].creation, &[materialized]));
            if optional {
                if holder != receiver || !forwarded.is_empty()
                    || observed.resources.iter().any(|(operation, _)| input.solver.is_reachable(operation.point)
                        && !matches!(operation.intent, ResourceIntent::AllocateRaw { .. })) {
                    return Err(PendingRoute::Escape);
                }
                if !direct || !paths[0].suffix().is_empty() {
                    let binding = &facts.bindings[receiver];
                    let failure = binding.failure_edge.ok_or(PendingRoute::Escape)?;
                    if facts.places.iter().any(|row| row.intent == AccessIntent::Write
                        && input.solver.is_reachable(facts.points[&row.point]))
                    {
                        return Err(PendingRoute::Escape);
                    }
                    let address_guards = address_guards.as_ref().ok_or(PendingRoute::Escape)?;
                    let partition = birth_paths.get_or_insert_with(|| {
                        input.solver.observe_birth_paths(super::ownership_origins::BirthPartition {
                            success, failure, address_guards,
                        })
                    }).as_ref().map_err(|&why| PendingRoute::UnresolvedFalliblePublication { output: position, why })?;
                    input.solver.matches_birth_partition(at, origin, &loans, &facts.authored_null_values, partition)
                        .map_err(|why| PendingRoute::UnresolvedFalliblePublication { output: position, why })?;
                }
            }
        }
        if !optional && !direct && !input.solver.always_carried_by(at, origin, &loans) {
            return Err(PendingRoute::Escape);
        }
        Ok(PublishedReference { loans, origin, holder, optional, addresses: paths })
    };
    let mut returned_references = BTreeMap::<usize, PublishedReference>::new();
    if let Some(OwnerDeparture::ThroughReference(primary)) = departure {
        let primary_plan = prove_reference_output(primary)?;
        let holder = primary_plan.holder;
        let optional = primary_plan.optional;
        returned_references.insert(primary, primary_plan);
        for (&output, loans) in &observed.call_ports.outputs {
            if output == primary || !loans.iter().any(|loan| facts.sites.get(loan.0).is_some_and(|site|
                matches!(&site.place.root, PlaceRoot::Storage(storage)
                    if binding(storage).is_some_and(|holder| reached_holders.contains(&holder)))))
            {
                continue;
            }
            let sibling = prove_reference_output(output)?;
            // Both optional aliases must be exact direct addresses of
            // this same binding's materialization. A branch with a
            // different publication condition requires its own partition.
            if sibling.holder != holder || sibling.optional != optional {
                return Err(PendingRoute::Escape);
            }
            returned_references.insert(output, sibling);
        }
    }
    drop(prove_reference_output);

    if departure.is_some() && publications.is_empty() && returned_references.is_empty() {
        return Err(PendingRoute::UnresolvedTransport);
    }
    if facts.dynamic_writes.iter().any(|write| observed.reachable_dynamic_writes.contains(&write.at)
        && match &write.place.root {
            PlaceRoot::Storage(storage) => !binding(storage).is_some_and(|index| !reached_holders.contains(&index)),
            _ => true,
        }) {
        return Err(PendingRoute::UnresolvedTransport);
    }
    let refers_to_route = |loan: super::ownership_origins::Loan| facts.sites.get(loan.0).is_some_and(|site| {
        matches!(&site.place.root, PlaceRoot::Storage(storage) if
            binding(storage).is_some_and(|index| reached_holders.contains(&index)))
    });
    let solver = &mut input.solver;
    let passes_through_aggregate = facts.projected_returns.iter()
        .map(|(_, point, origin)| (*point, *origin))
        .chain(facts.projected_arguments.iter().map(|(_, point, origin)| (*point, *origin)))
        .any(|(point, origin)| reaching_loans(solver, point, origin)
            .into_iter().any(refers_to_route));
    if passes_through_aggregate
        || observed.escaping_captures().flat_map(|row| &row.possible_loans)
            .copied().any(refers_to_route)
        || observed.call_ports.outputs.iter().any(|(&position, loans)| loans.iter().copied().any(|loan|
            refers_to_route(loan) && !returned_references.get(&position)
                .is_some_and(|returned| returned.loans.contains(&loan))))
        || observed.call_ports.arguments.iter().flat_map(|args| args.values().flatten()).copied().any(refers_to_route)
        || facts.places.iter().any(|row| {
            if row.intent != AccessIntent::ExposeRawAddress
                || !solver.is_reachable(facts.points[&row.point]) {
                return false;
            }
            match &row.place.root {
                // Taking the address of an unrelated declared scalar slot is
                // not an escape of this allocation. Unknown/indirect roots or
                // projected places may still reach the backing, so stay open.
                PlaceRoot::Storage(storage @ SemanticStorageFact::Local(_))
                    if row.place.steps.is_empty() && matches!(row.place.ty, super::SemanticType::Primitive(_))
                    => binding(storage).is_none_or(|holder| reached_holders.contains(&holder)),
                _ => true,
            }
        })
        || observed.environment_cells.iter().any(|cell|
            cell.cell.owner == facts.root && binding(&cell.cell.storage).is_some_and(|index| reached_holders.contains(&index))
                && observed.environment_cell_may_escape(facts, cell))
    {
        return Err(PendingRoute::Escape);
    }
    let mut start_actions = BTreeMap::<_, Vec<_>>::new();
    for (transfer, (take, put, from, to)) in forwarded.into_iter().enumerate() {
        let staged = Holder(base + transfer);
        start_actions.entry(take).or_default().push(Effect::ProjectMove { from: Holder(from), to: staged });
        start_actions.entry(put).or_default().push(Effect::ProjectMove { from: staged, to: Holder(to) });
    }
    let mut handoffs = Vec::new();
    if let Some(returned) = returned_references.values().next() {
        handoffs.push(if returned.optional { Effect::PublishIfOwned(Holder(returned.holder)) }
            else { Effect::TransferToCaller(Holder(returned.holder)) });
    }
    let mut call_handoffs = BTreeMap::<Point, Vec<Effect>>::new();
    let publication_base = base + start_actions.values().map(Vec::len).sum::<usize>();
    for (index, (at, owner, invocation)) in publications.into_iter().enumerate() {
        let staged = Holder(publication_base + index);
        start_actions.entry(at).or_default().push(Effect::ProjectMove { from: Holder(owner), to: staged });
        if let Some(invocation) = invocation {
            call_handoffs.entry(invocation).or_default().push(Effect::PublishIfOwned(staged));
        } else {
            handoffs.push(Effect::PublishIfOwned(staged));
        }
    }
    for (operation, (event, trace)) in observed.resources.iter().enumerate() {
        if !solver.is_reachable(event.point) { continue; }
        let reference = match event.intent {
            ResourceIntent::ReleaseChecked { reference } | ResourceIntent::Invalidate { reference }
            | ResourceIntent::Rebind { reference, .. } => reference,
            ResourceIntent::ReleaseAll { .. } | ResourceIntent::ReleaseRaw { .. } =>
                return Err(PendingRoute::UnresolvedRelease),
            ResourceIntent::AllocateRaw { .. } => continue,
        };
        let trace = trace.as_ref().filter(|trace| !trace.incomplete && trace.external.is_empty()
            && !trace.roots.is_empty()
            && trace.roots.iter().all(|loan| trace.exact_binding_roots.contains_key(loan)))
            .ok_or(PendingRoute::UnresolvedRelease)?;
        if trace.exact_binding_roots.values().all(|binding| !reached_holders.contains(binding)) {
            continue;
        }
        // Only an inline, exact checked address can authorize this
        // local model. A possibly null/aliased variable, subplace, or
        // returned loan requires an explicit separate authority proof.
        let at = facts.points.get(&SemanticFlowPoint::Execute(reference))
            .copied().ok_or(PendingRoute::UnresolvedRelease)?;
        let mut roots = trace.exact_binding_roots.iter();
        let (&loan, &binding) = roots.next().ok_or(PendingRoute::UnresolvedRelease)?;
        if roots.next().is_some() || trace.operand != [loan]
            || facts.sites.get(loan.0).is_none_or(|site| site.creation != at)
        {
            return Err(PendingRoute::UnresolvedRelease);
        }
        let mut continuations = observed.continuations_at(operation);
        let Some(first) = continuations.next() else { return Err(PendingRoute::UnresolvedRelease); };
        if std::iter::once(first).chain(continuations).any(|row|
            row.unknown_selector || !row.candidates_for_changed_owner.is_empty()
                || !row.unknown_live_origins.is_empty()
                || row.live_after.iter().copied().any(refers_to_route))
        {
            return Err(PendingRoute::DependentLoan);
        }
        let owner = Holder(binding);
        let effect = match event.intent {
            ResourceIntent::ReleaseChecked { .. } => Effect::ExplicitRelease(owner),
            ResourceIntent::Invalidate { .. } => Effect::Invalidate(owner),
            ResourceIntent::Rebind { .. } => Effect::Rebind { owner, at: event.point },
            _ => unreachable!("checked resource effects selected above"),
        };
        start_actions.entry(event.point).or_default().push(effect);
    }
    let mut endpoints = BTreeMap::<Point, Vec<Holder>>::new();
    for &index in &reached_holders {
        if !matches!(storage(index), Some(SemanticStorageFact::Local(_))) {
            return Err(PendingRoute::UnknownHolder);
        }
        let end = if let Some(site) = facts.bindings.get(index) {
            site.lexical_exit.ok_or(PendingRoute::UnknownHolder)?
        } else { facts.completion };
        endpoints.entry(end).or_default().push(Holder(index));
    }

    let mut required_reads = BTreeSet::new();
    if let OwnerEntry::Binding(placement) = entry {
        let original = &facts.bindings[placement.receiver];
        if original.success_edge.is_some() {
            let owns = |place: &PlaceRoot|
                matches!(place, PlaceRoot::Storage(storage) if *storage == original.storage);
            if facts.places.iter().any(|row| row.intent == AccessIntent::Write && row.place.steps.is_empty()
                && owns(&row.place.root))
            {
                // This slot may get another materialized backing. A
                // single-generation route cannot classify its reads.
                return Err(PendingRoute::UnresolvedTransport);
            }
            required_reads.extend(facts.places.iter().filter(|row| owns(&row.place.root)
                && matches!(row.intent, AccessIntent::Observe | AccessIntent::CallThroughPlace))
                .map(|row| facts.points[&row.point]));
            required_reads.extend(facts.value_sources.iter().filter(|row| match &row.source {
                ValueSource::Named(root) => owns(root),
                ValueSource::Place(place) => owns(&place.root),
                _ => false,
            }).map(|row| facts.points[&row.point]));
        }
    }
    // Overlay only the edges that move, publish, or retire this
    // backing. Do not rescan the whole body to rediscover each event.
    // Phases preserve the original order on any edge they share.
    let topology = input.topology;
    let mut actions = BTreeMap::<_, Vec<_>>::new();
    if let Some(birth) = birth_edge {
        actions.entry(birth).or_default().push(Effect::Materialize(Holder(receiver)));
    }
    for point in required_reads {
        for &edge in topology.outgoing(point) {
            actions.entry(edge).or_default().push(Effect::ReadOwned(Holder(receiver)));
        }
    }
    for by_point in [start_actions, call_handoffs] {
        for (point, effects) in by_point {
            for &edge in topology.outgoing(point) {
                actions.entry(edge).or_default().extend(effects.iter().copied());
            }
        }
    }
    let incoming = topology.incoming();
    if !handoffs.is_empty() {
        for &(edge, _) in incoming.at(facts.completion) {
            actions.entry(edge).or_default().extend(handoffs.iter().copied());
        }
    }
    for (endpoint, holders) in endpoints {
        for &(edge, _) in incoming.at(endpoint) {
            actions.entry(edge).or_default().extend(holders.iter().copied().map(Effect::EndScope));
        }
    }
    let obligations = validate_anchored(input.topology, initial, policy, &[facts.completion], &actions);
    // The end of a lexical slot is not evidence that it still owns
    // this backing. Check later loans only on edges proven to retire it;
    // move/access rules retain their separate proof obligations.
    let mut examined_endpoints = BTreeMap::new();
    for action in &obligations.release {
        let endpoint = facts.graph.edges[action.edge].to;
        let loans = examined_endpoints.entry(endpoint).or_insert_with(|| {
            solver.candidates_at(endpoint).filter(|(loan, origin)| refers_to_route(*loan)
                && !(endpoint == facts.completion && returned_references.values().any(|returned|
                    returned.loans.contains(loan) && returned.origin == *origin)))
                .collect::<Vec<_>>()
        });
        if loans.iter().any(|&(loan, origin)| solver.reaches_via(action.edge, origin, loan)) {
            return Err(PendingRoute::DependentLoan);
        }
    }
    let terminal_states = facts.terminal.and_then(|point| obligations.at.get(&point))
        .cloned().unwrap_or_default();
    let fulfilled = !obligations.handoffs.is_empty();
    if departure.is_some() && !fulfilled {
        return Err(PendingRoute::UnresolvedTransport);
    }
    let published = match departure {
        Some(OwnerDeparture::Return(output)) => Some(output),
        Some(OwnerDeparture::ThroughReference(_)) => returned_references.keys().next().copied(),
        _ => None,
    };
    let argument = match departure { Some(OwnerDeparture::Argument(site)) => Some(site), _ => None };
    let returned_alias_outputs = returned_references.keys().copied().collect();
    let returned_addresses = if returned_references.len() <= 1 {
        returned_references.into_values().next().map_or_else(Vec::new, |row| row.addresses)
    } else {
        // Index alternatives only for multi-alias results. The normal
        // single receipt already contains its unique authored addresses.
        let mut seen = HashSet::new();
        returned_references.into_values().flat_map(|row| row.addresses)
            .filter(|address| seen.insert(address.clone())).collect()
    };
    Ok(LocalReleaseRoute { holders: reached_holders, published,
        returned_addresses, returned_alias_outputs, returned_allocator_version, argument, obligations, terminal_states })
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
    fn a_call_receipt_is_not_an_unconditional_predecessor() {
        let owner = Holder(0);
        let topology = Topology::from_edges(3, Point(0), [
            (Point(0), Point(1)), (Point(1), Point(2)),
        ].into_iter());
        let overlay = BTreeMap::from([
            (0, vec![Effect::AcquireTransferredIfPresent(owner)]),
            (1, vec![Effect::EndScope(owner)]),
        ]);
        let facts = validate_anchored(&topology, State::Unmaterialized, ReleasePolicy::Individual, &[Point(2)], &overlay);
        assert!(facts.edge_issues.is_empty() && facts.exit_issues.is_empty());
        assert_eq!(facts.at[&Point(1)], BTreeSet::from([State::Unmaterialized, State::Owned(owner)]));
        let obligation = ScopedRelease { edge: 1, action: 0, holder: owner };
        assert_eq!(facts.conditional_release, BTreeSet::from([obligation]));
        assert!(!facts.release_predecessors.contains_key(&obligation));
    }

    #[test]
    fn initial_entry_is_not_an_incoming_loop_edge() {
        let topology = Topology::from_edges(3, Point(0), [
            (Point(0), Point(1)), (Point(1), Point(0)), (Point(1), Point(2)),
        ].into_iter());
        assert_eq!(topology.only_reachable_incoming(Point(0)), None);
        assert_eq!(topology.only_reachable_incoming(Point(1)), Some(0));
        assert_eq!(topology.only_reachable_incoming(Point(2)), Some(2));
    }

    #[test]
    fn effect_count_composes_an_optional_continuation_and_a_repeatable_edge() {
        let topology = Topology::from_edges(5, Point(0), [
            (Point(0), Point(1)), (Point(1), Point(2)), (Point(1), Point(3)),
            (Point(2), Point(2)), (Point(2), Point(4)),
        ].into_iter());
        let selected = BTreeMap::from([
            (1, BTreeSet::from([EffectCount::Once])),
            (3, BTreeSet::from([EffectCount::None, EffectCount::Once])),
        ]);
        let result = topology.counts_by_exit(&selected, &[Point(3), Point(4)]);
        assert_eq!(result[&Point(3)], BTreeSet::from([EffectCount::None]));
        assert_eq!(result[&Point(4)], BTreeSet::from([EffectCount::Once, EffectCount::Multiple]));
    }

    #[test]
    fn region_keeps_one_obligation_through_optional_member_observation() {
        let topology = Topology::from_edges(5, Point(0), [
            (Point(0), Point(1)), (Point(1), Point(2)), (Point(1), Point(3)),
            (Point(2), Point(3)), (Point(3), Point(4)),
        ].into_iter());
        let owner = Holder(0);
        let overlay = BTreeMap::from([
            (0, vec![RegionTransition::Acquire(owner)]),
            (1, vec![RegionTransition::ObserveMember]),
            (3, vec![RegionTransition::ObserveMember]),
            (4, vec![RegionTransition::Discharge(owner)]),
        ]);
        let analyzed = region_obligations(&topology, false, State::Unmaterialized, &[Point(4)], &overlay);
        assert!(analyzed.edge_issues.is_empty() && analyzed.exit_issues.is_empty());
        assert!(analyzed.release.is_empty(), "author's region discharge isn't a generated member free");
        assert_eq!(analyzed.at[&Point(4)], BTreeSet::from([State::Discharged]));
    }

    #[test]
    fn region_backing_survives_the_old_scope_only_through_the_published_owner() {
        let topology = Topology::from_edges(5, Point(0), [
            (Point(0), Point(1)), (Point(1), Point(2)),
            (Point(2), Point(3)), (Point(3), Point(4)),
        ].into_iter());
        let old = Holder(0);
        let exported = Holder(1);
        let overlay = BTreeMap::from([
            (0, vec![RegionTransition::Acquire(old)]),
            (1, vec![RegionTransition::Move { from: old, to: exported }]),
            (2, vec![RegionTransition::EndOwner(old), RegionTransition::ObserveMember]),
            (3, vec![RegionTransition::Publish(exported)]),
        ]);
        let result = region_obligations(&topology, true, State::Unmaterialized, &[Point(4)], &overlay);
        assert!(result.edge_issues.is_empty() && result.exit_issues.is_empty() && result.release.is_empty());
        assert_eq!(result.at[&Point(4)], BTreeSet::from([State::Transferred]));
        assert_eq!(result.handoffs, BTreeSet::from([ScopedHandoff { edge: 3, action: 0, holder: exported }]));
    }

    #[test]
    fn named_leaf_needs_one_reachable_incoming_edge_not_one_named_scope() {
        let edges = [(Point(0), Point(1)), (Point(0), Point(2)),
            (Point(1), Point(3)), (Point(2), Point(3))];
        let ordinary = Topology::from_edges(4, Point(0), edges.into_iter());
        assert_eq!(ordinary.only_reachable_incoming(Point(3)), None);
        // The second exit edge exists in Prepare, but its source is
        // unreachable only after the independently resolved first edge.
        let partitioned = Topology::from_masked_edges(4, Point(0), edges.into_iter(), &BTreeSet::from([1]));
        assert_eq!(partitioned.only_reachable_incoming(Point(3)), Some(2));
    }

    #[test]
    fn discarded_previous_value_releases_its_saved_holder_once() {
        let topology = Topology::from_edges(5, Point(0), [
            (Point(0), Point(1)), (Point(1), Point(2)), (Point(2), Point(3)),
            (Point(3), Point(4)),
        ].into_iter());
        let original = Holder(0);
        let saved = Holder(1);
        let actions = BTreeMap::from([
            (0, vec![Effect::Materialize(original)]),
            (1, vec![Effect::ProjectMove { from: original, to: saved }]),
            (2, vec![Effect::EndScope(saved)]),
            (3, vec![Effect::EndScope(original)]),
        ]);
        let observed = validate_anchored(&topology, State::Unmaterialized, ReleasePolicy::Individual,
            &[Point(4)], &actions);
        assert!(observed.edge_issues.is_empty() && observed.exit_issues.is_empty());
        assert_eq!(observed.release, BTreeSet::from([ScopedRelease { edge: 2, action: 0, holder: saved }]));
        assert!(observed.conditional_release.is_empty());
    }

    #[test]
    fn a_joined_discard_retires_only_a_result_actually_received() {
        let topology = Topology::from_edges(5, Point(0), [
            (Point(0), Point(1)), (Point(0), Point(2)), (Point(1), Point(3)),
            (Point(2), Point(3)), (Point(3), Point(4)),
        ].into_iter());
        let result = Holder(0);
        let actions = BTreeMap::from([
            (2, vec![Effect::AcquireTransferred(result)]),
            (4, vec![Effect::EndScope(result)]),
        ]);
        let observed = validate_anchored(&topology, State::Unmaterialized, ReleasePolicy::Individual,
            &[Point(4)], &actions);
        let release = ScopedRelease { edge: 4, action: 0, holder: result };
        assert!(observed.edge_issues.is_empty() && observed.exit_issues.is_empty());
        assert_eq!(observed.release, BTreeSet::from([release]));
        assert_eq!(observed.conditional_release, BTreeSet::from([release]));
        assert_eq!(observed.release_predecessors.get(&release), Some(&BTreeSet::from([2])));
    }

    #[test]
    fn received_region_keeps_the_exported_obligation_without_rematerialization() {
        let topology = Topology::from_edges(4, Point(0), [
            (Point(0), Point(1)), (Point(1), Point(2)), (Point(2), Point(3)),
        ].into_iter());
        let recipient = Holder(2);
        let body = BTreeMap::from([
            (0, vec![RegionTransition::Receive(recipient)]),
            (1, vec![RegionTransition::ObserveMember]),
            (2, vec![RegionTransition::Discharge(recipient)]),
        ]);
        let analysis = region_obligations(&topology, false, State::Unmaterialized, &[Point(3)], &body);
        assert!(analysis.edge_issues.is_empty() && analysis.exit_issues.is_empty());
        assert_eq!(analysis.at[&Point(1)], BTreeSet::from([State::Owned(recipient)]));
        assert_eq!(analysis.at[&Point(3)], BTreeSet::from([State::Discharged]));
        assert!(analysis.handoffs.is_empty() && analysis.release.is_empty());
    }

    #[test]
    fn one_release_point_can_cover_members_on_alternative_paths() {
        // Structural coverage inside this activation, not a requirement
        // that either optional acquisition occur on every path.
        let topology = Topology::from_edges(7, Point(0), [
            (Point(0), Point(1)), (Point(1), Point(2)), (Point(1), Point(3)),
            (Point(2), Point(4)), (Point(3), Point(4)), (Point(4), Point(5)),
            (Point(5), Point(6)), (Point(6), Point(1)),
        ].into_iter());
        let selected = Topology::predecessors_avoiding(topology.incoming(), Point(4), &[Point(1), Point(5)]);
        assert!(selected[2] && selected[3]);
        assert!(!selected[0] && !selected[5] && !selected[6]);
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
    fn a_fallible_owner_read_requires_the_success_state_not_an_address_test() {
        let policy = ReleasePolicy::Individual;
        let holder = Holder(0);
        assert_eq!(step(policy, State::Owned(holder), Effect::ReadOwned(holder)),
            Ok((State::Owned(holder), None)));
        assert_eq!(step(policy, State::Unmaterialized, Effect::ReadOwned(holder)),
            Err(Violation::BackingReadNotOwned));
        assert_eq!(step(policy, State::Unmaterialized, Effect::Observe),
            Ok((State::Unmaterialized, None)));
    }

    #[test]
    fn published_owner_and_local_release_are_distinct_path_obligations() {
        let flow = ResourceFlow {
            points: 4, entry: Point(0), entry_state: State::Unmaterialized,
            policy: ReleasePolicy::Individual, normal_exits: vec![Point(3)],
            edges: vec![
                edge(0, 1, vec![Effect::Materialize(Holder(0))]),
                edge(1, 2, vec![Effect::ProjectMove { from: Holder(0), to: Holder(1) }]),
                edge(1, 3, vec![Effect::EndScope(Holder(0))]),
                edge(2, 3, vec![Effect::PublishIfOwned(Holder(1)), Effect::EndScope(Holder(0))]),
            ],
        };
        let result = validate(&flow);
        assert_eq!(result.at[&Point(3)], BTreeSet::from([State::Transferred, State::Discharged]));
        assert_eq!(result.release, BTreeSet::from([ScopedRelease { edge: 2, action: 0, holder: Holder(0) }]));
        assert_eq!(result.handoffs, BTreeSet::from([ScopedHandoff { edge: 3, action: 0, holder: Holder(1) }]));
        assert!(result.edge_issues.is_empty() && result.exit_issues.is_empty());
    }

    #[test]
    fn region_obligation_is_independent_of_its_optional_member() {
        let topology = Topology::from_edges(4, Point(0),
            [(Point(0), Point(1)), (Point(1), Point(2)), (Point(2), Point(3))].into_iter());
        let holder = Holder(0);
        let actions = BTreeMap::from([
            (0, vec![RegionTransition::Acquire(holder)]),
            (1, vec![RegionTransition::Discharge(holder)]),
            (2, vec![RegionTransition::EndOwner(holder)]),
        ]);
        let owner = region_obligations(&topology, false, State::Unmaterialized, &[Point(3)], &actions);
        assert!(owner.edge_issues.is_empty() && owner.exit_issues.is_empty());
        assert_eq!(owner.at[&Point(3)], BTreeSet::from([State::Discharged]));
        let member = step(ReleasePolicy::Region { transferable: false }, State::Unmaterialized,
            Effect::DischargeRegionMember);
        assert_eq!(member, Ok((State::Unmaterialized, None)));
    }

    #[test]
    fn shared_exit_has_conditional_release_only_on_materialized_paths() {
        let flow = ResourceFlow {
            points: 5, entry: Point(0), entry_state: State::Unmaterialized,
            policy: ReleasePolicy::Individual, normal_exits: vec![Point(4)],
            edges: vec![
                edge(0, 1, vec![Effect::Materialize(Holder(0))]),
                edge(0, 2, vec![]),
                edge(1, 3, vec![]),
                edge(2, 3, vec![]),
                edge(3, 4, vec![Effect::EndScope(Holder(0))]),
            ],
        };
        let result = validate(&flow);
        let action = ScopedRelease { edge: 4, action: 0, holder: Holder(0) };
        assert_eq!(result.release, BTreeSet::from([action]));
        assert_eq!(result.conditional_release, BTreeSet::from([action]));
        assert_eq!(result.release_predecessors[&action], BTreeSet::from([2]));
        assert!(result.edge_issues.is_empty() && result.exit_issues.is_empty());
    }

    #[test]
    fn a_backing_replacement_keeps_the_release_obligation_with_its_moved_owner() {
        let flow = ResourceFlow {
            points: 5, entry: Point(0), entry_state: State::Unmaterialized,
            policy: ReleasePolicy::Individual, normal_exits: vec![Point(4)],
            edges: vec![
                edge(0, 1, vec![Effect::Materialize(Holder(0))]),
                edge(1, 2, vec![Effect::Rebind { owner: Holder(0), at: Point(1) }]),
                edge(2, 3, vec![Effect::Move { from: Holder(0), to: Holder(1) }]),
                edge(3, 4, vec![Effect::EndScope(Holder(1))]),
            ],
        };
        let result = validate(&flow);
        assert_eq!(result.at[&Point(3)], BTreeSet::from([State::Rebound { owner: Holder(1), at: Point(1) }]));
        assert_eq!(result.release, BTreeSet::from([ScopedRelease { edge: 3, action: 0, holder: Holder(1) }]));
        assert!(result.edge_issues.is_empty() && result.exit_issues.is_empty());
        assert_eq!(step(ReleasePolicy::Individual, State::Owned(Holder(0)), Effect::Invalidate(Holder(0))),
            Ok((State::Discharged, None)));
    }

    #[test]
    fn region_member_scope_leaves_discharge_with_the_allocator_owner() {
        let flow = ResourceFlow {
            points: 5,
            entry: Point(0),
            entry_state: State::Unmaterialized,
            policy: ReleasePolicy::Region { transferable: false },
            normal_exits: vec![Point(4)],
            edges: vec![
                edge(0, 1, vec![Effect::Materialize(Holder(0))]),
                edge(1, 2, vec![Effect::LeaveRegionMember(Holder(0))]),
                edge(2, 3, vec![Effect::ReleaseRegion(Holder(0))]),
                edge(3, 4, vec![Effect::EndScope(Holder(0))]),
            ],
        };
        let result = validate(&flow);
        assert_eq!(result.at[&Point(2)], BTreeSet::from([State::Owned(Holder(0))]));
        assert_eq!(result.at[&Point(4)], BTreeSet::from([State::Discharged]));
        assert!(result.edge_issues.is_empty() && result.exit_issues.is_empty());
        assert!(result.release.is_empty());
    }

    #[test]
    fn authored_transported_retirement_does_not_repeat_at_scope() {
        let owner = Holder(0);
        let flow = ResourceFlow {
            points: 4, entry: Point(0), entry_state: State::Unmaterialized,
            policy: ReleasePolicy::Individual, normal_exits: vec![Point(3)],
            edges: vec![
                edge(0, 1, vec![Effect::AcquireTransferred(owner)]),
                edge(1, 2, vec![Effect::ReleaseTransportedReceipt(owner)]),
                edge(2, 3, vec![Effect::EndScope(owner)]),
            ],
        };
        let rows = validate(&flow);
        assert!(rows.edge_issues.is_empty() && rows.exit_issues.is_empty());
        assert!(rows.conditional_release.is_empty());
        assert_eq!(rows.at[&Point(3)], BTreeSet::from([State::Discharged]));
        assert_eq!(rows.release, BTreeSet::from([ScopedRelease { edge: 1, action: 0, holder: owner }]));
    }

    #[test]
    fn a_conditional_authored_free_leaves_only_the_other_branch_owned_at_scope_exit() {
        let owner = Holder(0);
        let flow = ResourceFlow {
            points: 6, entry: Point(0), entry_state: State::Unmaterialized,
            policy: ReleasePolicy::Individual, normal_exits: vec![Point(5)],
            edges: vec![
                edge(0, 1, vec![Effect::AcquireTransferred(owner)]),
                edge(1, 2, vec![Effect::ReleaseTransportedReceipt(owner)]),
                edge(1, 3, vec![]),
                edge(2, 4, vec![]),
                edge(3, 4, vec![]),
                edge(4, 5, vec![Effect::EndScope(owner)]),
            ],
        };
        let rows = validate(&flow);
        let written = ScopedRelease { edge: 1, action: 0, holder: owner };
        let lexical = ScopedRelease { edge: 5, action: 0, holder: owner };
        assert!(rows.edge_issues.is_empty() && rows.exit_issues.is_empty());
        assert_eq!(rows.release, BTreeSet::from([written, lexical]));
        assert_eq!(rows.conditional_release, BTreeSet::from([lexical]));
        assert_eq!(rows.release_predecessors[&lexical], BTreeSet::from([4]));
        assert_eq!(rows.at[&Point(5)], BTreeSet::from([State::Discharged]));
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

#[cfg(test)]
mod lexical_version_tests {
    use super::*;

    #[test]
    fn alternate_predecessor_crossing_version_boundary_is_not_a_same_activation_proof() {
        let links = [(Point(0), Point(1)), (Point(1), Point(2)), (Point(2), Point(4)),
            (Point(2), Point(3)), (Point(3), Point(1)), (Point(1), Point(4))];
        let topology = Topology::from_edges(5, Point(0), links.into_iter());
        assert!(topology.reachable_avoiding(Point(2), Point(4), &[Point(1), Point(3)]));
        assert!(topology.reaches_after_cut(Point(2), Point(4), &[Point(1), Point(3)]));
        assert!(!topology.reaches_after_cut(Point(2), Point(4), &[Point(0)]));
    }
}
