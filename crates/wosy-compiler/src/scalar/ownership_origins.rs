//! Flow-sensitive origin propagation for the Build ownership consumer.
//!
//! This engine consumes interned facts rather than source syntax. A cheap
//! function-wide subset relation is shared by all observations. Only candidate
//! conflicts cause a traversal of the point-and-origin graph.

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct Origin(pub(super) usize);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct Loan(pub(super) usize);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct Point(pub(super) usize);

/// All sources are sampled at the *start* of a single edge. An empty
/// replacement kills the previous origin. An absent replacement retains it.
pub(super) struct Assignment {
    pub(super) destination: Origin,
    pub(super) sources: Vec<Origin>,
}

pub(super) struct Issuance {
    pub(super) origin: Origin,
    pub(super) loan: Loan,
}

pub(super) struct Edge {
    pub(super) from: Point,
    pub(super) to: Point,
    pub(super) assignments: Vec<Assignment>,
    pub(super) issues: Vec<Issuance>,
}

pub(super) struct Graph {
    pub(super) points: usize,
    pub(super) origins: usize,
    pub(super) entry: Point,
    /// Abstract origins supplied by the caller, not allocations or
    /// locally issued loans. The caller must prove their actual authority.
    pub(super) incoming_loans: Vec<Issuance>,
    pub(super) edges: Vec<Edge>,
    pub(super) impossible: std::sync::Arc<BTreeSet<usize>>,
    /// Origins whose current values are used immediately at these points.
    pub(super) uses: Vec<(Point, Origin)>,
}

/// A client determines actual overlap and which origins can participate in
/// this access. This engine decides only whether those origins can carry
/// the candidate loan at the selected point.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct Candidate {
    pub(super) point: Point,
    pub(super) origin: Origin,
    pub(super) loan: Loan,
}

#[cfg(test)]
std::thread_local! {
    static REFINEMENT_MISSES: std::cell::RefCell<Option<Vec<(Candidate, std::backtrace::Backtrace)>>> =
        const { std::cell::RefCell::new(None) };
}

#[cfg(test)]
pub(super) fn trace_refinement_misses<T>(observe: impl FnOnce() -> T)
    -> (T, Vec<(Candidate, std::backtrace::Backtrace)>)
{
    REFINEMENT_MISSES.with(|slot| {
        assert!(slot.replace(Some(Vec::new())).is_none());
        let result = observe();
        (result, slot.take().expect("trace enabled for this observation"))
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum OriginVerdict {
    NotInFunctionWideRelation,
    NotLiveAtPoint,
    NotAtPoint,
    ReachesPoint,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct PrecisionStats {
    pub(super) candidates_refined: usize,
    pub(super) point_origins_examined: usize,
    pub(super) joint_point_origins_examined: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum WitnessBirth {
    Incoming,
    Edge(usize),
}

/// Structural, not necessarily predicate-feasible. The caller can
/// refine this footprint without tracing unrelated paths or facts.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct ReachabilityWitness {
    pub(super) birth: WitnessBirth,
    pub(super) trace: Vec<usize>,
}

/// Paired reachability along one structural path. The prefix through
/// the earlier point is still subject to the Symbolic runtime domain.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct JointWitness {
    pub(super) start: Point,
    pub(super) trace: Vec<usize>,
}

type JointState = (Point, Option<Origin>, Option<Origin>, bool);

fn predecessor_origins(
    edge: &Edge,
    goal: Option<Origin>,
    loan: Loan,
) -> impl Iterator<Item = Option<Origin>> + '_ {
    predecessor_for(edge, goal, loan, false)
}

fn predecessor_for(
    edge: &Edge,
    goal: Option<Origin>,
    loan: Loan,
    grants_only: bool,
) -> impl Iterator<Item = Option<Origin>> + '_ {
    let discharged = goal.is_none() || edge.issues.iter().any(|issue|
        issue.loan == loan && Some(issue.origin) == goal);
    let assignment = goal.and_then(|origin|
        edge.assignments.iter().find(|row| row.destination == origin));
    // The issuing expression carries its new access grant. The copied
    // source remains live as an ancestor, but is not the grant used by
    // the newly produced reference. No second CFG is needed.
    let overrides = grants_only && edge.issues.iter().any(|issue| Some(issue.origin) == goal);
    let inherited = if !overrides && assignment.is_none() { goal } else { None };
    let sources = assignment.filter(|_| !overrides).into_iter().flat_map(|row| &row.sources);
    discharged.then_some(None).into_iter()
        .chain(inherited.map(Some))
        .chain(sources.map(|&origin| Some(origin)))
}

/// A single materialization's typestate, independent of the public pointer.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(super) enum BirthState { Before, Absent, Live }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum BirthMismatch {
    WrongPreparedGraph,
    ReenteredMaterialization,
    PredicateBeforeMaterialization,
    MissingPublicationPhase,
    NoLocalGrant,
    UnrootedValue,
    MismatchedGrant,
    NotAuthoredNull,
}

pub(super) struct BirthPartition<'a> {
    pub(super) success: usize,
    pub(super) failure: usize,
    pub(super) address_guards: &'a HashMap<usize, bool>,
}

impl BirthPartition<'_> {
    fn transfer(&self, index: usize, before: BirthState) -> Result<Option<BirthState>, BirthMismatch> {
        use BirthState::*;
        if index == self.success || index == self.failure {
            if before != Before { return Err(BirthMismatch::ReenteredMaterialization); }
            return Ok(Some(if index == self.success { Live } else { Absent }));
        }
        if let Some(&non_null) = self.address_guards.get(&index) {
            if before == Before { return Err(BirthMismatch::PredicateBeforeMaterialization); }
            if non_null != (before == Live) { return Ok(None); }
        }
        Ok(Some(before))
    }
}

pub(super) struct ObservedBirthPaths<'a, 'guards> {
    graph: &'a Graph,
    partition: BirthPartition<'guards>,
    lanes: Vec<[bool; 3]>,
}

pub(super) struct Origins<'a> {
    graph: &'a Graph,
    incoming: Vec<Vec<usize>>,
    outgoing: Vec<Vec<usize>>,
    reachable: Vec<bool>,
    cyclic: std::cell::OnceCell<Vec<bool>>,
    global: Vec<BTreeSet<Loan>>,
    live: Vec<BTreeSet<Origin>>,
    refined: HashMap<Candidate, OriginVerdict>,
    stats: PrecisionStats,
}

impl<'a> Origins<'a> {
    /// Demand a definite origin, not a union of may-reach loans. Each
    /// reachable predecessor must carry an allowed issuance or an origin
    /// that satisfies the same demand. A kill/empty assignment, an initial
    /// unset origin, or an unresolved alternative rejects the proof.
    ///
    /// Visiting each state once is enough: any finite path through a
    /// cycle also has a finite prefix, which is checked at its entry.
    pub(super) fn always_carried_by(
        &self, point: Point, origin: Origin, allowed: &HashSet<Loan>,
    ) -> bool {
        self.always_resolved_by(point, origin, allowed, None)
    }

    /// Empty assignments otherwise mean kills/unset values. An optional
    /// authored-null leaf is usable only when Prepare recorded the exact
    /// expression and the branch actually reads that value.
    pub(super) fn always_resolved_by(
        &self, point: Point, origin: Origin, allowed: &HashSet<Loan>,
        explicit_null: Option<&HashSet<(Point, Origin)>>,
    ) -> bool {
        if !self.reachable[point.0] || (allowed.is_empty() && explicit_null.is_none()) { return false; }
        let mut visited = HashSet::new();
        let mut work = vec![(point, origin)];
        while let Some((point, origin)) = work.pop() {
            if !visited.insert((point, origin)) { continue; }
            if point == self.graph.entry {
                let mut incoming = self.graph.incoming_loans.iter()
                    .filter(|issue| issue.origin == origin).map(|issue| issue.loan).peekable();
                if incoming.peek().is_none() || incoming.any(|loan| !allowed.contains(&loan)) { return false; }
            }
            for &index in &self.incoming[point.0] {
                let edge = &self.graph.edges[index];
                if !self.reachable[edge.from.0] { continue; }
                let mut issue = edge.issues.iter().filter(|row| row.origin == origin).peekable();
                if issue.peek().is_some() {
                    if issue.any(|row| !allowed.contains(&row.loan)) { return false; }
                    continue;
                }
                if let Some(row) = edge.assignments.iter().find(|row| row.destination == origin) {
                    if row.sources.is_empty()
                        && !explicit_null.is_some_and(|facts| facts.contains(&(edge.from, origin)))
                    {
                        return false;
                    }
                    work.extend(row.sources.iter().map(|&source| (edge.from, source)));
                } else {
                    work.push((edge.from, origin));
                }
            }
        }
        true
    }

    /// Classify materialization once for every publication of this
    /// allocation; distinct output lanes do not rediscover the CFG.
    pub(super) fn observe_birth_paths<'guards>(
        &self, partition: BirthPartition<'guards>,
    ) -> Result<ObservedBirthPaths<'a, 'guards>, BirthMismatch> {
        use BirthState::*;
        let mut lanes = vec![[false; 3]; self.graph.points];
        lanes[self.graph.entry.0][Before as usize] = true;
        let mut pending = vec![(self.graph.entry, Before)];
        while let Some((point, before)) = pending.pop() {
            for &index in &self.outgoing[point.0] {
                let next = partition.transfer(index, before)?;
                let Some(after) = next else { continue; };
                let target = self.graph.edges[index].to;
                if !std::mem::replace(&mut lanes[target.0][after as usize], true) {
                    pending.push((target, after));
                }
            }
        }

        Ok(ObservedBirthPaths { graph: self.graph, partition, lanes })
    }

    /// Demand only the selected loans on a live path and an
    /// explicitly authored null on an absent path, in the same frame.
    pub(super) fn matches_birth_partition(
        &self, point: Point, origin: Origin, allowed: &HashSet<Loan>,
        explicit_null: &HashSet<(Point, Origin)>, paths: &ObservedBirthPaths<'_, '_>,
    ) -> Result<(), BirthMismatch> {
        use BirthState::*;
        if !std::ptr::eq(self.graph, paths.graph) { return Err(BirthMismatch::WrongPreparedGraph); }
        let ObservedBirthPaths { partition, lanes, .. } = paths;
        let [before, absent, live] = lanes[point.0];
        if before || !absent || !live { return Err(BirthMismatch::MissingPublicationPhase); }
        if allowed.is_empty() { return Err(BirthMismatch::NoLocalGrant); }
        let mut pending = vec![(point, origin, Absent, Absent), (point, origin, Live, Live)];
        let mut seen = HashSet::new();
        while let Some((point, origin, phase, required)) = pending.pop() {
            if !seen.insert((point, origin, phase, required)) { continue; }
            // An unset/caller-sourced value is not the exact output of
            // this particular local materialization.
            if point == self.graph.entry { return Err(BirthMismatch::UnrootedValue); }
            for &index in &self.incoming[point.0] {
                let edge = &self.graph.edges[index];
                for before in [Before, Absent, Live] {
                    if !lanes[edge.from.0][before as usize]
                        || partition.transfer(index, before) != Ok(Some(phase)) { continue; }
                    let mut issues = edge.issues.iter().filter(|issue| issue.origin == origin).peekable();
                    if issues.peek().is_some() {
                        if required != Live || before != Live || issues.any(|issue| !allowed.contains(&issue.loan)) {
                            return Err(BirthMismatch::MismatchedGrant);
                        }
                        continue;
                    }
                    match edge.assignments.iter().find(|row| row.destination == origin) {
                        Some(row) if row.sources.is_empty() => {
                            if required != Absent || before != Absent || !explicit_null.contains(&(edge.from, origin)) {
                                return Err(BirthMismatch::NotAuthoredNull);
                            }
                        }
                        Some(row) => pending.extend(row.sources.iter().map(|&source| (edge.from, source, before, required))),
                        None => pending.push((edge.from, origin, before, required)),
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn new(graph: &'a Graph) -> Self {
        Self::with_linear_steps(graph, |_, _| {})
    }

    /// On the existing reachability walk, expose only edges with a unique
    /// predecessor and successor. None starts a fresh local segment.
    pub(super) fn with_linear_steps(graph: &'a Graph, mut visit: impl FnMut(Point, Option<&Edge>)) -> Self {
        assert!(graph.entry.0 < graph.points);
        let mut incoming = vec![Vec::new(); graph.points];
        let mut outgoing = vec![Vec::new(); graph.points];
        for (index, edge) in graph.edges.iter().enumerate() {
            if graph.impossible.contains(&index) { continue; }
            incoming[edge.to.0].push(index);
            outgoing[edge.from.0].push(index);
        }
        let mut reachable = vec![false; graph.points];
        reachable[graph.entry.0] = true;
        let mut points = vec![(graph.entry, None)];
        while let Some((point, prior)) = points.pop() {
            visit(point, prior.map(|i: usize| &graph.edges[i]));
            for &index in &outgoing[point.0] {
                let target = graph.edges[index].to;
                if !std::mem::replace(&mut reachable[target.0], true) {
                    points.push((target, (outgoing[point.0].len() == 1 && incoming[target.0].len() == 1)
                        .then_some(index)));
                }
            }
        }

        let mut subset = vec![BTreeSet::new(); graph.origins];
        let mut global = vec![BTreeSet::new(); graph.origins];
        let mut queue = VecDeque::new();
        for issue in &graph.incoming_loans {
            if global[issue.origin.0].insert(issue.loan) {
                queue.push_back((issue.origin, issue.loan));
            }
        }
        for (index, edge) in graph.edges.iter().enumerate() {
            if !reachable[edge.from.0] || graph.impossible.contains(&index) { continue; }
            let mut destinations = BTreeSet::new();
            for assignment in &edge.assignments {
                assert!(assignment.destination.0 < graph.origins);
                assert!(destinations.insert(assignment.destination));
                for source in &assignment.sources {
                    subset[source.0].insert(assignment.destination);
                }
            }
            for issue in &edge.issues {
                if global[issue.origin.0].insert(issue.loan) {
                    queue.push_back((issue.origin, issue.loan));
                }
            }
        }
        while let Some((source, loan)) = queue.pop_front() {
            for &destination in &subset[source.0] {
                if global[destination.0].insert(loan) {
                    queue.push_back((destination, loan));
                }
            }
        }
        // Ordinary backwards liveness carries one origin at a time; it has
        // no point-specific subset relation and never visits an unreachable
        // predecessor. Record only pairs demanded by an actual use.
        let mut pass = Self {
            graph, incoming, outgoing, reachable, cyclic: std::cell::OnceCell::new(), global, live: vec![BTreeSet::new(); graph.points],
            refined: HashMap::new(), stats: PrecisionStats::default(),
        };
        pass.demand(graph.uses.iter().copied());
        pass
    }

    /// Add observations learned from selected call contexts without
    /// rebuilding the function-wide transfer relation or dropping prior
    /// demands. A closure's current cells are observed when it is called.
    pub(super) fn demand(&mut self, uses: impl IntoIterator<Item = (Point, Origin)>) {
        let mut demand = uses.into_iter().collect::<Vec<_>>();
        while let Some((point, origin)) = demand.pop() {
            assert!(origin.0 < self.graph.origins);
            if !self.reachable[point.0] || !self.live[point.0].insert(origin) {
                continue;
            }
            for &index in &self.incoming[point.0] {
                let edge = &self.graph.edges[index];
                if !self.reachable[edge.from.0] {
                    continue;
                }
                match edge.assignments.iter().find(|row| row.destination == origin) {
                    Some(row) => demand.extend(row.sources.iter().map(|&source| (edge.from, source))),
                    None => demand.push((edge.from, origin)),
                }
            }
        }
    }

    /// Check an origin only if its value may still participate in an authored
    /// operation. The location-sensitive pass refines loan reachability, not
    /// whether a semantically absent use should be manufactured.
    pub(super) fn resolve_live(&mut self, candidate: Candidate) -> OriginVerdict {
        if !self.live[candidate.point.0].contains(&candidate.origin) {
            return OriginVerdict::NotLiveAtPoint;
        }
        self.resolve(candidate)
    }

    /// First-stage candidates only. This does not materialize a per-point
    /// loan relation and does not prove that any loan reaches this point.
    pub(super) fn candidates_at(&self, point: Point) -> impl Iterator<Item = (Loan, Origin)> + '_ {
        self.live[point.0].iter().copied().flat_map(|origin| {
            self.global[origin.0].iter().copied().map(move |loan| (loan, origin))
        })
    }

    /// When the consumer already knows the operand, do not enumerate other
    /// origins live at the point before refining this one.
    pub(super) fn candidate_loans(&self, point: Point, origin: Origin) -> impl Iterator<Item = Loan> + '_ {
        self.live[point.0].contains(&origin).then_some(&self.global[origin.0])
            .into_iter().flatten().copied()
    }

    pub(super) fn resolve(&mut self, candidate: Candidate) -> OriginVerdict {
        let Candidate { point, origin, loan } = candidate;
        if !self.reachable[point.0] || !self.global[origin.0].contains(&loan) {
            return OriginVerdict::NotInFunctionWideRelation;
        }
        if let Some(&answer) = self.refined.get(&candidate) { return answer; }
        self.stats.candidates_refined += 1;
        #[cfg(test)]
        REFINEMENT_MISSES.with(|slot| {
            if let Some(trace) = slot.borrow_mut().as_mut() {
                trace.push((candidate, std::backtrace::Backtrace::force_capture()));
            }
        });
        let answer = self.refine(candidate);
        self.refined.insert(candidate, answer);
        answer
    }

    // Reachability is fixed for this exact graph; later liveness
    // demands may change whether we ask, never this refinement's answer.
    fn refine(&mut self, Candidate { point, origin, loan }: Candidate) -> OriginVerdict {
        let mut visited = HashSet::new();
        let mut work = vec![(point, origin)];
        while let Some((point, origin)) = work.pop() {
            if !self.global[origin.0].contains(&loan) || !visited.insert((point, origin)) {
                continue;
            }
            self.stats.point_origins_examined += 1;
            if point == self.graph.entry && self.graph.incoming_loans.iter()
                .any(|issue| issue.origin == origin && issue.loan == loan)
            {
                return OriginVerdict::ReachesPoint;
            }
            for &index in &self.incoming[point.0] {
                let edge = &self.graph.edges[index];
                if !self.reachable[edge.from.0] {
                    continue;
                }
                if edge.issues.iter().any(|issue| issue.origin == origin && issue.loan == loan) {
                    return OriginVerdict::ReachesPoint;
                }
                match edge.assignments.iter().find(|assignment| assignment.destination == origin) {
                    Some(assignment) => work.extend(assignment.sources.iter().map(|&source| (edge.from, source))),
                    None => work.push((edge.from, origin)),
                }
            }
        }
        OriginVerdict::NotAtPoint
    }

    /// Allocate a witness only when an ownership consumer asks for one.
    pub(super) fn witness(&self, candidate: Candidate) -> Option<ReachabilityWitness> {
        let Candidate { point, origin, loan } = candidate;
        let goal = (point, origin);
        if !self.reachable[point.0] {
            return None;
        }
        let mut work = VecDeque::from([goal]);
        let mut seen = HashSet::from([goal]);
        let mut forward = HashMap::<(Point, Origin), ((Point, Origin), usize)>::new();
        while let Some(current @ (point, origin)) = work.pop_front() {
            if !self.global[origin.0].contains(&loan) {
                continue;
            }
            let ordered_trace = |forward: &HashMap<(Point, Origin), ((Point, Origin), usize)>, mut current| {
                let mut trace = Vec::new();
                while let Some(&(next, edge)) = forward.get(&current) {
                    trace.push(edge);
                    current = next;
                }
                trace
            };
            if point == self.graph.entry && self.graph.incoming_loans.iter()
                .any(|issue| issue.origin == origin && issue.loan == loan)
            {
                return Some(ReachabilityWitness { birth: WitnessBirth::Incoming, trace: ordered_trace(&forward, current) });
            }
            for &index in &self.incoming[point.0] {
                let edge = &self.graph.edges[index];
                if !self.reachable[edge.from.0] {
                    continue;
                }
                for prior in predecessor_origins(edge, Some(origin), loan) {
                    let Some(prior) = prior else {
                        return Some(ReachabilityWitness { birth: WitnessBirth::Edge(index), trace: ordered_trace(&forward, current) });
                    };
                    let previous = (edge.from, prior);
                    if seen.insert(previous) {
                        forward.insert(previous, (current, index));
                        work.push_back(previous);
                    }
                }
            }
        }
        None
    }

    /// Report whether both requested loans can reach the point on the
    /// same structural CFG path. The separate cheap candidate relation
    /// is necessary but not sufficient at a join. This query makes no
    /// claim about predicates, allocation state or call contracts.
    pub(super) fn reaches_together(
        &mut self,
        point: Point,
        left: (Origin, Loan),
        right: (Origin, Loan),
    ) -> bool {
        self.reaches_jointly(point, left, right, false, false, None).is_some()
    }

    pub(super) fn reaches_with_grant(
        &mut self,
        point: Point,
        live: (Origin, Loan),
        accessed: (Origin, Loan),
    ) -> bool {
        self.reaches_jointly(point, live, accessed, true, false, None).is_some()
    }

    pub(super) fn witness_for_grant(
        &mut self,
        point: Point,
        live: (Origin, Loan),
        accessed: (Origin, Loan),
    ) -> Option<JointWitness> {
        let finish = (point, Some(live.0), Some(accessed.0), false);
        let mut links = HashMap::new();
        let start = self.reaches_jointly(point, live, accessed, true, false, Some(&mut links))?;
        let mut prior = start;
        let mut trace = Vec::new();
        while prior != finish {
            let (next, edge) = *links.get(&prior)?;
            trace.push(edge);
            prior = next;
        }
        Some(JointWitness { start: start.0, trace })
    }

    /// A repeated static loan label may designate two distinct dynamic
    /// issuances. Absence of that paired path, not absence of a loop in
    /// the surrounding body, is the point-sensitive identity proof.
    pub(super) fn different_generation(
        &mut self,
        point: Point,
        live: Origin,
        accessed: Origin,
        label: Loan,
    ) -> bool {
        self.reaches_jointly(point, (live, label), (accessed, label), true, true, None).is_some()
    }

    fn reaches_jointly(
        &mut self,
        point: Point,
        left: (Origin, Loan),
        right: (Origin, Loan),
        grants_only: bool,
        distinct_generation: bool,
        mut witness: Option<&mut HashMap<JointState, (JointState, usize)>>,
    ) -> Option<JointState> {
        if !self.reachable[point.0] {
            return None;
        }
        let finish = (point, Some(left.0), Some(right.0), false);
        let mut work = vec![finish];
        let mut visited = HashSet::new();
        while let Some(state @ (point, a, b, split)) = work.pop() {
            if a.is_some_and(|origin| !self.global[origin.0].contains(&left.1))
                || b.is_some_and(|origin| !self.global[origin.0].contains(&right.1))
                || !visited.insert(state)
            {
                continue;
            }
            self.stats.joint_point_origins_examined += 1;
            if a.is_none() && b.is_none() {
                if !distinct_generation || split { return Some(state); }
                continue;
            }
            if point == self.graph.entry {
                let offered = |goal: Option<Origin>, loan: Loan| goal.is_none() || self.graph.incoming_loans.iter()
                    .any(|issue| issue.loan == loan && Some(issue.origin) == goal);
                if offered(a, left.1) && offered(b, right.1) && (!distinct_generation || split) {
                    return Some(state);
                }
            }
            for &index in &self.incoming[point.0] {
                let edge = &self.graph.edges[index];
                if !self.reachable[edge.from.0] {
                    continue;
                }
                for a in predecessor_origins(edge, a, left.1) {
                    for b in predecessor_for(edge, b, right.1, grants_only) {
                        let split = split || (distinct_generation && (a.is_none() != b.is_none()));
                        let previous = (edge.from, a, b, split);
                        if let Some(links) = witness.as_deref_mut() {
                            if previous == finish || links.contains_key(&previous) {
                                continue;
                            }
                            links.insert(previous, (state, index));
                        }
                        work.push(previous);
                    }
                }
            }
        }
        None
    }

    /// Resolve the next value through the specified transition only.
    /// Facts from a different incoming edge at the successor do not
    /// establish this occurrence's lifetime obligations.
    pub(super) fn reaches_via(&mut self, index: usize, origin: Origin, loan: Loan) -> bool {
        let graph = self.graph;
        let edge = &graph.edges[index];
        if self.graph.impossible.contains(&index) || !self.reachable[edge.from.0] || !self.live[edge.to.0].contains(&origin) {
            return false;
        }
        predecessor_origins(edge, Some(origin), loan).any(|prior| match prior {
            None => true,
            Some(origin) => self.resolve(Candidate { point: edge.from, origin, loan }) == OriginVerdict::ReachesPoint,
        })
    }

    /// Reachability from an executed change to a later use. Changes
    /// occur on transitions leaving the anchored point, not before the
    /// observation made at the same point.
    #[cfg(test)]
    pub(super) fn reaches_after_without(
        &self,
        change: Point,
        observation: Point,
        mut restored: impl FnMut(Point) -> bool,
    ) -> bool {
        self.reaches_after_without_edge(change, observation, |_, prior| restored(prior))
    }

    pub(super) fn reaches_after_without_edge(
        &self,
        change: Point,
        observation: Point,
        mut restored: impl FnMut(usize, Point) -> bool,
    ) -> bool {
        if !self.reachable[observation.0] {
            return false;
        }
        let mut visited = HashSet::new();
        let mut work = vec![observation];
        while let Some(point) = work.pop() {
            if !visited.insert(point) {
                continue;
            }
            for &index in &self.incoming[point.0] {
                let prior = self.graph.edges[index].from;
                if !self.reachable[prior.0] || restored(index, prior) {
                    continue;
                }
                if prior == change {
                    return true;
                }
                work.push(prior);
            }
        }
        false
    }

    /// Only queried for concrete, potentially authorizing issuances.
    /// The same static site may produce different dynamic loans in a loop.
    pub(super) fn can_reissue(&self, point: Point) -> bool {
        self.cyclic.get_or_init(|| self.cyclic_points())[point.0]
    }

    /// One lazily computed arrangement of SCCs on the already filtered
    /// CFG. Checking a frozen operand must not walk the same loop graph
    /// for every candidate loan. Iterative walks avoid stack-depth limits.
    fn cyclic_points(&self) -> Vec<bool> {
        let points = self.graph.points;
        let mut seen = vec![false; points];
        let mut postorder = Vec::with_capacity(points);
        let mut stack = Vec::new();
        for root in 0..points {
            if std::mem::replace(&mut seen[root], true) { continue; }
            stack.push((root, 0));
            while let Some((point, edge_index)) = stack.last_mut() {
                if let Some(&edge) = self.outgoing[*point].get(*edge_index) {
                    *edge_index += 1;
                    let next = self.graph.edges[edge].to.0;
                    if !std::mem::replace(&mut seen[next], true) { stack.push((next, 0)); }
                } else {
                    postorder.push(*point);
                    stack.pop();
                }
            }
        }
        seen.fill(false);
        let mut cyclic = vec![false; points];
        let mut pending = Vec::new();
        let mut members = Vec::new();
        for root in postorder.into_iter().rev() {
            if std::mem::replace(&mut seen[root], true) { continue; }
            pending.push(root);
            while let Some(point) = pending.pop() {
                members.push(point);
                for &edge in &self.incoming[point] {
                    let parent = self.graph.edges[edge].from.0;
                    if !std::mem::replace(&mut seen[parent], true) { pending.push(parent); }
                }
            }
            let repeats = members.len() > 1 || self.outgoing[root].iter().any(|&edge| self.graph.edges[edge].to.0 == root);
            for point in members.drain(..) { cyclic[point] = repeats; }
        }
        cyclic
    }

    pub(super) fn is_reachable(&self, point: Point) -> bool {
        self.reachable[point.0]
    }

    pub(super) fn stats(&self) -> PrecisionStats {
        self.stats
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn edge(from: usize, to: usize, assignments: Vec<Assignment>, issues: Vec<Issuance>) -> Edge {
        Edge { from: Point(from), to: Point(to), assignments, issues }
    }

    fn observe(point: usize, origin: usize, loan: usize) -> Candidate {
        Candidate { point: Point(point), origin: Origin(origin), loan: Loan(loan) }
    }

    #[test]
    fn authored_null_and_owner_match_only_their_own_birth_paths() {
        let result = Origin(0);
        let allowed = HashSet::from([Loan(0)]);
        let edge = |from, to| Edge { from: Point(from), to: Point(to), assignments: vec![], issues: vec![] };
        let mut edges = vec![edge(0, 1), edge(0, 1), edge(1, 2), edge(1, 3), edge(2, 4), edge(3, 4)];
        edges[4].issues.push(Issuance { origin: result, loan: Loan(0) });
        edges[5].assignments.push(Assignment { destination: result, sources: vec![] });
        let graph = Graph { points: 5, origins: 1, entry: Point(0), incoming_loans: vec![], edges,
            impossible: std::sync::Arc::default(), uses: vec![(Point(4), result)] };
        let solver = Origins::new(&graph);
        let guards = HashMap::from([(2, true), (3, false)]);
        let partition = solver.observe_birth_paths(BirthPartition { success: 0, failure: 1, address_guards: &guards }).unwrap();
        let null = HashSet::from([(Point(3), result)]);
        assert_eq!(solver.matches_birth_partition(Point(4), result, &allowed, &null, &partition), Ok(()));
        assert_eq!(solver.matches_birth_partition(Point(4), result, &allowed, &HashSet::new(), &partition),
            Err(BirthMismatch::NotAuthoredNull));
        let unknown = HashMap::new();
        let unguarded = solver.observe_birth_paths(BirthPartition { address_guards: &unknown, success: 0, failure: 1 }).unwrap();
        assert!(solver.matches_birth_partition(Point(4), result, &allowed, &null, &unguarded).is_err());
    }

    #[test]
    fn definite_origin_requires_a_value_on_both_incoming_paths() {
        let slot = Origin(0);
        let left = Loan(0);
        let right = Loan(1);
        let graph = |kill| Graph {
            points: 4, origins: 1, entry: Point(0), impossible: Default::default(),
            incoming_loans: vec![], uses: vec![(Point(3), slot)],
            edges: vec![
                edge(0, 1, vec![], vec![Issuance { origin: slot, loan: left }]),
                edge(0, 2, vec![], vec![Issuance { origin: slot, loan: right }]),
                edge(1, 3, vec![], vec![]),
                edge(2, 3, if kill { vec![Assignment { destination: slot, sources: vec![] }] } else { vec![] }, vec![]),
            ],
        };
        let both = HashSet::from([left, right]);
        assert!(Origins::new(&graph(false)).always_carried_by(Point(3), slot, &both));
        assert!(!Origins::new(&graph(false)).always_carried_by(Point(3), slot, &HashSet::from([left])));
        assert!(!Origins::new(&graph(true)).always_carried_by(Point(3), slot, &both));
    }

    #[test]
    fn joint_reachability_distinguishes_old_and_current_generations_of_one_site() {
        let latest = Origin(0);
        let stored = Origin(1);
        let label = Loan(0);
        let birth = || vec![Issuance { origin: latest, loan: label }];
        let reset = || vec![Assignment { destination: latest, sources: vec![] }];
        let graph = Graph {
            points: 4, origins: 2, entry: Point(0),
            impossible: Default::default(), incoming_loans: vec![],
            edges: vec![
                edge(0, 1, reset(), birth()),
                edge(1, 2, vec![Assignment { destination: stored, sources: vec![latest] }], vec![]),
                edge(2, 1, reset(), birth()),
                edge(1, 3, vec![], vec![]),
            ],
            uses: vec![(Point(3), latest), (Point(3), stored)],
        };
        let mut solver = Origins::new(&graph);
        assert!(solver.different_generation(Point(3), stored, latest, label));
        assert!(!solver.different_generation(Point(3), latest, latest, label));
    }

    #[test]
    fn impossible_typed_predecessor_cannot_donate_a_loan_at_the_join() {
        let graph = Graph {
            points: 4, origins: 1, entry: Point(0),
            incoming_loans: vec![],
            impossible: std::sync::Arc::new(BTreeSet::from([1])),
            edges: vec![edge(0, 1, vec![], vec![]),
                edge(0, 2, vec![], vec![Issuance { origin: Origin(0), loan: Loan(0) }]),
                edge(1, 3, vec![], vec![]), edge(2, 3, vec![], vec![])],
            uses: vec![(Point(3), Origin(0))],
        };
        let mut solver = Origins::new(&graph);
        assert_eq!(solver.resolve_live(observe(3, 0, 0)), OriginVerdict::NotInFunctionWideRelation);
        assert!(!solver.reaches_via(3, Origin(0), Loan(0)));
    }

    #[test]
    fn child_reference_keeps_its_ancestor_live_without_carrying_its_grant() {
        let graph = Graph { impossible: Default::default(),
            points: 3,
            origins: 2,
            entry: Point(0),
            incoming_loans: vec![Issuance { origin: Origin(0), loan: Loan(0) }],
            edges: vec![
                edge(0, 1, vec![Assignment { destination: Origin(1), sources: vec![Origin(0)] }],
                    vec![Issuance { origin: Origin(1), loan: Loan(1) }]),
                edge(1, 2, vec![], vec![]),
            ],
            uses: vec![(Point(2), Origin(1))],
        };
        let mut solver = Origins::new(&graph);
        assert!(solver.reaches_together(Point(2), (Origin(1), Loan(0)), (Origin(1), Loan(1))));
        assert!(solver.reaches_with_grant(Point(2), (Origin(1), Loan(0)), (Origin(1), Loan(1))));
        assert!(!solver.reaches_with_grant(Point(2), (Origin(1), Loan(1)), (Origin(1), Loan(0))));
        assert_eq!(solver.witness_for_grant(Point(2), (Origin(1), Loan(0)), (Origin(1), Loan(1))),
            Some(JointWitness { start: Point(0), trace: vec![0, 1] }));
    }

    #[test]
    fn independent_branch_origins_do_not_appear_on_the_same_path() {
        let graph = Graph { impossible: Default::default(),
            points: 4, origins: 2, entry: Point(0), incoming_loans: vec![],
            edges: vec![
                edge(0, 1, vec![], vec![Issuance { origin: Origin(0), loan: Loan(0) }]),
                edge(0, 2, vec![], vec![Issuance { origin: Origin(1), loan: Loan(1) }]),
                edge(1, 3, vec![], vec![]),
                edge(2, 3, vec![], vec![]),
            ],
            uses: vec![(Point(3), Origin(0)), (Point(3), Origin(1))],
        };
        let mut analysis = Origins::new(&graph);
        assert_eq!(analysis.resolve_live(observe(3, 0, 0)), OriginVerdict::ReachesPoint);
        assert_eq!(analysis.resolve_live(observe(3, 1, 1)), OriginVerdict::ReachesPoint);
        assert!(!analysis.reaches_together(Point(3), (Origin(0), Loan(0)), (Origin(1), Loan(1))));
        assert!(analysis.reaches_together(Point(3), (Origin(0), Loan(0)), (Origin(0), Loan(0))));
    }

    #[test]
    fn only_points_in_syntactic_cycles_can_reissue_a_frozen_operand() {
        let graph = Graph {
            points: 6, origins: 0, entry: Point(0), incoming_loans: vec![], uses: vec![],
            impossible: BTreeSet::from([5]).into(),
            edges: vec![
                edge(0, 1, vec![], vec![]), edge(1, 2, vec![], vec![]),
                edge(2, 1, vec![], vec![]), edge(2, 3, vec![], vec![]),
                edge(3, 4, vec![], vec![]), edge(4, 4, vec![], vec![]),
                edge(4, 5, vec![], vec![]), edge(5, 5, vec![], vec![]),
            ],
        };
        let solver = Origins::new(&graph);
        assert_eq!((0..6).map(|i| solver.can_reissue(Point(i))).collect::<Vec<_>>(),
            vec![false, true, true, false, false, true]);
    }

    #[test]
    fn restoration_applies_to_its_guarded_edge_not_the_other_continuation() {
        let graph = Graph {
            points: 5, origins: 0, entry: Point(0), incoming_loans: Vec::new(), uses: Vec::new(),
            impossible: BTreeSet::new().into(),
            edges: vec![
                edge(0, 1, vec![], vec![]), edge(1, 2, vec![], vec![]),
                edge(1, 3, vec![], vec![]), edge(2, 4, vec![], vec![]),
                edge(3, 4, vec![], vec![]),
            ],
        };
        let solver = Origins::new(&graph);
        assert!(!solver.reaches_after_without_edge(Point(0), Point(2), |edge, _| edge == 1));
        assert!(solver.reaches_after_without_edge(Point(0), Point(3), |edge, _| edge == 1));
        assert!(solver.reaches_after_without_edge(Point(0), Point(4), |edge, _| edge == 1));
    }

    #[test]
    fn a_join_does_not_attribute_the_other_edges_value_to_this_edge() {
        let graph = Graph { impossible: Default::default(),
            points: 4, origins: 1, entry: Point(0), incoming_loans: vec![],
            edges: vec![
                edge(0, 1, vec![], vec![Issuance { origin: Origin(0), loan: Loan(0) }]),
                edge(0, 2, vec![], vec![]),
                edge(1, 3, vec![], vec![]), edge(2, 3, vec![], vec![]),
            ],
            uses: vec![(Point(3), Origin(0))],
        };
        let mut analysis = Origins::new(&graph);
        assert!(analysis.reaches_via(2, Origin(0), Loan(0)));
        assert!(!analysis.reaches_via(3, Origin(0), Loan(0)));
        assert_eq!(analysis.witness(observe(3, 0, 0)), Some(ReachabilityWitness {
            birth: WitnessBirth::Edge(0), trace: vec![2],
        }));
    }

    #[test]
    fn restored_branch_cuts_only_its_own_change_history() {
        let graph = Graph { impossible: Default::default(),
            points: 6, origins: 0, entry: Point(0), incoming_loans: vec![],
            edges: vec![
                edge(0, 1, vec![], vec![]), edge(1, 2, vec![], vec![]), edge(1, 3, vec![], vec![]),
                edge(2, 4, vec![], vec![]), edge(3, 5, vec![], vec![]), edge(4, 5, vec![], vec![]),
            ],
            uses: Vec::new(),
        };
        let analysis = Origins::new(&graph);
        assert!(!analysis.reaches_after_without(Point(0), Point(4), |point| point == Point(2)));
        assert!(analysis.reaches_after_without(Point(0), Point(5), |point| point == Point(2)));
        assert!(!analysis.reaches_after_without(Point(0), Point(0), |_| false));
    }

    #[test]
    fn refine_only_relevant_observations() {
        let graph = Graph { impossible: Default::default(), points: 6, origins: 3, entry: Point(0), incoming_loans: vec![], edges: vec![
            edge(0, 1, vec![], vec![Issuance { origin: Origin(0), loan: Loan(0) }]),
            edge(1, 2, vec![Assignment { destination: Origin(1), sources: vec![Origin(0)] }], vec![]),
            edge(1, 3, vec![], vec![]),
            edge(2, 4, vec![], vec![]),
            edge(3, 4, vec![], vec![]),
            edge(4, 5, vec![Assignment { destination: Origin(1), sources: vec![] }], vec![]),
        ], uses: vec![] };
        let mut analysis = Origins::new(&graph);
        assert_eq!(analysis.resolve(observe(3, 2, 0)), OriginVerdict::NotInFunctionWideRelation);
        assert_eq!(analysis.stats(), PrecisionStats::default());
        assert_eq!(analysis.resolve(observe(3, 1, 0)), OriginVerdict::NotAtPoint);
        assert_eq!(analysis.resolve(observe(4, 1, 0)), OriginVerdict::ReachesPoint);
        assert_eq!(analysis.resolve(observe(5, 1, 0)), OriginVerdict::NotAtPoint);
        let counted = analysis.stats();
        assert_eq!(counted.candidates_refined, 3);
        analysis.demand([(Point(4), Origin(1)), (Point(5), Origin(1))]);
        assert_eq!(analysis.resolve_live(observe(4, 1, 0)), OriginVerdict::ReachesPoint);
        assert_eq!(analysis.resolve_live(observe(5, 1, 0)), OriginVerdict::NotAtPoint);
        assert_eq!(analysis.stats(), counted);
    }

    #[test]
    fn grouped_transfer_reads_previous_origins() {
        let graph = Graph { impossible: Default::default(), points: 3, origins: 2, entry: Point(0), incoming_loans: vec![], edges: vec![
            edge(0, 1, vec![], vec![
                Issuance { origin: Origin(0), loan: Loan(0) },
                Issuance { origin: Origin(1), loan: Loan(1) },
            ]),
            edge(1, 2, vec![
                Assignment { destination: Origin(0), sources: vec![Origin(1)] },
                Assignment { destination: Origin(1), sources: vec![Origin(0)] },
            ], vec![]),
        ], uses: vec![] };
        let mut analysis = Origins::new(&graph);
        assert_eq!(analysis.resolve(observe(2, 0, 0)), OriginVerdict::NotAtPoint);
        assert_eq!(analysis.resolve(observe(2, 0, 1)), OriginVerdict::ReachesPoint);
        assert_eq!(analysis.resolve(observe(2, 1, 0)), OriginVerdict::ReachesPoint);
        assert_eq!(analysis.resolve(observe(2, 1, 1)), OriginVerdict::NotAtPoint);
    }

    #[test]
    fn use_demand_does_not_survive_strong_update() {
        let graph = Graph { impossible: Default::default(), points: 4, origins: 2, entry: Point(0), incoming_loans: vec![], edges: vec![
            edge(0, 1, vec![], vec![
                Issuance { origin: Origin(0), loan: Loan(0) },
                Issuance { origin: Origin(1), loan: Loan(1) },
            ]),
            edge(1, 2, vec![Assignment { destination: Origin(0), sources: vec![Origin(1)] }], vec![]),
            edge(2, 3, vec![], vec![]),
        ], uses: vec![(Point(2), Origin(0))] };
        let mut analysis = Origins::new(&graph);
        assert_eq!(analysis.resolve_live(observe(1, 0, 0)), OriginVerdict::NotLiveAtPoint);
        assert_eq!(analysis.resolve_live(observe(1, 1, 1)), OriginVerdict::ReachesPoint);
        assert_eq!(analysis.resolve_live(observe(2, 0, 1)), OriginVerdict::ReachesPoint);
        assert_eq!(analysis.resolve_live(observe(3, 0, 1)), OriginVerdict::NotLiveAtPoint);
    }

    #[test]
    fn cyclic_flow_reaches_a_fixpoint_without_a_cutoff() {
        let graph = Graph { impossible: Default::default(), points: 4, origins: 2, entry: Point(0), incoming_loans: vec![], edges: vec![
            edge(0, 1, vec![], vec![Issuance { origin: Origin(0), loan: Loan(0) }]),
            edge(1, 2, vec![Assignment { destination: Origin(1), sources: vec![Origin(0)] }], vec![]),
            edge(2, 1, vec![], vec![]),
            edge(1, 3, vec![Assignment { destination: Origin(0), sources: vec![] }], vec![]),
        ], uses: vec![] };
        let mut analysis = Origins::new(&graph);
        assert_eq!(analysis.resolve(observe(3, 0, 0)), OriginVerdict::NotAtPoint);
        assert_eq!(analysis.resolve(observe(3, 1, 0)), OriginVerdict::ReachesPoint);
    }
}
