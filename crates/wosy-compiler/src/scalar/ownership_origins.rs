//! Flow-sensitive origin propagation for the Build ownership consumer.
//!
//! This engine consumes interned facts rather than source syntax. A cheap
//! function-wide subset relation is shared by all observations. Only candidate
//! conflicts cause a traversal of the point-and-origin graph.

use std::collections::{BTreeSet, HashSet, VecDeque};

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
    pub(super) edges: Vec<Edge>,
}

/// A client determines actual overlap and which origins can participate in
/// this access. This engine decides only whether those origins can carry
/// the candidate loan at the selected point.
pub(super) struct Candidate {
    pub(super) point: Point,
    pub(super) origin: Origin,
    pub(super) loan: Loan,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum OriginVerdict {
    NotInFunctionWideRelation,
    NotAtPoint,
    ReachesPoint,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct PrecisionStats {
    pub(super) candidates_refined: usize,
    pub(super) point_origins_examined: usize,
}

pub(super) struct Origins<'a> {
    graph: &'a Graph,
    incoming: Vec<Vec<usize>>,
    reachable: Vec<bool>,
    global: Vec<BTreeSet<Loan>>,
    stats: PrecisionStats,
}

impl<'a> Origins<'a> {
    pub(super) fn new(graph: &'a Graph) -> Self {
        assert!(graph.entry.0 < graph.points);
        let mut incoming = vec![Vec::new(); graph.points];
        let mut outgoing = vec![Vec::new(); graph.points];
        for (index, edge) in graph.edges.iter().enumerate() {
            incoming[edge.to.0].push(index);
            outgoing[edge.from.0].push(index);
        }
        let mut reachable = vec![false; graph.points];
        reachable[graph.entry.0] = true;
        let mut points = vec![graph.entry];
        while let Some(point) = points.pop() {
            for &index in &outgoing[point.0] {
                let target = graph.edges[index].to;
                if !std::mem::replace(&mut reachable[target.0], true) {
                    points.push(target);
                }
            }
        }

        let mut subset = vec![BTreeSet::new(); graph.origins];
        let mut global = vec![BTreeSet::new(); graph.origins];
        let mut queue = VecDeque::new();
        for edge in graph.edges.iter().filter(|edge| reachable[edge.from.0]) {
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
        Self { graph, incoming, reachable, global, stats: PrecisionStats::default() }
    }

    pub(super) fn resolve(&mut self, candidate: Candidate) -> OriginVerdict {
        let Candidate { point, origin, loan } = candidate;
        if !self.reachable[point.0] || !self.global[origin.0].contains(&loan) {
            return OriginVerdict::NotInFunctionWideRelation;
        }
        self.stats.candidates_refined += 1;
        let mut visited = HashSet::new();
        let mut work = vec![(point, origin)];
        while let Some((point, origin)) = work.pop() {
            if !self.global[origin.0].contains(&loan) || !visited.insert((point, origin)) {
                continue;
            }
            self.stats.point_origins_examined += 1;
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
    fn refine_only_relevant_observations() {
        let graph = Graph { points: 6, origins: 3, entry: Point(0), edges: vec![
            edge(0, 1, vec![], vec![Issuance { origin: Origin(0), loan: Loan(0) }]),
            edge(1, 2, vec![Assignment { destination: Origin(1), sources: vec![Origin(0)] }], vec![]),
            edge(1, 3, vec![], vec![]),
            edge(2, 4, vec![], vec![]),
            edge(3, 4, vec![], vec![]),
            edge(4, 5, vec![Assignment { destination: Origin(1), sources: vec![] }], vec![]),
        ] };
        let mut analysis = Origins::new(&graph);
        assert_eq!(analysis.resolve(observe(3, 2, 0)), OriginVerdict::NotInFunctionWideRelation);
        assert_eq!(analysis.stats(), PrecisionStats::default());
        assert_eq!(analysis.resolve(observe(3, 1, 0)), OriginVerdict::NotAtPoint);
        assert_eq!(analysis.resolve(observe(4, 1, 0)), OriginVerdict::ReachesPoint);
        assert_eq!(analysis.resolve(observe(5, 1, 0)), OriginVerdict::NotAtPoint);
        assert_eq!(analysis.stats().candidates_refined, 3);
    }

    #[test]
    fn grouped_transfer_reads_previous_origins() {
        let graph = Graph { points: 3, origins: 2, entry: Point(0), edges: vec![
            edge(0, 1, vec![], vec![
                Issuance { origin: Origin(0), loan: Loan(0) },
                Issuance { origin: Origin(1), loan: Loan(1) },
            ]),
            edge(1, 2, vec![
                Assignment { destination: Origin(0), sources: vec![Origin(1)] },
                Assignment { destination: Origin(1), sources: vec![Origin(0)] },
            ], vec![]),
        ] };
        let mut analysis = Origins::new(&graph);
        assert_eq!(analysis.resolve(observe(2, 0, 0)), OriginVerdict::NotAtPoint);
        assert_eq!(analysis.resolve(observe(2, 0, 1)), OriginVerdict::ReachesPoint);
        assert_eq!(analysis.resolve(observe(2, 1, 0)), OriginVerdict::ReachesPoint);
        assert_eq!(analysis.resolve(observe(2, 1, 1)), OriginVerdict::NotAtPoint);
    }

    #[test]
    fn cyclic_flow_reaches_a_fixpoint_without_a_cutoff() {
        let graph = Graph { points: 4, origins: 2, entry: Point(0), edges: vec![
            edge(0, 1, vec![], vec![Issuance { origin: Origin(0), loan: Loan(0) }]),
            edge(1, 2, vec![Assignment { destination: Origin(1), sources: vec![Origin(0)] }], vec![]),
            edge(2, 1, vec![], vec![]),
            edge(1, 3, vec![Assignment { destination: Origin(0), sources: vec![] }], vec![]),
        ] };
        let mut analysis = Origins::new(&graph);
        assert_eq!(analysis.resolve(observe(3, 0, 0)), OriginVerdict::NotAtPoint);
        assert_eq!(analysis.resolve(observe(3, 1, 0)), OriginVerdict::ReachesPoint);
    }
}
