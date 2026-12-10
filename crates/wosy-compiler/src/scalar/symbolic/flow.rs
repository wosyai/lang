//! Path partitions follow the prepared graph's successors, not the parser's
//! nesting. A guard depends on values from this activation and arrival.

use super::{Condition, PathCondition};
use super::super::{
    SemanticExecutionAddress, SemanticFlow, SemanticFlowEdge, SemanticFlowGuard,
    SemanticFlowPoint, SemanticLookup,
};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

pub struct ExecutionGraph {
    root: SemanticExecutionAddress,
    entry: SemanticFlowPoint,
    completion: SemanticFlowPoint,
    successors: HashMap<SemanticFlowPoint, Vec<SemanticFlowEdge>>,
}

impl ExecutionGraph {
    pub(crate) fn from_prepared(root: SemanticExecutionAddress, flow: SemanticFlow) -> Self {
        let SemanticFlow { entry, completion, edges } = flow;
        let mut successors = HashMap::<_, Vec<_>>::new();
        for edge in edges {
            successors.entry(edge.from).or_default().push(edge);
        }
        Self { root, entry, completion, successors }
    }

    pub fn root(&self) -> &SemanticExecutionAddress { &self.root }
    pub fn entry(&self) -> SemanticFlowPoint { self.entry }
    pub fn completion(&self) -> SemanticFlowPoint { self.completion }

    pub fn successors(&self, point: SemanticFlowPoint) -> &[SemanticFlowEdge] {
        self.successors.get(&point).map_or(&[], Vec::as_slice)
    }

    /// Traverse the actual executable component in deterministic successor
    /// order, including every guard. Descriptive occurrence islands are
    /// never runtime corridors. This says nothing about a guard's truth.
    pub(super) fn entry_points(&self) -> impl Iterator<Item = SemanticFlowPoint> + '_ {
        let mut work = vec![self.entry];
        let mut seen = HashSet::new();
        std::iter::from_fn(move || {
            while let Some(point) = work.pop() {
                if !seen.insert(point) { continue; }
                work.extend(self.successors(point).iter().rev().map(|edge| edge.to));
                return Some(point);
            }
            None
        })
    }

    /// An intentionally guard-agnostic forward closure: unresolved work
    /// may take every prepared continuation, but cannot jump to a point
    /// absent from this graph. Reuse the indexed semantic adjacency.
    pub(super) fn future_points(&self, seeds: impl IntoIterator<Item = SemanticFlowPoint>)
        -> Option<HashSet<SemanticFlowPoint>>
    {
        let mut work: Vec<_> = seeds.into_iter().collect();
        let mut unanchored: HashSet<_> = work.iter().copied().filter(|point|
            *point != self.entry && *point != self.completion && !self.successors.contains_key(point)).collect();
        if !unanchored.is_empty() {
            for edge in self.successors.values().flatten() {
                unanchored.remove(&edge.to);
                if unanchored.is_empty() { break; }
            }
        }
        if !unanchored.is_empty() { return None; }
        let mut reached = HashSet::new();
        while let Some(at) = work.pop() {
            if !reached.insert(at) { continue; }
            work.extend(self.successors(at).iter().map(|edge| edge.to));
        }
        Some(reached)
    }

    /// Partition successors given *evaluated* guard conditions. The caller
    /// must implement the precise meaning of compound guards: for example a
    /// default match arm excludes earlier covering cases, not a fresh Bool.
    /// A missing evaluation is returned as deferred, not treated as true or
    /// false, and the enclosing analysis cannot close its state space yet.
    pub fn partition(
        &self, point: SemanticFlowPoint, path: &PathCondition,
        mut evaluate: impl FnMut(SemanticFlowGuard) -> Option<Condition>,
    ) -> Vec<EdgePath> {
        let mut results = Vec::new();
        for edge in self.successors(point).iter().copied() {
            match edge.guard {
                SemanticFlowGuard::Next => results.push(EdgePath::Feasible { edge, path: path.clone() }),
                guard => match evaluate(guard) {
                    Some(condition) => results.extend(path.refine(&condition, true).into_iter()
                        .map(|path| EdgePath::Feasible { edge, path })),
                    None => results.push(EdgePath::Deferred { edge, path: path.clone() }),
                },
            }
        }
        results
    }
}

pub enum EdgePath {
    Feasible { edge: SemanticFlowEdge, path: PathCondition },
    Deferred { edge: SemanticFlowEdge, path: PathCondition },
}

impl super::PreparedExecution<'_> {
    /// Reading a graph records the same typed flow observation relied on by
    /// its consumers. The graph's adjacency index contains no extra facts.
    pub fn graph(&mut self, root: &SemanticExecutionAddress) -> SemanticLookup<Arc<ExecutionGraph>> {
        if let Some(graph) = self.graphs.get(root) {
            return SemanticLookup::Found(Arc::clone(graph));
        }
        match self.flow(root) {
            SemanticLookup::Found(flow) => {
                let graph = Arc::new(ExecutionGraph::from_prepared(root.clone(), flow));
                self.graphs.insert(root.clone(), Arc::clone(&graph));
                SemanticLookup::Found(graph)
            },
            SemanticLookup::Absent => SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => SemanticLookup::AmbiguousModule,
            SemanticLookup::Unavailable => SemanticLookup::Unavailable,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::SemanticModuleId;

    #[test]
    fn graph_receipts_are_shared_only_inside_one_observation_session() {
        use crate::{derive_scalar_declarations_from_cst, parse_source, prepare_scalar_project,
                    ScalarPreparationInputs, ScalarTargetLayout, SemanticQuery};
        let source = wosy_syntax::SourceIdentity::new("p".into(), "p".into(), "main.w".into(), "r".into());
        let parsed = parse_source(source.clone(), "%%start u8 initial = 1; %%end".into(), &[]);
        assert!(parsed.diagnostics.is_empty());
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let root = SemanticExecutionAddress::ModuleInitialization((&source).into());
        let mut execution = crate::symbolic::PreparedExecution::new(&prepared);
        let SemanticLookup::Found(first) = execution.graph(&root) else { panic!("prepared graph"); };
        let SemanticLookup::Found(second) = execution.graph(&root) else { panic!("same graph"); };
        assert!(Arc::ptr_eq(&first, &second));
        let receipt = execution.take_reads();
        assert_eq!(receipt.receipts().filter(|receipt| receipt.query == SemanticQuery::Flow(root.clone())).count(), 1);
        let SemanticLookup::Found(fresh) = execution.graph(&root) else { panic!("next observation"); };
        assert!(!Arc::ptr_eq(&first, &fresh));
        assert_eq!(execution.take_reads().receipts().filter(|receipt|
            receipt.query == SemanticQuery::Flow(root.clone())).count(), 1);
    }

    #[test]
    fn unrefined_guard_survives_as_deferred_not_a_possible_certificate() {
        use SemanticFlowGuard as Guard;
        use SemanticFlowPoint as Point;
        let root = SemanticExecutionAddress::ModuleInitialization(SemanticModuleId {
            project: "p".into(), package: "p".into(), path: "main.w".into(),
        });
        let entry = Point::Item { block: 0, item: 0 };
        let yes = Point::Item { block: 1, item: 0 };
        let no = Point::Item { block: 2, item: 0 };
        let graph = ExecutionGraph::from_prepared(root, SemanticFlow {
            entry, completion: Point::Terminal,
            edges: vec![
                SemanticFlowEdge { from: entry, to: yes, guard: Guard::Boolean { condition: 0, value: true } },
                SemanticFlowEdge { from: entry, to: no, guard: Guard::Boolean { condition: 0, value: false } },
            ],
        });
        let state = PathCondition::default();
        let steps = graph.partition(entry, &state, |_| None);
        assert!(matches!(steps.as_slice(), [EdgePath::Deferred { .. }, EdgePath::Deferred { .. }]));
        let steps = graph.partition(entry, &state, |guard| match guard {
            Guard::Boolean { value, .. } => Some(Condition::Constant(value)), _ => None,
        });
        assert!(matches!(steps.as_slice(), [EdgePath::Feasible { edge, .. }] if edge.to == yes));
    }
}
