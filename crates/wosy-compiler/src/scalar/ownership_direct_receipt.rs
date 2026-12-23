//! Exact local scalar grants at plain reads, not a second origin solver.
//! Nothing is joined: leaving a straight-line segment forgets every copy.
use super::ownership_flow::{LocalOriginFacts, OriginKey};
use super::ownership_origins::{Edge, Loan, Origin, Origins, Point};
use super::ownership_prepare::{AccessIntent, PlaceRoot};
use super::{SemanticFlowPoint, SemanticLocalSlot, SemanticNode, SemanticStorageFact, SemanticType};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy)]
enum CopyStep { Birth(Loan), Installed(Loan), Read(Loan) }

#[derive(Default)]
pub(super) struct DirectReads {
    rows: HashMap<(Point, Origin), Loan>,
    #[cfg(test)]
    pub(super) work: Work,
}

#[cfg(test)]
#[derive(Debug, Default, Copy, Clone)]
pub(super) struct Work {
    pub(super) preparation_rows: usize,
    pub(super) visited_points: usize,
    pub(super) assignment_rows: usize,
    pub(super) issuance_rows: usize,
    pub(super) checked_reads: usize,
    pub(super) placement_lookups: usize,
}

impl DirectReads {
    pub(super) fn at(&self, point: Point, origin: Origin) -> Option<Loan> {
        self.rows.get(&(point, origin)).copied()
    }

    pub(super) fn read_for_placement(&mut self, point: Point, origin: Origin) -> Option<Loan> {
        #[cfg(test)]
        { self.work.placement_lookups += 1; }
        self.at(point, origin)
    }

    pub(super) fn observe<'a>(facts: &'a LocalOriginFacts) -> (Origins<'a>, Self) {
        let mut result = Self::default();
        let mut requested = HashMap::<Point, Vec<Origin>>::new();
        let mut exposed = HashSet::new();
        for row in &facts.places {
            match (&row.intent, &row.place.root) {
                (AccessIntent::Observe, PlaceRoot::CheckedReference { value: SemanticNode::Expression(id), .. })
                    if row.place.steps.is_empty() && matches!(row.place.ty, SemanticType::Primitive(_)) => {
                    if let Some(&origin) = facts.keys.get(&OriginKey::Value { occurrence: *id, output: 0 }) {
                        requested.entry(facts.points[&row.point]).or_default().push(origin);
                    }
                }
                (AccessIntent::Borrow(_) | AccessIntent::ExposeRawAddress, PlaceRoot::Storage(storage)) => {
                    exposed.insert(storage);
                }
                _ => {}
            }
        }
        #[cfg(test)]
        { result.work.preparation_rows += facts.places.len(); }
        if requested.is_empty() { return (Origins::new(&facts.graph), result); }
        for cell in facts.closures.iter().flat_map(|closure| &closure.construction.cells) {
            #[cfg(test)]
            { result.work.preparation_rows += 1; }
            if cell.owner == facts.root { exposed.insert(&cell.storage); }
        }
        let mut installs = HashSet::new();
        for binding in &facts.bindings {
            let SemanticStorageFact::Local(SemanticLocalSlot::Item { .. }) = binding.storage else { continue; };
            if !matches!(binding.ty, SemanticType::CheckedReference { .. }) || exposed.contains(&binding.storage)
                || !binding.initializes_value || binding.success_edge.is_some() || binding.failure_edge.is_some()
            { continue; }
            if let Some(&origin) = facts.keys.get(&OriginKey::Slot(binding.storage.clone())) {
                installs.insert((binding.install, origin));
            }
        }
        #[cfg(test)]
        { result.work.preparation_rows += facts.bindings.len(); }
        if installs.is_empty() { return (Origins::new(&facts.graph), result); }
        let mut current = HashMap::<Origin, CopyStep>::new();
        let mut pending = Vec::new();
        let solver = Origins::with_linear_steps(&facts.graph, |point, prior: Option<&Edge>| {
            #[cfg(test)]
            { result.work.visited_points += 1; }
            if let Some(edge) = prior {
                // Grouped replacements sample their sources before any install.
                for row in &edge.assignments {
                    let copy = match row.sources.as_slice() {
                        [] => {
                            let mut issues = edge.issues.iter().filter(|issue| issue.origin == row.destination);
                            issues.next().and_then(|issue| {
                                let site = facts.sites.get(issue.loan.0)?;
                                (issues.next().is_none() && site.creation == edge.from && site.loan == issue.loan
                                    && matches!(site.place.root, PlaceRoot::Storage(SemanticStorageFact::Local(SemanticLocalSlot::Item { .. })))
                                    && site.place.steps.is_empty() && matches!(site.place.ty, SemanticType::Primitive(_)))
                                    .then_some(CopyStep::Birth(issue.loan))
                            })
                        }
                        [source] if edge.issues.iter().all(|issue| issue.origin != row.destination) =>
                            match current.get(source) {
                                Some(&CopyStep::Birth(loan)) if installs.contains(&(edge.from, row.destination)) =>
                                    Some(CopyStep::Installed(loan)),
                                Some(&CopyStep::Installed(loan)) => match facts.point_anchors[edge.from.0] {
                                    SemanticFlowPoint::Execute(SemanticNode::Expression(id))
                                        if facts.keys.get(&OriginKey::Value { occurrence: id, output: 0 }) == Some(&row.destination) =>
                                        Some(CopyStep::Read(loan)),
                                    _ => None,
                                },
                                _ => None,
                            },
                        _ => None,
                    };
                    pending.push((row.destination, copy));
                }
                // Issuances without a modeled direct definition cannot retain old receipts.
                for issue in &edge.issues { current.remove(&issue.origin); }
                for (destination, copy) in pending.drain(..) {
                    if let Some(copy) = copy { current.insert(destination, copy); }
                    else { current.remove(&destination); }
                }
                #[cfg(test)]
                { result.work.assignment_rows += edge.assignments.len(); result.work.issuance_rows += edge.issues.len(); }
            } else { current.clear(); }
            if let Some(reads) = requested.get(&point) {
                for &origin in reads {
                    #[cfg(test)]
                    { result.work.checked_reads += 1; }
                    if let Some(&CopyStep::Read(loan)) = current.get(&origin) { result.rows.insert((point, origin), loan); }
                }
            }
        });
        (solver, result)
    }
}
