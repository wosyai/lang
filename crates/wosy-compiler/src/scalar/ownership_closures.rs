//! Descriptor transport over the prepared execution topology. Each closure
//! refers to the lexical cells collected at construction; selecting a copy
//! of the descriptor does not copy the cells or freeze the values in them.

use super::ownership_flow::{LocalOriginFacts, OriginKey, TransferTarget};
use super::ownership_origins::{Assignment, Candidate, Edge, Graph, Issuance, Loan, Origin, OriginVerdict, Origins, Point};
use super::ownership_prepare::{PlaceRoot, ValueSource};
use super::ownership_subplaces::Timing;
use super::{
    SemanticCaptureFact, SemanticClosureSite, SemanticExecutionAddress, SemanticInvocationTarget,
    SemanticLocalSlot, SemanticStorageFact, SemanticType,
};
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum DescriptorDemand {
    Invocation { index: usize },
    Pass { transport: usize },
    Publication { transport: usize },
    ScopedYield { transport: usize },
    Embed { transport: usize },
    Store { transport: usize, external: bool },
}

/// A callable is returned by this actual invocation. Its lexical
/// environment still belongs to the activated provider; the caller
/// cannot use an arbitrary same-signature constructor in its place.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct ReturnedDescriptor {
    pub(super) invocation: usize,
    pub(super) output: usize,
}

#[derive(Debug, Eq, PartialEq)]
pub(super) struct DescriptorObservation {
    pub(super) demand: DescriptorDemand,
    pub(super) point: Point,
    pub(super) constructions: Vec<usize>,
    pub(super) invocation_outputs: Vec<ReturnedDescriptor>,
    pub(super) formal_providers: Vec<usize>,
    /// An argument, load, nested output or context not yet resolved to
    /// a concrete descriptor. This is never evidence of local placement.
    pub(super) includes_unresolved: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CellPlacement {
    Local,
    Promote,
    NeedsEscapeProof,
    Inherited,
}

/// A cell template shared by the descriptors of one activation. Each
/// concrete activation still owns a separate cell. Published descriptors
/// require placement analysis; passing or embedding them is not by itself
/// a proof of escape (nor a proof they remain local).
#[derive(Debug, Eq, PartialEq)]
pub(super) struct EnvironmentCell {
    pub(super) cell: SemanticCaptureFact,
    pub(super) descriptors: Vec<usize>,
    pub(super) publications: Vec<usize>,
    pub(super) pending_uses: Vec<usize>,
    pub(super) placement: CellPlacement,
}

pub(super) fn environment_cells(
    facts: &LocalOriginFacts,
    observed: &[DescriptorObservation],
    reachable: impl Fn(Point) -> bool,
) -> Vec<EnvironmentCell> {
    let mut index = HashMap::<(&SemanticExecutionAddress, &SemanticStorageFact), usize>::new();
    let mut cells = Vec::<EnvironmentCell>::new();
    let mut captured_cells = Vec::with_capacity(facts.closures.len());
    for (descriptor, site) in facts.closures.iter().enumerate() {
        let mut members = Vec::new();
        if !reachable(site.at) {
            captured_cells.push(members);
            continue;
        }
        for cell in &site.construction.cells {
            let position = *index.entry((&cell.owner, &cell.storage)).or_insert_with(|| {
                let position = cells.len();
                cells.push(EnvironmentCell { cell: cell.clone(),
                    descriptors: Vec::new(), publications: Vec::new(), pending_uses: Vec::new(),
                    placement: CellPlacement::Local });
                position
            });
            cells[position].descriptors.push(descriptor);
            members.push(position);
        }
        captured_cells.push(members);
    }
    for (observation, use_site) in observed.iter().enumerate() {
        let published = match use_site.demand {
            DescriptorDemand::Publication { .. } | DescriptorDemand::Store { external: true, .. } => true,
            DescriptorDemand::Pass { .. } | DescriptorDemand::Embed { .. }
                | DescriptorDemand::Store { external: false, .. } => false,
            DescriptorDemand::Invocation { .. } | DescriptorDemand::ScopedYield { .. } => continue,
        };
        for &descriptor in &use_site.constructions {
            for &cell in &captured_cells[descriptor] {
                let uses = if published { &mut cells[cell].publications } else { &mut cells[cell].pending_uses };
                if uses.last() != Some(&observation) {
                    uses.push(observation);
                }
            }
        }
    }
    for cell in &mut cells {
        cell.placement = if cell.cell.owner != facts.root {
            CellPlacement::Inherited
        } else if !cell.publications.is_empty() {
            CellPlacement::Promote
        } else if !cell.pending_uses.is_empty() {
            CellPlacement::NeedsEscapeProof
        } else {
            CellPlacement::Local
        };
    }
    cells
}

#[derive(Default)]
struct DescriptorFacts {
    origins: HashMap<OriginKey, Origin>,
    points: BTreeMap<Point, BTreeMap<Origin, Option<Origin>>>,
    local: BTreeMap<Point, Vec<Issuance>>,
    unknown_storages: HashSet<Origin>,
    unresolved: HashSet<Origin>,
}

impl DescriptorFacts {
    fn origin(&mut self, key: OriginKey) -> Origin {
        let id = Origin(self.origins.len());
        *self.origins.entry(key).or_insert(id)
    }

    fn storage(&mut self, storage: &SemanticStorageFact) -> Origin {
        let origin = self.origin(OriginKey::Slot(storage.clone()));
        self.unknown_storages.insert(origin);
        origin
    }

    fn value(&mut self, producer: usize, projection: usize) -> Origin {
        self.origin(OriginKey::Value { occurrence: producer, output: projection })
    }

    fn replace(&mut self, point: Point, destination: Origin, source: Option<Origin>) {
        let assignments = self.points.entry(point).or_default();
        match assignments.entry(destination) {
            std::collections::btree_map::Entry::Vacant(row) => { row.insert(source); }
            // Simultaneous ambiguous replacement needs actual place
            // ownership/authority, not arbitrary last-write guessing.
            std::collections::btree_map::Entry::Occupied(mut row) => { row.insert(None); }
        }
    }
}

fn direct_callable_slot(root: &PlaceRoot) -> Option<&SemanticStorageFact> {
    match root {
        PlaceRoot::Storage(row) => Some(row),
        _ => None,
    }
}

/// Select descriptor providers before argument evaluation or at actual
/// transfers, rather than using every lexical construction of the same
/// signature. Even an exact lexical provider is not an escape verdict:
/// captures must be resolved in that invocation's actual activation.
pub(super) fn observe_descriptors(facts: &LocalOriginFacts) -> Vec<DescriptorObservation> {
    let mut table = DescriptorFacts::default();
    let mut known_values = HashSet::new();
    let mut demands = Vec::new();

    for (index, closure) in facts.closures.iter().enumerate() {
        let origin = match closure.construction.site {
            SemanticClosureSite::LocalFunction { block, item } =>
                table.storage(&SemanticStorageFact::Local(SemanticLocalSlot::Item { block, item, slot: 0 })),
            SemanticClosureSite::Literal { occurrence } => {
                known_values.insert((occurrence, 0));
                table.value(occurrence, 0)
            }
        };
        table.replace(closure.at, origin, None);
        table.local.entry(closure.at).or_default().push(Issuance { origin, loan: Loan(index) });
    }

    let mut returned = Vec::new();
    for (invocation, call) in facts.calls.iter().enumerate() {
        let super::SemanticFlowPoint::Execute(super::SemanticNode::Expression(occurrence)) =
            call.invocation.execution else { continue; };
        for (output, ty) in call.invocation.call.signature.outputs.iter().enumerate() {
            if !matches!(ty, SemanticType::Callable { .. }) {
                continue;
            }
            known_values.insert((occurrence, output));
            let origin = table.value(occurrence, output);
            let loan = Loan(facts.closures.len() + returned.len());
            table.replace(call.point, origin, None);
            table.local.entry(call.point).or_default().push(Issuance { origin, loan });
            returned.push(ReturnedDescriptor { invocation, output });
        }
    }

    for row in &facts.value_sources {
        if !matches!(row.ty, SemanticType::Callable { .. }) {
            continue;
        }
        known_values.insert((row.occurrence, 0));
        let named_source = match &row.source {
            ValueSource::Named(root) => direct_callable_slot(root),
            ValueSource::Place(place) if place.steps.is_empty() => direct_callable_slot(&place.root),
            _ => None,
        }.map(|storage| table.storage(storage));
        let source = facts.descriptor_subplaces.reads.get(&row.occurrence)
            .map(|origin| table.origin(origin.clone())).or(named_source);
        let destination = table.value(row.occurrence, 0);
        table.replace(facts.points[&row.point], destination, source);
    }

    let mut join_successors = HashMap::<_, Vec<_>>::new();
    for row in &facts.value_joins {
        join_successors.entry((row.producer, row.projection)).or_default()
            .push((row.occurrence, row.output));
    }
    let mut queue = std::collections::VecDeque::from_iter(known_values.iter().copied());
    while let Some(from) = queue.pop_front() {
        for &to in join_successors.get(&from).into_iter().flatten() {
            if known_values.insert(to) { queue.push_back(to); }
        }
    }
    let mut edge_values = HashMap::<_, BTreeMap<_, _>>::new();
    for row in &facts.value_joins {
        if !known_values.contains(&(row.occurrence, row.output)) {
            continue;
        }
        let destination = table.value(row.occurrence, row.output);
        let source = table.value(row.producer, row.projection);
        if !known_values.contains(&(row.producer, row.projection)) {
            table.unresolved.insert(source);
        }
        edge_values.entry(row.edge).or_default().insert(destination, source);
    }
    for origin in &facts.descriptor_subplaces.unresolved {
        let slot = table.origin(origin.clone());
        table.unresolved.insert(slot);
    }
    for (timing, target, source) in &facts.descriptor_subplaces.transfers {
        let destination = table.origin(target.clone());
        let source = match source {
            OriginKey::Slot(storage) => table.storage(storage),
            key @ OriginKey::Value { occurrence, output } => {
                let id = table.origin(key.clone());
                if !known_values.contains(&(*occurrence, *output)) {
                    table.unresolved.insert(id);
                }
                id
            }
            key @ OriginKey::Subplace(_) => table.origin(key.clone()),
        };
        match timing {
            Timing::Point(point) => table.replace(facts.points[point], destination, Some(source)),
            Timing::Edge(index) => {
                edge_values.entry(*index).or_default().insert(destination, source);
            }
        }
    }
    let callable_bindings = facts.bindings.iter()
        .filter(|row| matches!(row.ty, SemanticType::Callable { .. }))
        .map(|row| &row.storage).collect::<HashSet<_>>();
    let calls = facts.calls.iter().map(|call| (call.point, call)).collect::<HashMap<_, _>>();
    for (index, row) in facts.transfers.iter().enumerate() {
        let known = known_values.contains(&(row.producer, row.projection));
        let (destination, demand) = match &row.target {
            TransferTarget::Binding(storage) if callable_bindings.contains(storage) => {
                let escape = matches!(storage, SemanticStorageFact::Module(_))
                    .then_some(DescriptorDemand::Store { transport: index, external: true });
                (Some(table.storage(storage)), escape)
            }
            TransferTarget::Assignment { destination, .. }
                if matches!(destination.ty, SemanticType::Callable { .. }) =>
            {
                let storage = direct_callable_slot(&destination.root);
                let slot = storage.filter(|_| destination.steps.is_empty()).map(|storage| table.storage(storage));
                let escape = match storage {
                    Some(SemanticStorageFact::Local(_)) => None,
                    Some(SemanticStorageFact::Module(_)) => Some(true),
                    _ => Some(false),
                }.map(|external| DescriptorDemand::Store { transport: index, external });
                (slot, escape)
            }
            TransferTarget::Argument { position, .. } if calls.get(&row.commit)
                .and_then(|call| call.invocation.call.signature.inputs.get(*position))
                .is_some_and(|ty| matches!(ty, SemanticType::Callable { .. })) =>
                (None, Some(DescriptorDemand::Pass { transport: index })),
            TransferTarget::Published { .. } if known && row.commit == facts.completion =>
                (None, Some(DescriptorDemand::Publication { transport: index })),
            TransferTarget::Published { .. } if known =>
                (None, Some(DescriptorDemand::ScopedYield { transport: index })),
            TransferTarget::Aggregate { .. } if known =>
                (None, Some(DescriptorDemand::Embed { transport: index })),
            _ => continue,
        };
        let source = table.value(row.producer, row.projection);
        if !known {
            table.unresolved.insert(source);
        }
        if let Some(destination) = destination {
            table.replace(row.commit, destination, Some(source));
        }
        if let Some(demand) = demand {
            demands.push((demand, row.commit, source));
        }
    }

    for (index, call) in facts.calls.iter().enumerate() {
        let selection = facts.points[&call.invocation.selection];
        let origin = match &call.invocation.call.target {
            SemanticInvocationTarget::Local(slot) => table.storage(&SemanticStorageFact::Local(*slot)),
            SemanticInvocationTarget::Capture { slot } => table.storage(&SemanticStorageFact::Capture { slot: *slot }),
            SemanticInvocationTarget::Field { .. } | SemanticInvocationTarget::Indirect => {
                if let Some(place) = facts.descriptor_subplaces.invocations.get(&index) {
                    let origin = table.origin(place.clone());
                    demands.push((DescriptorDemand::Invocation { index }, selection, origin));
                    continue;
                }
                let id = table.value(
                    match call.invocation.selection {
                        super::SemanticFlowPoint::SelectInvocation { occurrence } => occurrence,
                        _ => continue,
                    }, usize::MAX,
                );
                table.unresolved.insert(id);
                id
            }
            _ => continue,
        };
        demands.push((DescriptorDemand::Invocation { index }, selection, origin));
    }

    if demands.is_empty() {
        return Vec::new();
    }

    let formal_index = table.origins.iter().filter_map(|(key, &origin)| match key {
        OriginKey::Slot(SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position })) =>
            Some((*position, origin)),
        _ => None,
    }).collect::<BTreeMap<_, _>>();
    let formal_base = facts.closures.len() + returned.len();
    let formals = formal_index.iter().enumerate()
        .map(|(index, (&position, &origin))| (position, Issuance { origin, loan: Loan(formal_base + index) }))
        .collect::<Vec<_>>();
    let unresolved = Loan(formal_base + formals.len());
    for (_, formal) in &formals {
        table.unknown_storages.remove(&formal.origin);
    }
    table.unknown_storages.extend(table.unresolved);
    let graph = Graph {
        points: facts.graph.points, origins: table.origins.len(), entry: facts.graph.entry,
        impossible: facts.graph.impossible.clone(),
        incoming_loans: table.unknown_storages.into_iter().map(|origin|
            Issuance { origin, loan: unresolved })
            .chain(formals.iter().map(|(_, row)| Issuance { origin: row.origin, loan: row.loan })).collect(),
        uses: demands.iter().map(|(_, point, origin)| (*point, *origin)).collect(),
        edges: facts.graph.edges.iter().enumerate().map(|(index, edge)| {
            let local = table.local.get(&edge.from);
            let mut issues = local.into_iter().flatten().map(|issue|
                Issuance { origin: issue.origin, loan: issue.loan }).collect::<Vec<_>>();
            let mut assignments = table.points.get(&edge.from).into_iter().flat_map(|row| row.iter())
                .map(|(&destination, &source)| {
                    if source.is_none() && !issues.iter().any(|row| row.origin == destination) {
                        issues.push(Issuance { origin: destination, loan: unresolved });
                    }
                    Assignment { destination, sources: source.into_iter().collect() }
                }).collect::<Vec<_>>();
            assignments.extend(edge_values.get(&index).into_iter().flatten().map(|(&destination, &source)|
                Assignment { destination, sources: vec![source] }));
            Edge { from: edge.from, to: edge.to, assignments, issues }
        }).collect(),
    };
    let mut analysis = Origins::new(&graph);
    demands.into_iter().filter_map(|(demand, point, origin)| {
        if !analysis.is_reachable(point) { return None; }
        let candidates = analysis.candidate_loans(point, origin).collect::<Vec<_>>();
        let mut constructions = Vec::new();
        let mut invocation_outputs = Vec::new();
        let mut formal_providers = Vec::new();
        let mut includes_unresolved = false;
        for loan in candidates {
            if analysis.resolve_live(Candidate { point, origin, loan }) != OriginVerdict::ReachesPoint {
                continue;
            }
            if loan == unresolved {
                includes_unresolved = true;
            } else if loan.0 < facts.closures.len() {
                constructions.push(loan.0);
            } else if loan.0 < formal_base {
                invocation_outputs.push(returned[loan.0 - facts.closures.len()]);
            } else {
                formal_providers.push(formals[loan.0 - formal_base].0);
            }
        }
        includes_unresolved |= constructions.is_empty() || !invocation_outputs.is_empty() || !formal_providers.is_empty();
        Some(DescriptorObservation { demand, point, constructions, invocation_outputs, formal_providers, includes_unresolved })
    }).collect()
}
