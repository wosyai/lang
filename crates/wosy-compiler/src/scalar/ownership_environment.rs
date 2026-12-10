//! Scope and backing dependencies of a lexical environment. Code provider
//! identity and current capture storage are independent: multiple
//! descriptors can share one cell in one activation, and the same code
//! can carry a different cell in the next activation.

use super::ownership_analysis::{OriginPort, ResourcePort};
use super::ownership_closures::{CellPlacement, DescriptorDemand, EnvironmentCell};
use super::ownership_flow::{BodyObservations, CaptureBoundaryKind, LocalOriginFacts, TransferTarget};
use super::ownership_origins::Loan;
use super::ownership_subplaces::{place_path, Path};
use super::ownership_prepare::{PlaceRoot, PreparedPlace};
use std::collections::BTreeSet;
use super::{SemanticCaptureFact, SemanticFlowPoint, SemanticLocalSlot, SemanticStorageFact, SemanticSymbolId};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum EnvironmentChannel {
    Return { position: usize },
    Argument { selected: SemanticFlowPoint, position: usize },
    Aggregate { occurrence: usize },
    ExternalStore(TransferTarget),
    Unresolved,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct EnvironmentBoundary {
    pub(super) descriptor_at: Vec<SemanticFlowPoint>,
    pub(super) commit: SemanticFlowPoint,
    pub(super) channel: EnvironmentChannel,
    pub(super) alternatives_open: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum CaptureDependency {
    ExternalOrigin(OriginPort),
    LocalBacking { source: OriginPort, allocation: Option<ResourcePort>, place: Path },
    ModuleBacking { source: OriginPort, storage: SemanticSymbolId, place: Path },
    InheritedBacking { source: OriginPort, owner: SemanticCaptureFact, place: PreparedPlace },
    Unresolved,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CapturedBackingAtPublication {
    pub(super) kind: CaptureBoundaryKind,
    pub(super) descriptor_at: SemanticFlowPoint,
    pub(super) published_at: SemanticFlowPoint,
    pub(super) projection: Option<Vec<super::ownership_subplaces::Segment>>,
    pub(super) dependencies: Vec<CaptureDependency>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct LexicalOwnerPlan {
    pub(super) cell: SemanticCaptureFact,
    pub(super) placement: CellPlacement,
    /// This is the logical source; materialization and allocator
    /// lifetime are separate proof obligations.
    pub(super) logical_owner: Option<ResourcePort>,
    pub(super) boundaries: Vec<EnvironmentBoundary>,
    pub(super) reference_dependencies: Vec<CapturedBackingAtPublication>,
}

fn boundary(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
    cell: &EnvironmentCell,
    index: usize,
) -> Option<EnvironmentBoundary> {
    let row = observed.descriptors.get(index)?;
    let index = match row.demand {
        DescriptorDemand::Pass { transport } | DescriptorDemand::Publication { transport }
            | DescriptorDemand::Embed { transport } | DescriptorDemand::Store { transport, .. } => transport,
        _ => return None,
    };
    let transfer = local.transfers.get(index)?;
    let channel = match &transfer.target {
        TransferTarget::Published { output, .. } if transfer.commit == local.completion =>
            EnvironmentChannel::Return { position: *output },
        TransferTarget::Argument { selection, position } => EnvironmentChannel::Argument {
            selected: *local.point_anchors.get(selection.0)?, position: *position,
        },
        TransferTarget::Aggregate { occurrence, .. } => EnvironmentChannel::Aggregate { occurrence: *occurrence },
        storage if matches!(row.demand, DescriptorDemand::Store { external: true, .. }) =>
            EnvironmentChannel::ExternalStore(storage.clone()),
        _ => EnvironmentChannel::Unresolved,
    };
    let descriptor_at = row.constructions.iter().filter(|id| cell.descriptors.contains(id)).filter_map(|&id| {
        local.point_anchors.get(local.closures.get(id)?.at.0).copied()
    }).collect();
    Some(EnvironmentBoundary { descriptor_at, commit: *local.point_anchors.get(row.point.0)?,
        channel, alternatives_open: row.includes_unresolved })
}

pub(super) fn ownership_environments(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
) -> Vec<LexicalOwnerPlan> {
    if observed.environment_cells.is_empty() { return Vec::new(); }
    let ports = local.resource_ports();
    let origins = local.origin_ports();
    let mut by_storage = std::collections::HashMap::<_, Option<usize>>::new();
    for (index, row) in local.bindings.iter().enumerate() {
        by_storage.entry(&row.storage).and_modify(|entry| *entry = None).or_insert(Some(index));
    }
    let backing = |storage: &SemanticStorageFact| match storage {
        SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position }) =>
            ports.formals.get(*position).cloned(),
        _ => {
            let index = by_storage.get(storage).copied().flatten()?;
            ports.bindings.get(index).cloned()
        }
    };
    let dependencies = |reached: &[Loan]| {
        let mut result = Vec::new();
        let mut active = BTreeSet::new();
        let mut completed = BTreeSet::new();
        let mut pending = reached.iter().rev().map(|&loan| (loan, false)).collect::<Vec<_>>();
        while let Some((loan, finished)) = pending.pop() {
            if finished {
                active.remove(&loan);
                completed.insert(loan);
                continue;
            }
            if completed.contains(&loan) { continue; }
            if !active.insert(loan) {
                if !result.contains(&CaptureDependency::Unresolved) {
                    result.push(CaptureDependency::Unresolved);
                }
                continue;
            }
            pending.push((loan, true));
            let item = match origins.get(&loan) {
                Some(origin @ OriginPort::Borrow { .. }) => {
                    let Some(site) = local.sites.get(loan.0) else {
                        result.push(CaptureDependency::Unresolved);
                        continue;
                    };
                    if matches!(site.place.root, PlaceRoot::CheckedReference { .. }) {
                        if let Some(grants) = observed.reborrow_grants.get(&loan).filter(|rows| !rows.is_empty()) {
                            // The captured descriptor owns a copy of the
                            // checked value, not the pointer-returning
                            // expression's storage. Keep all actual
                            // parents and retain cyclic/open ancestry.
                            pending.extend(grants.iter().rev().map(|&grant| (grant, false)));
                            continue;
                        }
                        result.push(CaptureDependency::Unresolved);
                        continue;
                    }
                    match &site.place.root {
                        PlaceRoot::Captured(owner) => CaptureDependency::InheritedBacking {
                            source: origin.clone(), owner: owner.clone(), place: site.place.clone(),
                        },
                        PlaceRoot::Storage(storage @ SemanticStorageFact::Local(_)) =>
                            place_path(&site.place).map_or(CaptureDependency::Unresolved, |place|
                                CaptureDependency::LocalBacking {
                                    source: origin.clone(), allocation: backing(storage), place,
                                }),
                        PlaceRoot::Storage(SemanticStorageFact::Module(storage)) =>
                            place_path(&site.place).map_or(CaptureDependency::Unresolved, |place|
                                CaptureDependency::ModuleBacking {
                                    source: origin.clone(), storage: storage.clone(), place,
                                }),
                        _ => CaptureDependency::Unresolved,
                    }
                }
                Some(OriginPort::DynamicSubplace { .. }) | None => CaptureDependency::Unresolved,
                Some(origin) => CaptureDependency::ExternalOrigin(origin.clone()),
            };
            if !result.contains(&item) { result.push(item); }
        }
        if result.is_empty() {
            // Absence of a reached loan is not a non-null or escape proof.
            result.push(CaptureDependency::Unresolved);
        }
        result
    };
    observed.environment_cells.iter().map(|cell| {
        let logical_owner = if cell.cell.owner == local.root {
            match &cell.cell.storage {
                SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position }) =>
                    Some(ResourcePort::Formal { position: *position }),
                storage => backing(storage),
            }
        } else { None };
        let boundaries = cell.publications.iter().chain(&cell.pending_uses).filter_map(|&index|
            boundary(local, observed, cell, index)).collect();
        let mut reference_dependencies = Vec::new();
        for row in observed.captured_publications.iter().filter(|row| row.source == cell.cell) {
            let Some(site) = local.closures.get(row.descriptor) else { continue; };
            let dependencies = dependencies(&row.possible_loans);
            reference_dependencies.push(CapturedBackingAtPublication {
                kind: row.kind,
                descriptor_at: local.point_anchors[site.at.0],
                published_at: local.point_anchors[row.point.0],
                projection: row.projection.clone(),
                dependencies,
            });
        }
        LexicalOwnerPlan { cell: cell.cell.clone(), placement: cell.placement,
            logical_owner, boundaries, reference_dependencies }
    }).collect()
}

/// Passing a descriptor is not inherently an environment escape. This
/// route certifies just a statically selected, unused by-value formal;
/// transitive retention of used descriptors still needs its own proof.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ConfinedDescriptorPass {
    pub(super) selected: SemanticFlowPoint,
    pub(super) executed: SemanticFlowPoint,
    pub(super) callee: super::ownership_specialization::Context,
    pub(super) formal: usize,
    pub(super) cells: Vec<SemanticCaptureFact>,
}

impl super::ownership_analysis::OwnershipDerivation<'_> {
    pub(super) fn confined_unused_descriptor_argument(
        &self,
        caller: &super::ownership_specialization::Context,
        selected: SemanticFlowPoint,
        position: usize,
    ) -> Option<ConfinedDescriptorPass> {
        use super::ownership_analysis::BodyDerivation;
        use super::ownership_prepare::ValueSource;
        use super::ownership_specialization::Context;
        use super::{SemanticExecutionAddress, SemanticInvocationTarget, SemanticType};
        let BodyDerivation::Observed { local, observed, environments, .. } = self.bodies.get(caller)?
            else { return None; };
        let mut calls = observed.reachable_calls.iter().filter_map(|&index| {
            let inv = &local.calls[index].invocation;
            (inv.selection == selected).then_some(inv)
        });
        let call = calls.next()?;
        if calls.next().is_some() || !matches!(call.call.signature.inputs.get(position),
            Some(SemanticType::Callable { .. }))
            || !call.arguments.iter().any(|(number, _)| *number == position)
        {
            return None;
        }
        let SemanticInvocationTarget::Instance(id) = &call.call.target else { return None; };
        let callee = Context::validated(&SemanticExecutionAddress::Callable(id.template.clone()),
            (id.template.generic_arity != 0).then_some(id)).ok()?;
        let BodyDerivation::Observed { local: target, observed: body, .. } = self.bodies.get(&callee)?
            else { return None; };
        let formal = SemanticLocalSlot::Parameter { position };
        let storage = SemanticStorageFact::Local(formal);
        let places_formal = |root: &PlaceRoot| matches!(root, PlaceRoot::Storage(held) if held == &storage);
        let reachable = target.topology().reachable_points();
        let observed_at = |at: SemanticFlowPoint| target.points.get(&at).is_none_or(|point| reachable[point.0]);
        if target.value_sources.iter().any(|row| {
            let at = SemanticFlowPoint::Execute(super::SemanticNode::Expression(row.occurrence));
            observed_at(at) && match &row.source {
                ValueSource::Named(root) => places_formal(root),
                ValueSource::Place(place) => places_formal(&place.root),
                ValueSource::UnresolvedStorage => true,
                _ => false,
            }
        }) || target.places.iter().any(|row| observed_at(row.point) && places_formal(&row.place.root))
            || target.closures.iter().any(|closure| reachable[closure.at.0] && closure.construction.cells.iter()
                .any(|cell| cell.owner == target.root && cell.storage == storage))
            || body.reachable_calls.iter().any(|&index| matches!(&target.calls[index].invocation.call.target,
                SemanticInvocationTarget::Local(slot) if *slot == formal))
        {
            return None;
        }
        let cells = environments.iter().filter(|plan| plan.cell.owner == local.root
            && plan.boundaries.iter().any(|row|
                row.channel == (EnvironmentChannel::Argument { selected, position })))
            .map(|plan| plan.cell.clone()).collect::<Vec<_>>();
        (!cells.is_empty()).then_some(ConfinedDescriptorPass { selected, executed: call.execution,
            callee, formal: position, cells })
    }
}

pub(super) fn record_confined_descriptor_passes(
    analysis: &mut super::ownership_analysis::OwnershipDerivation<'_>,
) {
    use super::ownership_analysis::BodyDerivation;
    use super::ownership_flow::descriptor_pass_site;
    let mut proved = Vec::new();
    for (context, body) in &analysis.bodies {
        let BodyDerivation::Observed { local, observed, environments, .. } = body else { continue; };
        if environments.is_empty() { continue; }
        let distinct = observed.descriptors.iter().filter_map(|row| descriptor_pass_site(local, row))
            .collect::<std::collections::HashSet<_>>();
        // Preserve deterministic authored point ordering, independent
        // of hash table insertion order and lexical cell count.
        let mut sorted = distinct.into_iter().collect::<Vec<_>>();
        sorted.sort_by_key(|&(selected, position)| (local.points[&selected].0, position));
        let rows = sorted.into_iter().filter_map(|(selected, position)|
            analysis.confined_unused_descriptor_argument(context, selected, position)).collect::<Vec<_>>();
        if !rows.is_empty() { proved.push((context.clone(), rows)); }
    }
    for (context, rows) in proved {
        if let Some(BodyDerivation::Observed { observed, .. }) = analysis.bodies.get_mut(&context) {
            observed.confined_passes = rows;
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct EnvironmentPlacementProof {
    pub(super) cell: SemanticCaptureFact,
    pub(super) placement: CellPlacement,
    pub(super) confined_passes: Vec<ConfinedDescriptorPass>,
}

impl super::ownership_analysis::OwnershipDerivation<'_> {
    /// An otherwise local cell stays in the activation if every
    /// pending transport is an exact proved-unused argument. The proof
    /// leaves every other possibility open and never downgrades an
    /// actually published or inherited cell.
    pub(super) fn refined_environment_placement(
        &self,
        caller: &super::ownership_specialization::Context,
        selected: &SemanticCaptureFact,
    ) -> Option<EnvironmentPlacementProof> {
        use super::ownership_analysis::BodyDerivation;
        let BodyDerivation::Observed { environments, observed, .. } = self.bodies.get(caller)?
            else { return None; };
        let cell = environments.iter().find(|cell| &cell.cell == selected)?;
        Some(refine_cell_placement(cell, observed))
    }
}

pub(super) fn refine_cell_placement(cell: &LexicalOwnerPlan, observed: &BodyObservations) -> EnvironmentPlacementProof {
    let mut proof = EnvironmentPlacementProof { cell: cell.cell.clone(),
        placement: cell.placement, confined_passes: Vec::new() };
    if cell.placement != CellPlacement::NeedsEscapeProof || cell.boundaries.is_empty() {
        return proof;
    }
    let candidates = cell.boundaries.iter().map(|boundary| {
        let EnvironmentChannel::Argument { selected, position } = boundary.channel else { return None; };
        observed.confined_passes.iter().find(|argument|
            argument.selected == selected && argument.formal == position && argument.cells.contains(&cell.cell))
            .cloned()
    }).collect::<Option<Vec<_>>>();
    if let Some(candidates) = candidates {
        proof.placement = CellPlacement::Local;
        proof.confined_passes = candidates;
    }
    proof
}
