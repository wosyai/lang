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
