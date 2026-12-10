//! Typed projection of validated local allocation obligations for the
//! emitter. No AST inspection, source-span lookup, analyzer fallback,
//! or authored release replay belongs here.
use super::ownership_analysis::{self, AnchoredRelease, BodyDerivation, OpenReleaseSchedule, OwnershipDerivation, ResourcePort};
use super::ownership_resources::{PendingRoute, Placement, ScalarPlacement};
use super::ownership_specialization::Context;
use super::{PreparedScalarProject, SemanticFlowEdge, SemanticFlowPoint};
use std::collections::{BTreeSet, HashMap};

/// An authoritative physical placement proposed for a typed receiver.
/// Selectors address the prepared graph, not a lexical variable spelling.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum LocalPlacement {
    Value,
    Owned(SemanticFlowEdge),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct LocalStoragePlan {
    pub(super) receiver: ResourcePort,
    pub(super) placement: LocalPlacement,
}

/// Keep each proven schedule and its precise control partition. Order
/// between independent resources is not re-derived by this projection.
pub(super) struct LocalEmissionPlan<'p> {
    prepared: &'p PreparedScalarProject,
    context: Context,
    storage: Vec<LocalStoragePlan>,
    releases: HashMap<(SemanticFlowPoint, SemanticFlowPoint), Vec<AnchoredRelease>>,
}

pub(super) struct BoundLocalEmission<'a, 'p> {
    plan: &'a LocalEmissionPlan<'p>,
}

impl<'p> LocalEmissionPlan<'p> {
    /// Never consume a structurally similar point from a different
    /// Prepare snapshot. Cross-revision reuse needs real re-anchoring.
    pub(super) fn bind<'a>(
        &'a self,
        prepared: &'p PreparedScalarProject,
        context: &Context,
    ) -> Result<BoundLocalEmission<'a, 'p>, OpenReleaseSchedule> {
        if std::ptr::eq(self.prepared, prepared) && &self.context == context {
            Ok(BoundLocalEmission { plan: self })
        } else {
            Err(OpenReleaseSchedule::MissingAnchor)
        }
    }
}

impl BoundLocalEmission<'_, '_> {
    pub(super) fn storage(&self) -> &[LocalStoragePlan] {
        &self.plan.storage
    }

    pub(super) fn releases_on(&self, edge: SemanticFlowEdge) -> impl Iterator<Item = &AnchoredRelease> {
        self.plan.releases.get(&(edge.from, edge.to)).into_iter().flatten()
            .filter(move |row| row.edge == edge)
    }
}

impl<'p> OwnershipDerivation<'p> {
    /// Plan only the local automatic route. Formal/result transfers,
    /// promoted cells, custom fields and regional releases have their
    /// own typed route and are not implicitly accepted or discarded.
    pub(super) fn local_emission_plan(
        &self,
        context: &Context,
        input: &[LocalStoragePlan],
    ) -> Result<LocalEmissionPlan<'p>, OpenReleaseSchedule> {
        let Some(BodyDerivation::Observed { local, observed, scalar_placements, .. }) = self.bodies.get(context)
            else { return Err(OpenReleaseSchedule::MissingAnchor); };
        let ports = local.resource_ports();
        let open = || OpenReleaseSchedule::Route(PendingRoute::UnknownPlacement);
        let mut edges = HashMap::<_, Vec<_>>::new();
        for (index, row) in local.graph.edges.iter().enumerate() {
            if local.graph.impossible.contains(&index) { continue; }
            let edge = SemanticFlowEdge { from: local.point_anchors[row.from.0],
                to: local.point_anchors[row.to.0], guard: local.edge_guards[index] };
            edges.entry((edge.from, edge.to)).or_default().push((edge.guard, index));
        }
        let mut by_install = HashMap::with_capacity(ports.bindings.len());
        for (index, port) in ports.bindings.iter().enumerate() {
            let ResourcePort::Binding { installed, receiver, .. } = port else { return Err(open()); };
            if by_install.insert((*installed, *receiver), index).is_some() {
                return Err(OpenReleaseSchedule::NoBranchPartition);
            }
        }
        let mut seen = BTreeSet::new();
        let mut selected = BTreeSet::new();
        let mut storage = Vec::with_capacity(input.len());
        for request in input {
            let ResourcePort::Binding { installed, receiver, .. } = &request.receiver else { return Err(open()); };
            let &receiver = by_install.get(&(*installed, *receiver)).ok_or_else(open)?;
            let port = ports.bindings.get(receiver).ok_or_else(open)?;
            if port != &request.receiver || !seen.insert(receiver) { return Err(open()); }
            let site = local.bindings.get(receiver).ok_or_else(open)?;
            match request.placement {
                LocalPlacement::Value if scalar_placements.get(receiver) == Some(&ScalarPlacement::ValueOnly) => {},
                LocalPlacement::Value => return Err(open()),
                LocalPlacement::Owned(edge) => {
                    if site.allocator.is_some() { return Err(open()); }
                    let mut matches = edges.get(&(edge.from, edge.to)).into_iter().flatten()
                        .filter_map(|&(guard, index)| (guard == edge.guard).then_some(index));
                    let materialization = matches.next().ok_or_else(open)?;
                    if matches.next().is_some() { return Err(OpenReleaseSchedule::NoBranchPartition); }
                    selected.insert(Placement { receiver, materialization });
                }
            }
            storage.push(request.clone());
        }
        let mut releases = HashMap::<_, Vec<_>>::new();
        for schedule in ownership_analysis::local_release_schedules(local, observed, selected).into_values() {
            for row in schedule? {
                releases.entry((row.edge.from, row.edge.to)).or_default().push(row);
            }
        }
        Ok(LocalEmissionPlan { prepared: self.prepared, context: context.clone(), storage, releases })
    }
}
