//! Ownership's snapshot-local derivation. Prepare receipts retain the
//! canonical values actually read even when a selected body is incomplete.
//! This artifact is intentionally not a Build acceptance certificate.

use super::ownership_closures::{observe_descriptors, DescriptorDemand};
use super::ownership_flow::{self, BodyObservations, LocalOriginFacts, LoweringError, ProjectedReturnDemand};
use super::ownership_prepare::IndexRelation;
use super::ownership_specialization::Context;
use super::ownership_summaries::{self, SummarySource};
use super::{PreparedScalarProject, SemanticFlowPoint, SemanticNode, SemanticReads};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub(super) enum BodyDerivation {
    Observed {
        reads: SemanticReads,
        local: LocalOriginFacts,
        observed: BodyObservations,
    },
    Open {
        reads: SemanticReads,
        missing: LoweringError,
    },
}

pub(super) struct OwnershipDerivation {
    pub(super) bodies: BTreeMap<Context, BodyDerivation>,
    pub(super) returns: BTreeMap<(Context, usize), BTreeSet<SummarySource>>,
}

/// Derive ownership only for the authoritative selected contexts. An
/// unresolved imported target does not make this query manufacture a
/// specialization or scan arbitrary function bodies of the same shape.
pub(super) fn derive(
    prepared: &PreparedScalarProject,
    selected: impl IntoIterator<Item = Context>,
    mut compare_indexes: impl FnMut(&Context, SemanticFlowPoint, SemanticNode, SemanticNode) -> IndexRelation,
) -> OwnershipDerivation {
    let selected = selected.into_iter().collect::<BTreeSet<_>>();
    let mut pending = selected.clone();
    let mut projected = BTreeMap::<Context, Vec<ProjectedReturnDemand>>::new();
    let mut lowered = BTreeMap::new();
    while let Some(context) = pending.pop_first() {
        let mut session = prepared.semantic_queries();
        let local = ownership_flow::lower_origins_with_demand(
            &mut session, &context.scope, context.instance.as_ref(),
            projected.get(&context).map(Vec::as_slice).unwrap_or_default(),
        );
        if let Ok(local) = &local {
            let descriptors = observe_descriptors(local);
            for port in &local.projected_call_outputs {
                let descriptor = descriptors.iter().find(|row| matches!(row.demand,
                    DescriptorDemand::Invocation { index } if index == port.invocation));
                let (targets, _) = ownership_summaries::invocation_targets(
                    local, &context, port.invocation, descriptor,
                );
                for target in targets.into_iter().filter(|target| selected.contains(target)) {
                    let demand = ProjectedReturnDemand { output: port.output, suffix: port.suffix.clone() };
                    let needed = projected.entry(target.clone()).or_default();
                    if !needed.contains(&demand) {
                        needed.push(demand);
                        pending.insert(target);
                    }
                }
            }
        }
        lowered.insert(context, (session.finish(), local));
    }
    let mut bodies = BTreeMap::new();
    for (context, (reads, local)) in lowered {
        let result = match local {
            Ok(local) => {
                let points = local.points.iter().map(|(anchor, point)| (*point, *anchor)).collect::<HashMap<_, _>>();
                let observed = ownership_flow::observe_body(&local, |point, left, right|
                    points.get(&point).map_or(IndexRelation::Unknown, |&anchor|
                        compare_indexes(&context, anchor, left, right)));
                BodyDerivation::Observed { reads, local, observed }
            }
            Err(missing) => BodyDerivation::Open { reads, missing },
        };
        bodies.insert(context, result);
    }
    let available = bodies.iter().filter_map(|(context, result)| match result {
        BodyDerivation::Observed { local, observed, .. } => Some((context.clone(), (local, observed))),
        BodyDerivation::Open { .. } => None,
    }).collect();
    let returns = ownership_summaries::summarize_calls(&available);
    OwnershipDerivation { bodies, returns }
}
