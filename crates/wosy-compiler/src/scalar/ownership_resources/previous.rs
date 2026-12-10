//! Lifetime of one selected whole local backing when an ordinary
//! assignment discards its previous value. This never derives the
//! replacement's storage and never emits a release itself.

use super::*;
use super::super::ownership_flow::ResourceProvenance;
use super::super::ownership_transport::OldValueDiscard;

fn proven_independent_target(facts: &LocalOriginFacts, trace: &ResourceProvenance, source: &Path) -> bool {
    !trace.incomplete && trace.external.is_empty() && !trace.roots.is_empty()
        && trace.roots.iter().all(|loan| {
            if let Some(projected) = trace.projected_roots.get(loan) {
                return projected.storage_root().is_some() && !projected.overlaps(source);
            }
            trace.exact_binding_roots.get(loan).and_then(|&index| facts.bindings.get(index))
                .is_some_and(|binding| !Path::stored(&binding.storage).overlaps(source))
        })
}

pub(in crate::scalar) fn discarded_previous(
    input: &mut ReleaseInputs<'_>,
    placement: Placement,
    discard: &OldValueDiscard,
) -> Result<LocalReleaseRoute, PendingRoute> {
    let facts = input.facts;
    let observed = input.observed;
    let site = facts.bindings.get(placement.receiver).ok_or(PendingRoute::UnknownHolder)?;
    let end = site.lexical_exit.ok_or(PendingRoute::UnknownHolder)?;
    let policy = match site.allocator.as_ref().map(|row| &row.protocol) {
        None => ReleasePolicy::Individual,
        Some(row) if row.free.is_some() && row.free_all.is_some() => ReleasePolicy::IndividualAndRegion,
        Some(row) if row.free.is_some() => ReleasePolicy::Individual,
        Some(_) => return Err(PendingRoute::UnresolvedRelease),
    };
    if !matches!(site.storage, SemanticStorageFact::Local(_))
        || discard.source != Path::stored(&site.storage)
        || !facts.old_value_discards.contains(discard)
    {
        return Err(PendingRoute::UnknownPlacement);
    }
    let materialized = facts.graph.edges.get(placement.materialization).ok_or(PendingRoute::UnknownPlacement)?;
    if site.success_edge.map_or(materialized.from != site.install, |index| index != placement.materialization)
        || facts.graph.impossible.contains(&placement.materialization)
        || !input.solver.is_reachable(materialized.from)
    {
        return Err(PendingRoute::UnknownPlacement);
    }

    let matches_storage = |root: &PlaceRoot| matches!(root, PlaceRoot::Storage(held) if held == &site.storage);
    if observed.moved_storage.iter().any(|row| matches_storage(&row.place.root))
        || facts.places.iter().any(|row| {
            let at = facts.points[&row.point];
            input.solver.is_reachable(at) && (row.intent == AccessIntent::ExposeRawAddress
                || matches_storage(&row.place.root) && row.intent == AccessIntent::Write
                    && (at != discard.overwritten || !row.place.steps.is_empty()))
        })
        || observed.resources.iter().any(|(event, trace)| input.solver.is_reachable(event.point)
            && match event.intent {
                ResourceIntent::AllocateRaw { .. } => false,
                ResourceIntent::ReleaseChecked { .. } | ResourceIntent::Invalidate { .. } =>
                    trace.as_ref().is_none_or(|trace| !proven_independent_target(facts, trace, &discard.source)),
                _ => true,
            })
        || observed.environment_cells.iter().any(|cell| cell.cell.owner == facts.root && cell.cell.storage == site.storage)
    {
        return Err(PendingRoute::UnresolvedTransport);
    }
    let family = input.loan_family(facts.sites.iter()
        .filter(|borrow| matches_storage(&borrow.place.root)).map(|site| site.loan));
    if observed.call_ports.outputs.values().flatten().any(|loan| family.contains(loan))
        || observed.call_ports.projected_outputs(facts).flat_map(|(_, loans)| loans).any(|loan| family.contains(loan))
        || observed.call_ports.arguments.iter().flat_map(|ports| ports.values().flatten()).any(|loan| family.contains(loan))
        || observed.call_ports.projected_arguments(facts).flat_map(|(_, loans)| loans).any(|loan| family.contains(loan))
        || observed.escaping_captures().flat_map(|capture| &capture.possible_loans).any(|loan| family.contains(loan))
    {
        return Err(PendingRoute::Escape);
    }

    let owner = Holder(0);
    let saved = Holder(1);
    let mut overlay = BTreeMap::from([(placement.materialization, vec![Effect::Materialize(owner)])]);
    for (edge, row) in facts.graph.edges.iter().enumerate() {
        if facts.graph.impossible.contains(&edge) || !input.solver.is_reachable(row.from) { continue; }
        if row.from == discard.previous {
            overlay.entry(edge).or_default().push(Effect::ProjectMove { from: owner, to: saved });
        }
        if row.from == discard.discarded {
            overlay.entry(edge).or_default().push(Effect::EndScope(saved));
        }
        if row.to == end {
            overlay.entry(edge).or_default().push(Effect::EndScope(owner));
        }
    }
    let obligations = validate_anchored(input.topology, State::Unmaterialized, policy,
        &[facts.completion], &overlay);
    if !obligations.release.iter().any(|action| action.holder == saved) {
        return Err(PendingRoute::UnresolvedRelease);
    }
    for action in &obligations.release {
        let successor = facts.graph.edges[action.edge].to;
        let active = input.solver.candidates_at(successor).filter(|(loan, _)| family.contains(loan)).collect::<Vec<_>>();
        if active.into_iter().any(|(loan, origin)| input.solver.reaches_via(action.edge, origin, loan)) {
            return Err(PendingRoute::DependentLoan);
        }
    }
    let terminal_states = facts.terminal.and_then(|point| obligations.at.get(&point)).cloned().unwrap_or_default();
    Ok(LocalReleaseRoute { holders: BTreeSet::from([0, 1]), published: None, returned_addresses: Vec::new(), returned_alias_outputs: Vec::new(), returned_allocator_version: None, argument: None, obligations, terminal_states })
}
