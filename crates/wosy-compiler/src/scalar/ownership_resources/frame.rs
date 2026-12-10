//! Fixed lexical backing allowed to have an address inside this activation,
//! without acquiring an allocator-owned resource or inventing a release.
use super::*;

pub(in crate::scalar) fn supports_type(ty: &SemanticType) -> bool {
    matches!(ty, SemanticType::Primitive(_)) || super::super::ownership_prepare::fixed_scalar_array(ty)
}

struct FrameStorageInputs<'a> {
    facts: &'a LocalOriginFacts,
    observable_backing: std::collections::HashSet<&'a SemanticStorageFact>,
    captured: std::collections::HashSet<&'a SemanticStorageFact>,
    owner_mutations: BTreeSet<usize>,
    may_reach_unknown_transfer: Vec<bool>,
    opaque_storage_effect: bool,
}

impl<'a> FrameStorageInputs<'a> {
    fn new(facts: &'a LocalOriginFacts, observed: &'a BodyObservations) -> Self {
        let observed_ports = observed.call_ports.outputs.values().flatten()
            .chain(observed.call_ports.projected_outputs(facts).flat_map(|(_, loans)| loans))
            .chain(observed.call_ports.arguments.iter().flat_map(|positions| positions.values().flatten()))
            .chain(observed.call_ports.projected_arguments(facts).flat_map(|(_, loans)| loans))
            .chain(observed.captured_call_values.iter().flat_map(|row| &row.possible_loans))
            .chain(observed.escaping_captures().flat_map(|row| &row.possible_loans))
            .copied();
        // A slot can have observable identity exactly when an issued
        // loan is an ancestor of a port observed outside the slot. Walk
        // backwards once for the body, not forwards for every receiver.
        let observable = observed_ancestors(&observed.reborrow_grants, observed_ports);
        let observable_backing = facts.sites.iter().filter_map(|site| {
            let PlaceRoot::Storage(storage) = &site.place.root else { return None; };
            observable.contains(&site.loan).then_some(storage)
        }).collect();
        let topology = facts.topology();
        let reachable = topology.reachable_points();
        let captured = facts.closures.iter().filter(|row| reachable[row.at.0])
            .flat_map(|row| &row.construction.cells).filter(|cell| cell.owner == facts.root)
            .map(|cell| &cell.storage).collect();
        let mut owner_mutations = BTreeSet::new();
        let mut unresolved_mutation = false;
        for (operation, source) in &observed.resources {
            if !reachable[operation.point.0] { continue; }
            match operation.intent {
                ResourceIntent::AllocateRaw { .. } => {}
                ResourceIntent::ReleaseChecked { .. } | ResourceIntent::Invalidate { .. } => {
                    if let Some(source) = source.as_ref().filter(|source|
                        !source.incomplete && source.external.is_empty() && !source.roots.is_empty()
                            && source.roots.iter().all(|loan| source.exact_binding_roots.contains_key(loan)))
                    {
                        owner_mutations.extend(source.exact_binding_roots.values().copied());
                    } else {
                        unresolved_mutation = true;
                        break;
                    }
                }
                _ => { unresolved_mutation = true; break; }
            }
        }
        let opaque_storage_effect = unresolved_mutation
            || facts.places.iter().any(|row| reachable[facts.points[&row.point].0]
                && (row.intent == AccessIntent::ExposeRawAddress
                    || row.intent == AccessIntent::Write
                        && !matches!(row.place.ty, SemanticType::Primitive(_))
                        && !matches!(row.place.root, PlaceRoot::Storage(SemanticStorageFact::Local(_)))))
            || facts.transfers.iter().any(|row| reachable[row.commit.0] && matches!(&row.target,
                TransferTarget::Binding(storage) if !matches!(storage, SemanticStorageFact::Local(_))));
        // A transfer can carry this backing only after the exact slot
        // is installed. One reverse traversal checks this for all slots,
        // including earlier textual transfers reachable through a loop.
        let may_reach_unknown_transfer = if observed.unresolved_transfers.is_empty() {
            Vec::new()
        } else {
            // Storing an actual checked-address result in a local slot
            // is accounted for by the loan family above.
            let borrows = facts.sites.iter().filter_map(|site| match facts.point_anchors[site.creation.0] {
                SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal)) => Some(ordinal),
                _ => None,
            }).collect::<std::collections::HashSet<_>>();
            let unknown = observed.unresolved_transfers.iter().filter_map(|&index| {
                let transfer = &facts.transfers[index];
                let local_borrow = transfer.projection == 0 && borrows.contains(&transfer.producer)
                    && matches!(&transfer.target, TransferTarget::Binding(SemanticStorageFact::Local(_)));
                (!local_borrow).then_some(transfer.commit)
            }).collect::<Vec<_>>();
            if unknown.is_empty() { Vec::new() }
            else { Topology::predecessors_of_any(topology.incoming(), unknown, &[]) }
        };
        Self { facts, observable_backing, captured, owner_mutations, may_reach_unknown_transfer, opaque_storage_effect }
    }

    fn permits(&self, index: usize) -> bool {
        let Some(site) = self.facts.bindings.get(index) else { return false; };
        if self.opaque_storage_effect || self.may_reach_unknown_transfer.get(site.install.0) == Some(&true)
            || self.owner_mutations.contains(&index) || self.captured.contains(&site.storage)
            || site.success_edge.is_some() || site.lexical_exit.is_none()
            || !site.initializes_value || !matches!(site.storage, SemanticStorageFact::Local(_))
            || !supports_type(&site.ty)
        {
            return false;
        }
        !self.observable_backing.contains(&site.storage)
    }
}


#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::scalar) enum NonAllocatingBacking {
    ValueOnly,
    FrameSlot,
}

/// Eligible only for this immutable body observation. A fallible
/// materialization's outcome is not decided by the storage heuristic.
pub(in crate::scalar) fn permits_value(facts: &LocalOriginFacts, observed: &BodyObservations, index: usize) -> bool {
    facts.bindings.get(index).is_some_and(|site| site.success_edge.is_none())
        && observed.scalar_placements.get(index) == Some(&ScalarPlacement::ValueOnly)
}

/// A qualifier attaches callbacks to physical materialization. When the
/// qualified fixed-array layout has an ordinary frame representation, the
/// same confinement proof can choose that slot without allocator calls.
pub(in crate::scalar) fn permits_frame(facts: &LocalOriginFacts, observed: &BodyObservations, index: usize) -> bool {
    facts.bindings.get(index).is_some_and(|site|
        site.allocator.is_none() || super::super::ownership_prepare::fixed_scalar_array(&site.ty))
        && computes_frame_slot(facts, observed, index)
}

pub(in crate::scalar) fn preferred(facts: &LocalOriginFacts, observed: &BodyObservations, index: usize)
    -> Option<NonAllocatingBacking>
{
    if permits_value(facts, observed, index) { Some(NonAllocatingBacking::ValueOnly) }
    else if permits_frame(facts, observed, index) { Some(NonAllocatingBacking::FrameSlot) }
    else { None }
}

fn computes_frame_slot(facts: &LocalOriginFacts, observed: &BodyObservations, index: usize) -> bool {
    observed.frame_slots.get_or_init(|| {
        let input = FrameStorageInputs::new(facts, observed);
        (0..facts.bindings.len()).map(|index| input.permits(index)).collect()
    }).get(index).copied().unwrap_or(false)
}

pub(super) fn observed_ancestors(
    grants: &BTreeMap<Loan, Vec<Loan>>,
    ports: impl IntoIterator<Item = Loan>,
) -> std::collections::HashSet<Loan> {
    let mut observed = std::collections::HashSet::new();
    let mut pending = Vec::new();
    for port in ports {
        if observed.insert(port) { pending.push(port); }
    }
    while let Some(child) = pending.pop() {
        for &parent in grants.get(&child).into_iter().flatten() {
            if observed.insert(parent) { pending.push(parent); }
        }
    }
    observed
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unknown_transfer_predecessors_use_execution_order_including_loop_backedges() {
        let (entry, before, installed, after, later) = (Point(0), Point(1), Point(2), Point(3), Point(4));
        let forward = [(entry, before), (before, installed), (installed, after), (after, later)];
        let topology = Topology::from_edges(5, entry, forward.into_iter());
        let first = Topology::predecessors_of_any(topology.incoming(), vec![before], &[]);
        assert!(!first[installed.0], "a transfer on a strictly earlier prefix cannot carry this backing");
        let after = Topology::predecessors_of_any(topology.incoming(), vec![before, later], &[]);
        assert!(after[installed.0], "a later unknown transfer remains open");
        let with_loop = forward.into_iter().chain([(later, before)]);
        let topology = Topology::from_edges(5, entry, with_loop);
        let repeated = Topology::predecessors_of_any(topology.incoming(), vec![before], &[]);
        assert!(repeated[installed.0], "a textual earlier occurrence may execute after installation via a loop");
    }

    #[test]
    fn shared_reborrow_ancestry_is_walked_without_including_sibling_branches() {
        let grants = BTreeMap::from([
            (Loan(2), vec![Loan(0), Loan(1)]),
            (Loan(3), vec![Loan(2)]),
            (Loan(4), vec![Loan(2)]),
            (Loan(5), vec![Loan(3)]),
            (Loan(1), vec![Loan(2)]),
        ]);
        assert_eq!(observed_ancestors(&grants, [Loan(3), Loan(5), Loan(3)]),
            std::collections::HashSet::from([Loan(0), Loan(1), Loan(2), Loan(3), Loan(5)]));
    }
}
