//! Fixed lexical backing allowed to have an address inside this activation,
//! without acquiring an allocator-owned resource or inventing a release.
use super::*;

pub(in crate::scalar) fn supports_type(ty: &SemanticType) -> bool {
    matches!(ty, SemanticType::Primitive(_)) || super::super::ownership_prepare::fixed_scalar_array(ty)
}

pub(in crate::scalar) struct FrameStorageInputs<'a> {
    facts: &'a LocalOriginFacts,
    reborrows: ReborrowIndex,
    observable_loans: BTreeSet<Loan>,
    issued: HashMap<&'a SemanticStorageFact, Vec<Loan>>,
    captured: std::collections::HashSet<&'a SemanticStorageFact>,
    owner_mutations: BTreeSet<usize>,
    opaque_storage_effect: bool,
}

impl<'a> FrameStorageInputs<'a> {
    pub(in crate::scalar) fn new(facts: &'a LocalOriginFacts, observed: &'a BodyObservations) -> Self {
        let observable_loans = observed.call_ports.outputs.values().flatten()
            .chain(observed.call_ports.projected_outputs(facts).flat_map(|(_, loans)| loans))
            .chain(observed.call_ports.arguments.iter().flat_map(|positions| positions.values().flatten()))
            .chain(observed.call_ports.projected_arguments(facts).flat_map(|(_, loans)| loans))
            .chain(observed.captured_call_values.iter().flat_map(|row| &row.possible_loans))
            .chain(observed.escaping_captures().flat_map(|row| &row.possible_loans))
            .copied().collect();
        let mut issued = HashMap::<_, Vec<_>>::new();
        for site in &facts.sites {
            if let PlaceRoot::Storage(storage) = &site.place.root {
                issued.entry(storage).or_default().push(site.loan);
            }
        }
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
            || !observed.unresolved_transfers.is_empty() && {
                // Only actual checked-address issuance into a local
                // binding is accounted for by the loan family instead
                // of an unresolved ownership transfer. Call/return or
                // unknown origins are still not a placement proof.
                let borrows = facts.sites.iter().filter_map(|site| match facts.point_anchors[site.creation.0] {
                    SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal)) => Some(ordinal),
                    _ => None,
                }).collect::<std::collections::HashSet<_>>();
                observed.unresolved_transfers.iter().any(|&index| {
                    let transfer = &facts.transfers[index];
                    !(transfer.projection == 0 && borrows.contains(&transfer.producer)
                        && matches!(&transfer.target, TransferTarget::Binding(SemanticStorageFact::Local(_))))
                })
            }
            || facts.transfers.iter().any(|row| reachable[row.commit.0] && matches!(&row.target,
                TransferTarget::Binding(storage) if !matches!(storage, SemanticStorageFact::Local(_))));
        Self { facts, reborrows: ReborrowIndex::new(&observed.reborrow_grants),
            observable_loans, issued, captured, owner_mutations, opaque_storage_effect }
    }

    pub(in crate::scalar) fn permits(&self, index: usize) -> bool {
        let Some(site) = self.facts.bindings.get(index) else { return false; };
        if self.opaque_storage_effect || self.owner_mutations.contains(&index) || self.captured.contains(&site.storage)
            || site.allocator.is_some() || site.success_edge.is_some() || site.lexical_exit.is_none()
            || !site.initializes_value || !matches!(site.storage, SemanticStorageFact::Local(_))
            || !supports_type(&site.ty)
        {
            return false;
        }
        let family = self.reborrows.family(self.issued.get(&site.storage).into_iter().flatten().copied());
        family.is_disjoint(&self.observable_loans)
    }
}
