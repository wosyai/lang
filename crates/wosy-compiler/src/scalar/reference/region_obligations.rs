//! Lifetime state for exact allocator-region owners. This lattice intentionally
//! does not infer alias identity from spelling, address equality or struct type.
//! Its inputs are already-resolved region-owner occurrence identities.
use super::{CfgPointId, CfgPointKind, CoreOperationId, ReferenceBindingId,
    ReferenceOrigin, ReferencePlaceId, ReferencePlaceProjection, ReferenceScopeId, ReleaseTarget,
    ResolvedCallTarget, ScalarFieldReference, ScalarReferenceCfg, ScalarStructFieldId};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Debug)]
pub(super) enum Event {
    EnterOwned(ReferenceBindingId),
    EnterBorrowed(ReferenceBindingId),
    Materialize(ReferenceBindingId),
    Use(ReferenceBindingId),
    Retire(ReferenceBindingId),
    Transfer(ReferenceBindingId),
    Reown(ReferenceBindingId, ReferenceBindingId),
    RetireMember,
    OwnerExit(ReferenceBindingId),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Region {
    Owned,
    Borrowed,
    Released,
    Transferred,
    Forwarded(ReferenceBindingId),
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Error {
    LiveOwnerReplaced,
    OutsideOwner,
    ReleasedOrTransferred,
    RetiringBorrowed,
    TransferringBorrowed,
    MissingRetirement,
    RetiringRegionMember,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct RegionPlan {
    pub(super) local_owners: BTreeMap<ReferenceBindingId, ReferenceScopeId>,
    pub(super) borrowed_owners: BTreeMap<ReferenceBindingId, usize>,
    pub(super) owned_formals: BTreeSet<ReferenceBindingId>,
    pub(super) reowned: BTreeMap<ReferenceBindingId, ReferenceBindingId>,
    pub(super) members: BTreeMap<ReferenceBindingId, ReferenceBindingId>,
    pub(super) member_fields: BTreeMap<ReferenceBindingId, Vec<(Vec<ScalarStructFieldId>, ReferenceBindingId)>>,
    pub(super) retire: BTreeMap<CfgPointId, ReferenceBindingId>,
    pub(super) module_retirements: BTreeMap<CfgPointId, ReferenceBindingId>,
    pub(super) module_observations: BTreeMap<CfgPointId, (ReferenceBindingId, Vec<ScalarStructFieldId>)>,
    pub(super) call_receivers: BTreeMap<CfgPointId, BTreeMap<usize, ReferenceBindingId>>,
    pub(super) transfers: BTreeMap<CfgPointId, BTreeSet<ReferenceBindingId>>,
    pub(super) incoming_owners: BTreeMap<CfgPointId, BTreeSet<ReferenceBindingId>>,
    pub(super) deferred_allocator_uses: BTreeSet<ReferenceBindingId>,

}

/// A resolved output may carry the arena itself, a member backed by that
/// arena, or neither. A mere type match cannot establish their relationship.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RegionalOutput {
    pub(super) member_output: usize,
    pub(super) owner_output: usize,
    pub(super) projection: Vec<ScalarStructFieldId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BorrowedRegionOutput {
    pub(super) member_output: usize,
    pub(super) formal: usize,
    pub(super) projection: Vec<ScalarStructFieldId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum UntransferableRegion {
    MissingOwnerOutput(ReferenceBindingId),
    DuplicateOwnerOutput(ReferenceBindingId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct DirectRegionReturn {
    pub(super) terminal: CfgPointId,
    pub(super) owners: Vec<(usize, ReferenceBindingId)>,
    pub(super) members: Vec<RegionalOutput>,
    pub(super) borrowed_members: Vec<BorrowedRegionOutput>,
}

impl RegionPlan {
    pub(super) fn has_facts(&self) -> bool {
        !(self.local_owners.is_empty() && self.borrowed_owners.is_empty()
            && self.members.is_empty() && self.member_fields.is_empty()
            && self.call_receivers.is_empty() && self.retire.is_empty()
            && self.module_retirements.is_empty() && self.module_observations.is_empty())
    }

    pub(super) fn owners_touching_place(&self, place: &ReferencePlaceId) -> BTreeSet<ReferenceBindingId> {
        let mut path = Vec::new();
        for step in &place.projections {
            let ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(field)) = step else { break; };
            path.push(field.clone());
        }
        let mut owners = self.members.get(&place.binding).cloned().into_iter().collect::<BTreeSet<_>>();
        if let Some(fields) = self.member_fields.get(&place.binding) {
            owners.extend(fields.iter().filter_map(|(field, owner)| {
                // Either we read the entire component, or this use touches
                // an inner part of the affected allocation. Independent
                // siblings never acquire the same regional obligation.
                (path.starts_with(field) || field.starts_with(&path)).then(|| owner.clone())
            }));
        }
        owners
    }

    pub(super) fn record_call_receiver(
        &mut self, call: CfgPointId, output: usize, binding: ReferenceBindingId,
    ) {
        let previous = self.call_receivers.entry(call).or_default().insert(output, binding);
        assert!(previous.is_none(), "each resolved call output has one receiver");
    }

    /// Build the output-side proof from the stabilized exact returned binding
    /// receipts. Callers can use the output *positions*, not these callee-local
    /// declaration IDs, to establish their own arena and member places.
    fn original_owner<'a>(&'a self, binding: &'a ReferenceBindingId) -> &'a ReferenceBindingId {
        let mut owner = binding;
        while let Some(previous) = self.reowned.get(owner) {
            owner = previous;
        }
        owner
    }

    pub(super) fn output_relations(
        &self, outputs: &[(usize, ReferenceBindingId)],
    ) -> Result<(Vec<RegionalOutput>, Vec<BorrowedRegionOutput>), UntransferableRegion> {
        let mut owners = BTreeMap::new();
        for (position, binding) in outputs {
            if self.local_owners.contains_key(binding)
                && owners.insert(self.original_owner(binding), *position).is_some()
            {
                return Err(UntransferableRegion::DuplicateOwnerOutput(binding.clone()));
            }
        }
        let mut members = Vec::new();
        let mut borrowed = Vec::new();
        let mut attach = |member_output, owner: &ReferenceBindingId, projection: Vec<ScalarStructFieldId>| {
            if let Some(formal) = self.borrowed_owners.get(owner) {
                borrowed.push(BorrowedRegionOutput { member_output, formal: *formal, projection });
            } else {
                let owner_output = *owners.get(self.original_owner(owner))
                    .ok_or_else(|| UntransferableRegion::MissingOwnerOutput(owner.clone()))?;
                members.push(RegionalOutput { member_output, owner_output, projection });
            }
            Ok::<_, UntransferableRegion>(())
        };
        for (member_output, binding) in outputs {
            if let Some(owner) = self.members.get(binding) {
                attach(*member_output, owner, Vec::new())?;
            }
            if let Some(fields) = self.member_fields.get(binding) {
                for (projection, owner) in fields {
                    attach(*member_output, owner, projection.clone())?;
                }
            }
        }
        Ok((members, borrowed))
    }

    /// Bind transfer to the typed value producer for an authored output,
    /// rather than to a type, spelling, storage address, or source span.
    /// A scope-exit event comes after all ReturnOutput receipts have been
    /// evaluated, so hand-over is checked at the last receipt, not when
    /// the first member or allocator value was read.
    pub(super) fn direct_return_proof(
        &self, cfg: &ScalarReferenceCfg,
    ) -> Result<Option<DirectRegionReturn>, UntransferableRegion> {
        let mut terminal = None;
        let mut outputs = Vec::new();
        for point in &cfg.points {
            let CfgPointKind::ReturnOutput { output, value_point, .. } = point.kind else { continue; };
            terminal = Some(point.id);
            if let Some(binding) = self.direct_value_binding(cfg, value_point) {
                outputs.push((output, binding));
            }
        }
        let Some(terminal) = terminal else { return Ok(None); };
        let (members, borrowed_members) = self.output_relations(&outputs)?;
        let owners = outputs.into_iter()
            .filter(|(_, binding)| self.local_owners.contains_key(binding))
            .collect::<Vec<_>>();
        if owners.is_empty() && members.is_empty() && borrowed_members.is_empty() {
            Ok(None)
        } else {
            Ok(Some(DirectRegionReturn { terminal, owners, members, borrowed_members }))
        }
    }

    fn direct_value_binding(
        &self, cfg: &ScalarReferenceCfg, original: CfgPointId,
    ) -> Option<ReferenceBindingId> {
        let mut value = original;
        loop {
            let point = cfg.points.get(value.0).filter(|point| point.id == value)?;
            value = match &point.kind {
                CfgPointKind::Read { binding } => return Some(binding.clone()),
                CfgPointKind::ProjectedOutputForward { captured } if captured.0 < value.0 => *captured,
                _ => return None,
            };
        }
    }

    /// Closure-free local owner fact assembly. All keys above are resolved
    /// compiler bindings, not source strings; reference projections arrive
    /// with the canonical CFG's resolved origin candidates.
    pub(super) fn events(&self, cfg: &ScalarReferenceCfg) -> BTreeMap<CfgPointId, Vec<Event>> {
        let mut events = BTreeMap::<CfgPointId, Vec<Event>>::new();
        let already_received = self.incoming_owners.values().flatten().collect::<BTreeSet<_>>();
        for point in &cfg.points {
            let row = events.entry(point.id).or_default();
            if let Some(owners) = self.incoming_owners.get(&point.id) {
                row.extend(owners.iter().cloned().map(Event::EnterOwned));
            }
            match &point.kind {
                CfgPointKind::Entry => {
                    row.extend(self.borrowed_owners.keys().cloned().map(Event::EnterBorrowed));
                    row.extend(self.owned_formals.iter().cloned().map(Event::EnterOwned));
                }
                CfgPointKind::Bind { binding } => {
                    if let Some(original) = self.reowned.get(binding) {
                        row.push(Event::Reown(original.clone(), binding.clone()));
                    } else if self.local_owners.contains_key(binding) && !already_received.contains(binding) {
                        row.push(Event::EnterOwned(binding.clone()));
                    }
                    if let Some(owner) = self.members.get(binding) {
                        row.push(Event::Materialize(owner.clone()));
                    }
                    if let Some(fields) = self.member_fields.get(binding) {
                        row.extend(fields.iter().map(|(_, owner)| Event::Materialize(owner.clone())));
                    }
                }
                CfgPointKind::ScopeExit => {
                    row.extend(self.local_owners.iter().filter_map(|(owner, scope)| {
                        (*scope == point.scope).then(|| Event::OwnerExit(owner.clone()))
                    }));
                }
                CfgPointKind::Read { binding } => {
                    if let Some(owner) = self.members.get(binding) {
                        row.push(Event::Use(owner.clone()));
                    }
                    if let Some(fields) = self.member_fields.get(binding) {
                        row.extend(fields.iter().map(|(_, owner)| Event::Use(owner.clone())));
                    }
                    if let Some(origins) = &point.possible_origins {
                        for origin in origins {
                            let place = match &cfg.facts[origin.0] {
                                ReferenceOrigin::Fresh { loan, .. } | ReferenceOrigin::ModuleStorage { loan }
                                | ReferenceOrigin::BorrowedFrom { loan, .. } => Some(&loan.origin_place),
                                _ => None,
                            };
                            if let Some(place) = place {
                                row.extend(self.owners_touching_place(place).into_iter().map(Event::Use));
                            }
                        }
                    }
                }
                CfgPointKind::Assign { target, .. } if !target.projections.is_empty() => {
                    row.extend(self.owners_touching_place(target).into_iter().map(Event::Use));
                }
                CfgPointKind::Borrow { place, .. }
                | CfgPointKind::Move { place, .. }
                | CfgPointKind::DeferredMove { place, .. } => {
                    row.extend(self.owners_touching_place(place).into_iter().map(Event::Use));
                }
                CfgPointKind::ReadPlace { candidates, .. } => {
                    let owners = candidates.iter().flat_map(|candidate| self.owners_touching_place(candidate))
                        .collect::<BTreeSet<_>>();
                    row.extend(owners.into_iter().map(Event::Use));
                }
                CfgPointKind::Release { target: ReleaseTarget::Checked { candidates, .. } }
                    if candidates.iter().any(|candidate| !self.owners_touching_place(&candidate.place).is_empty()) =>
                {
                    row.push(Event::RetireMember);
                }
                _ => {}
            }
            if let Some(owner) = self.retire.get(&point.id).filter(|owner| self.local_owners.contains_key(*owner)) {
                row.push(Event::Retire(owner.clone()));
            }
            if let Some(owners) = self.transfers.get(&point.id) {
                row.extend(owners.iter().cloned().map(Event::Transfer));
            }
        }
        events.retain(|_, row| !row.is_empty());
        events
    }
}

type State = BTreeMap<ReferenceBindingId, Region>;

fn current_owner<'a>(state: &'a State, binding: &'a ReferenceBindingId) -> &'a ReferenceBindingId {
    let mut current = binding;
    while let Some(Region::Forwarded(next)) = state.get(current) {
        current = next;
    }
    current
}

fn apply(state: &mut State, event: &Event) -> Result<(), Error> {
    match event {
        Event::EnterOwned(owner) | Event::EnterBorrowed(owner) => {
            if matches!(state.get(owner), Some(Region::Owned | Region::Borrowed | Region::Forwarded(_))) {
                return Err(Error::LiveOwnerReplaced);
            }
            state.insert(owner.clone(), if matches!(event, Event::EnterOwned(_)) {
                Region::Owned
            } else {
                Region::Borrowed
            });
        }
        Event::Materialize(owner) | Event::Use(owner) => match state.get(current_owner(state, owner)) {
            Some(Region::Owned | Region::Borrowed) => {}
            Some(Region::Released | Region::Transferred) => return Err(Error::ReleasedOrTransferred),
            Some(Region::Forwarded(_)) => unreachable!("resolved region owner cannot forward"),
            None => return Err(Error::OutsideOwner),
        },
        Event::Reown(source, destination) => {
            if matches!(state.get(destination), Some(Region::Owned | Region::Borrowed | Region::Forwarded(_))) {
                return Err(Error::LiveOwnerReplaced);
            }
            match state.get(source) {
                Some(Region::Owned) => {
                    state.insert(source.clone(), Region::Forwarded(destination.clone()));
                    state.insert(destination.clone(), Region::Owned);
                }
                Some(Region::Borrowed) => return Err(Error::TransferringBorrowed),
                Some(Region::Released | Region::Transferred | Region::Forwarded(_)) => return Err(Error::ReleasedOrTransferred),
                None => return Err(Error::OutsideOwner),
            }
        },
        Event::Retire(owner) | Event::Transfer(owner) => {
            let retiring = matches!(event, Event::Retire(_));
            match state.get(owner) {
                Some(Region::Owned) => {
                    state.insert(owner.clone(), if retiring { Region::Released } else { Region::Transferred });
                }
                Some(Region::Borrowed) => return Err(if retiring { Error::RetiringBorrowed } else { Error::TransferringBorrowed }),
                Some(Region::Released | Region::Transferred | Region::Forwarded(_)) => return Err(Error::ReleasedOrTransferred),
                None => return Err(Error::OutsideOwner),
            }
        }
        Event::RetireMember => return Err(Error::RetiringRegionMember),
        Event::OwnerExit(owner) => {
            // An older place can leave scope while its exact allocation still
            // survives through the new owner. Derived places keep the link.
            if !matches!(state.get(owner), Some(Region::Forwarded(_))) {
                match state.remove(owner) {
                    Some(Region::Owned) => return Err(Error::MissingRetirement),
                    Some(Region::Released | Region::Transferred | Region::Borrowed) => {}
                    Some(Region::Forwarded(_)) => unreachable!("forwarding link was preserved"),
                    None => return Err(Error::OutsideOwner),
                }
            }
        },
    }
    Ok(())
}

/// Keep complete owner states at joins, not the union of individual status
/// bits: a transferred owner and a locally retired owner can be legal on
/// different paths. Re-entering a loop-owned instance starts a new epoch only
/// after the previous instance has been discharged.
pub(super) fn analyze(
    cfg: &ScalarReferenceCfg,
    events: &BTreeMap<CfgPointId, Vec<Event>>,
) -> BTreeSet<(CfgPointId, Error)> {
    analyze_control(cfg.points.first().map(|point| point.id), events, |point| {
        let node = cfg.points.get(point.0).filter(|node| node.id == point)
            .expect("region event graph uses the canonical control-flow points");
        let terminates = matches!(node.kind, CfgPointKind::Call {
            target: ResolvedCallTarget::Core(CoreOperationId::SystemPanic), .. });
        if terminates { &[] } else { node.successors.as_slice() }
    })
}

pub(super) fn analyze_control<'a>(
    entry: Option<CfgPointId>,
    events: &BTreeMap<CfgPointId, Vec<Event>>,
    successors: impl Fn(CfgPointId) -> &'a [CfgPointId],
) -> BTreeSet<(CfgPointId, Error)> {
    let Some(entry) = entry else { return BTreeSet::new(); };
    let mut visited = BTreeMap::<CfgPointId, BTreeSet<State>>::new();
    let mut errors = BTreeSet::new();
    let mut work = VecDeque::from([(entry, State::new())]);
    while let Some((point, mut state)) = work.pop_front() {
        if !visited.entry(point).or_default().insert(state.clone()) {
            continue;
        }
        let mut failed = false;
        for event in events.get(&point).into_iter().flatten() {
            if let Err(error) = apply(&mut state, event) {
                errors.insert((point, error));
                failed = true;
                break;
            }
        }
        if !failed {
            work.extend(successors(point).iter().map(|successor| (*successor, state.clone())));
        }
    }
    errors
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar::ReferenceBindingKind;
    use wosy_syntax::{ByteSpan, SourceIdentity};

    fn owner(offset: u32) -> ReferenceBindingId {
        ReferenceBindingId {
            source: SourceIdentity::new("p".into(), "pkg".into(), "main.w".into(), "r".into()),
            function_span: ByteSpan::new(0, 40),
            declaration_span: ByteSpan::new(offset, offset + 1),
            block_span: ByteSpan::new(1, 39),
            kind: ReferenceBindingKind::Declared,
        }
    }

    #[test]
    fn another_owner_stays_live_and_the_released_owner_cannot_be_used_or_retired() {
        let (a, b) = (owner(5), owner(8));
        let mut state = State::new();
        apply(&mut state, &Event::EnterOwned(a.clone())).unwrap();
        apply(&mut state, &Event::EnterOwned(b.clone())).unwrap();
        apply(&mut state, &Event::Materialize(a.clone())).unwrap();
        apply(&mut state, &Event::Materialize(b.clone())).unwrap();
        apply(&mut state, &Event::Retire(a.clone())).unwrap();
        assert_eq!(apply(&mut state, &Event::Use(a.clone())), Err(Error::ReleasedOrTransferred));
        assert_eq!(apply(&mut state, &Event::Retire(a.clone())), Err(Error::ReleasedOrTransferred));
        apply(&mut state, &Event::Use(b.clone())).unwrap();
        apply(&mut state, &Event::Transfer(b.clone())).unwrap();
        apply(&mut state, &Event::OwnerExit(a)).unwrap();
        apply(&mut state, &Event::OwnerExit(b)).unwrap();
    }

    #[test]
    fn forwarding_a_caller_region_does_not_retire_or_transfer_its_ownership() {
        let a = owner(5);
        let mut state = State::new();
        apply(&mut state, &Event::EnterBorrowed(a.clone())).unwrap();
        apply(&mut state, &Event::Materialize(a.clone())).unwrap();
        assert_eq!(apply(&mut state, &Event::Retire(a.clone())), Err(Error::RetiringBorrowed));
        assert_eq!(apply(&mut state, &Event::Transfer(a.clone())), Err(Error::TransferringBorrowed));
        apply(&mut state, &Event::OwnerExit(a)).unwrap();
    }
    #[test]
    fn a_returned_member_transfers_only_with_its_own_arena_output() {
        let (a, b, member) = (owner(4), owner(6), owner(12));
        let mut plan = RegionPlan::default();
        plan.local_owners.insert(a.clone(), ReferenceScopeId(1));
        plan.local_owners.insert(b.clone(), ReferenceScopeId(1));
        plan.members.insert(member.clone(), a.clone());
        assert_eq!(
            plan.output_relations(&[(0, b), (1, member.clone())]),
            Err(UntransferableRegion::MissingOwnerOutput(a.clone())),
        );
        assert_eq!(
            plan.output_relations(&[(0, a.clone()), (1, member)]),
            Ok((vec![RegionalOutput { member_output: 1, owner_output: 0, projection: Vec::new() }], Vec::new())),
        );
    }

}
