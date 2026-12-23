//! Refine a candidate loan conflict only through the prepared place,
//! exact predecessor witnesses and actual captured index values. Unknown
//! ancestry is not a claim of disjointness or admission.

use super::ownership_flow::{reaching_grants, IncomingSource, LocalOriginFacts, OriginKey};
use super::ownership_origins::{Candidate, Loan, Origin, OriginVerdict, Origins, Point};
use super::ownership_prepare::{self, IndexComparison, IndexRelation, PlaceRelation, PlaceRoot, PreparedPlace};
use super::{ScalarReferenceMutability, SemanticFlowPoint, SemanticNode, SemanticType};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

/// Possible checked operand origins accompanying an existing loan on
/// the same control-flow path. Absence of a witness in this list does
/// not establish null, validity or completeness of caller provenance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CheckedCooccurrence {
    pub(super) operand: Origin,
    pub(super) accompanying: Vec<Loan>,
    pub(super) grants: Vec<Loan>,
    /// A concrete through-reference witness, not a verdict about other
    /// overlapping loans (including children of this loan).
    pub(super) direct_authority: Option<Loan>,
    /// An actual child grant can use a retained ancestor without
    /// authorizing access through the original reference.
    pub(super) reborrow_authority: Option<Loan>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PotentialBorrowConflict {
    pub(super) issuer: Loan,
    pub(super) existing: Loan,
    pub(super) carrier: Origin,
    pub(super) location: Point,
    pub(super) overlap: PlaceRelation,
    pub(super) checked: Option<CheckedCooccurrence>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PotentialAccessConflict {
    pub(super) observation: usize,
    pub(super) active: Loan,
    pub(super) carrier: Origin,
    pub(super) overlap: PlaceRelation,
    pub(super) checked: Option<CheckedCooccurrence>,
}

pub(super) struct ObservedConflict {
    pub(super) loan: Loan,
    pub(super) carrier: Origin,
    pub(super) overlap: PlaceRelation,
    pub(super) checked: Option<CheckedCooccurrence>,
}

pub(super) struct Probe<'a> {
    pub(super) point: Point,
    pub(super) place: &'a PreparedPlace,
    pub(super) excludes: Option<Loan>,
    pub(super) needs_exclusive: bool,
}

fn unique_grant_parent(
    facts: &LocalOriginFacts,
    solver: &mut Origins<'_>,
    loan: Loan,
) -> Option<Loan> {
    let site = facts.sites.get(loan.0)?;
    if solver.can_reissue(site.creation) { return None; }
    let PlaceRoot::CheckedReference { value: SemanticNode::Expression(occurrence), .. } = &site.place.root else {
        return None;
    };
    let origin = *facts.keys.get(&OriginKey::Value { occurrence: *occurrence, output: 0 })?;
    let grants = reaching_grants(solver, site.creation, origin);
    let [grant] = grants.as_slice() else { return None; };
    Some(*grant)
}

/// A checked formal owns its entry grant within this activation.
/// This is not permission to certify its backing or any different
/// incoming grant. Deferred invocation outputs, captures from another
/// activation, and unresolved projected inputs still need substitution.
fn formal_entry_grant(facts: &LocalOriginFacts, loan: Loan) -> bool {
    facts.incoming_loans.binary_search_by_key(&loan, |row| row.loan).ok()
        .is_some_and(|index| match &facts.incoming_loans[index].source {
            IncomingSource::Parameter { .. } => true,
            IncomingSource::ProjectedParameter(port) => matches!(port.ty, Some(SemanticType::CheckedReference { .. })),
            _ => false,
        })
}

fn descends_from(facts: &LocalOriginFacts, solver: &mut Origins<'_>, mut child: Loan, ancestor: Loan) -> bool {
    let mut seen = BTreeSet::new();
    while seen.insert(child) {
        let Some(parent) = unique_grant_parent(facts, solver, child) else { return false; };
        if parent == ancestor {
            return formal_entry_grant(facts, ancestor)
                || facts.sites.get(ancestor.0).is_some_and(|site| !solver.can_reissue(site.creation));
        }
        child = parent;
    }
    false
}

/// Resolve an acyclic chain of locally issued checked references into
/// the exact typed place it designates. A different activation, opaque
/// call result or non-singleton parent remains unresolved here.
pub(super) fn resolved_loan_place(
    facts: &LocalOriginFacts,
    solver: &mut Origins<'_>,
    mut loan: Loan,
) -> Option<PreparedPlace> {
    let requested = &facts.sites.get(loan.0)?.place;
    if matches!(&requested.root, PlaceRoot::Storage(_)) {
        return Some(requested.clone());
    }
    let mut visited = BTreeSet::new();
    let mut suffixes = Vec::<&PreparedPlace>::new();
    let mut suffix_len = 0;
    while visited.insert(loan) {
        let site = facts.sites.get(loan.0)?;
        match &site.place.root {
            PlaceRoot::Storage(_) => {
                // Borrow all intermediate projections until the ancestry
                // is actually known. Only the requested type survives.
                let mut steps = Vec::with_capacity(site.place.steps.len() + suffix_len);
                steps.extend_from_slice(&site.place.steps);
                for suffix in suffixes.into_iter().rev() {
                    steps.extend_from_slice(&suffix.steps);
                }
                return Some(PreparedPlace {
                    owner: site.place.owner.clone(),
                    root: site.place.root.clone(),
                    steps,
                    ty: requested.ty.clone(),
                });
            }
            PlaceRoot::CheckedReference { .. } => {
                let parent = unique_grant_parent(facts, solver, loan)?;
                suffix_len += site.place.steps.len();
                suffixes.push(&site.place);
                loan = parent;
            }
            _ => return None,
        }
    }
    None
}

/// Compare the actual D-0028 frozen destinations before the first
/// write. Reuse the body's existing origin solver; a checked destination
/// can be reduced only by its available, exact non-reissued local grant.
/// This resolves a place identity, not the backing's lifetime verdict.
pub(super) fn frozen_assignment_concerns(
    facts: &LocalOriginFacts, solver: &mut Origins<'_>,
    mut compare: impl FnMut(IndexComparison<Point>) -> IndexRelation,
) -> Vec<(SemanticFlowPoint, PlaceRelation)> {
    let captured = |node| {
        if !matches!(node, SemanticNode::Expression(_)) { return None; }
        facts.points.get(&SemanticFlowPoint::Leave(node)).map(|&point| (point, node))
    };
    facts.assignment_destinations.iter().filter_map(|&(anchor, ref places)| {
        let &at = facts.points.get(&anchor)?;
        if !solver.is_reachable(at) { return None; }
        let places = places.iter().map(|place| match &place.root {
            PlaceRoot::Storage(_) => Some(Cow::Borrowed(place)),
            PlaceRoot::CheckedReference { value: SemanticNode::Expression(occurrence), .. } => {
                let &origin = facts.keys.get(&OriginKey::Value { occurrence: *occurrence, output: 0 })?;
                let grants = reaching_grants(solver, at, origin);
                let [grant] = grants.as_slice() else { return None; };
                let site = facts.sites.get(grant.0)?;
                if solver.can_reissue(site.creation) { return None; }
                let mut normalized = resolved_loan_place(facts, solver, *grant)?;
                normalized.steps.extend(place.steps.iter().cloned());
                normalized.ty = place.ty.clone();
                Some(Cow::Owned(normalized))
            }
            _ => None,
        }).collect::<Vec<_>>();
        for (right_index, right) in places.iter().enumerate() {
            let Some(right) = right else { continue; };
            for left in places[..right_index].iter().flatten() {
                // Other captured/indirect pairs still require closed
                // paired provenance. Not seeing a same-root pair here
                // does not establish a complete ownership validation.
                if left.owner != right.owner || left.root != right.root { continue; }
                let relation = ownership_prepare::relate_direct_places(left, right, |l, r| {
                    // A projection carried by a normalized borrow can
                    // have been frozen in an older activation. Without an
                    // exact paired receipt, only its static indices count.
                    if matches!(left, Cow::Owned(_)) || matches!(right, Cow::Owned(_)) {
                        return IndexRelation::Unknown;
                    }
                    let (Some(left), Some(right)) = (captured(l), captured(r)) else {
                        return IndexRelation::Unknown;
                    };
                    compare(IndexComparison { at, left, right })
                });
                if relation != PlaceRelation::Disjoint { return Some((anchor, relation)); }
            }
        }
        None
    }).collect()
}

/// Mutability is already part of Prepare's type. Inbound loans with no
/// exact source still conservatively overlap, but a typed shared port
/// cannot independently impose exclusivity on another shared access.
fn loan_mutability(facts: &LocalOriginFacts, loan: Loan) -> Option<ScalarReferenceMutability> {
    if let Some(site) = facts.sites.get(loan.0) {
        return Some(site.mode);
    }
    let offset = loan.0 - facts.sites.len();
    if let Some(result) = facts.call_loans.get(offset) {
        return result.mode;
    }
    let offset = offset.checked_sub(facts.call_loans.len())?;
    let ty = if let Some(&(occurrence, port)) = facts.index_ports.get(offset) {
        // The unresolved index does not identify a grant or a backing.
        // Its exact typed read can still distinguish a shared element.
        let demand = facts.dynamic_references.get(offset)?;
        if port != loan || occurrence != demand.occurrence { return None; }
        &demand.place.ty
    } else {
        let input = facts.incoming_loans.get(offset.checked_sub(facts.index_ports.len())?)?;
        match &input.source {
            IncomingSource::Parameter { ty, .. } | IncomingSource::Module { ty, .. } => ty,
            IncomingSource::Capture(capture) => &capture.ty,
            IncomingSource::ProjectedParameter(port) => port.ty.as_ref()?,
        }
    };
    match ty {
        SemanticType::CheckedReference { mutability, .. } => Some(*mutability),
        _ => None,
    }
}

pub(super) fn refine_conflicts(
    facts: &LocalOriginFacts,
    solver: &mut Origins<'_>,
    probe: Probe<'_>,
    direct_read: Option<Loan>,
    compare_indexes: &mut impl FnMut(IndexComparison<Point>) -> IndexRelation,
) -> Vec<ObservedConflict> {
    let mut candidates = BTreeMap::<Loan, Vec<Origin>>::new();
    for (loan, origin) in solver.candidates_at(probe.point) {
        if Some(loan) != probe.excludes
            && (probe.needs_exclusive || loan_mutability(facts, loan) != Some(ScalarReferenceMutability::Shared))
        {
            candidates.entry(loan).or_default().push(origin);
        }
    }
    let checked = match &probe.place.root {
        PlaceRoot::CheckedReference { value: SemanticNode::Expression(occurrence), .. } =>
            facts.keys.get(&OriginKey::Value { occurrence: *occurrence, output: 0 }).copied(),
        _ => None,
    };
    let operand_candidates = checked.map(|operand| solver.candidate_loans(probe.point, operand).collect::<Vec<_>>());
    let mut resolved = BTreeMap::new();
    candidates.into_iter().filter_map(|(loan, mut origins)| {
        let mut overlap = facts.sites.get(loan.0).map_or(PlaceRelation::Unknown, |site| {
            // A producer occurrence in a loop may denote a previous
            // iteration's frozen index. A fact at the current access
            // cannot substitute for that older value.
            let reissued = solver.can_reissue(site.creation) || solver.can_reissue(probe.point);
            ownership_prepare::relate_direct_places(probe.place, &site.place, |left, right|
                if reissued { IndexRelation::Unknown } else { compare_indexes(IndexComparison {
                    at: probe.point, left: (probe.point, left), right: (site.creation, right),
                }) })
        });
        if overlap == PlaceRelation::Disjoint {
            return None;
        }
        if let Some(operand) = checked {
            if let (Some(grant), [carrier], Some(active)) = (direct_read, origins.as_slice(), facts.sites.get(loan.0)) {
                let site = &facts.sites[grant.0];
                if !solver.can_reissue(probe.point) && !solver.can_reissue(site.creation)
                    && !solver.can_reissue(active.creation)
                    && matches!(active.place.root, PlaceRoot::Storage(super::SemanticStorageFact::Local(super::SemanticLocalSlot::Item { .. })))
                    && active.place.steps.is_empty() && matches!(active.place.ty, SemanticType::Primitive(_))
                {
                    // The exact grant designates this slot. A different
                    // direct slot cannot interfere, even if its loan is live.
                    let relation = ownership_prepare::relate_direct_places(&site.place, &active.place, |_, _| IndexRelation::Unknown);
                    if relation == PlaceRelation::Disjoint { return None; }
                    if loan == grant && *carrier == operand && !probe.needs_exclusive && relation == PlaceRelation::Equal {
                        return Some(ObservedConflict { loan, carrier: operand, overlap: relation,
                            checked: Some(CheckedCooccurrence { operand, accompanying: vec![grant], grants: vec![grant],
                                direct_authority: Some(grant), reborrow_authority: None }) });
                    }
                }
            }
            // One candidate can be carried by several aliases. Keep each
            // witness through joint refinement, avoiding independent
            // branch-union inference when checking authority later.
            origins.retain(|&source|
                solver.resolve(Candidate { point: probe.point, origin: source, loan }) == OriginVerdict::ReachesPoint
            );
            if origins.is_empty() {
                return None;
            }
            let accompanying = operand_candidates.as_deref().unwrap_or_default().iter().copied().filter(|&candidate|
                origins.iter().any(|&source| solver.reaches_together(probe.point, (source, loan), (operand, candidate)))
            ).collect::<Vec<_>>();
            let grants = accompanying.iter().copied().filter(|&candidate|
                origins.iter().any(|&source| solver.reaches_with_grant(probe.point, (source, loan), (operand, candidate)))
            ).collect::<Vec<_>>();
            if overlap == PlaceRelation::Unknown && !grants.is_empty() {
                let mut resolve = |candidate| resolved.entry(candidate)
                    .or_insert_with(|| resolved_loan_place(facts, solver, candidate)).clone();
                if let Some(active) = resolve(loan) {
                    let relations = grants.iter().map(|&candidate| {
                        let Some(mut place) = resolve(candidate) else { return PlaceRelation::Unknown; };
                        place.steps.extend(probe.place.steps.iter().cloned());
                        place.ty = probe.place.ty.clone();
                        // The original indices were frozen at distinct
                        // events. Structural constants are still usable;
                        // no point-local symbolic value is substituted.
                        ownership_prepare::relate_direct_places(&place, &active, |_, _| IndexRelation::Unknown)
                    }).collect::<Vec<_>>();
                    if relations.iter().all(|&row| row == relations[0]) {
                        overlap = relations[0];
                    }
                    if overlap == PlaceRelation::Disjoint {
                        return None;
                    }
                }
            }
            let grants_requested_access = matches!(&probe.place.root,
                PlaceRoot::CheckedReference { ty: SemanticType::CheckedReference { mutability, .. }, .. }
                    if !probe.needs_exclusive || *mutability == ScalarReferenceMutability::Mutable
            );
            let exact_local_grant = facts.sites.get(loan.0).is_some_and(|site|
                !solver.can_reissue(site.creation) || origins.iter().all(|&source|
                    !solver.different_generation(probe.point, source, operand, loan)));
            let direct_authority = (grants == [loan] && grants_requested_access
                && (!probe.needs_exclusive || loan_mutability(facts, loan) == Some(ScalarReferenceMutability::Mutable))
                && (exact_local_grant || formal_entry_grant(facts, loan))).then_some(loan);
            let reborrow_authority = match grants.as_slice() {
                [grant] if *grant != loan && grants_requested_access
                    && (!probe.needs_exclusive || loan_mutability(facts, *grant) == Some(ScalarReferenceMutability::Mutable))
                    && descends_from(facts, solver, *grant, loan) => Some(*grant),
                _ => None,
            };
            return Some(ObservedConflict { loan, carrier: origins[0], overlap,
                checked: Some(CheckedCooccurrence { operand, accompanying, grants, direct_authority, reborrow_authority }) });
        }
        let carrier = origins.into_iter().find(|&origin|
            solver.resolve(Candidate { point: probe.point, origin, loan }) == OriginVerdict::ReachesPoint
        )?;
        // A surviving reborrow can hide a disjoint local behind its checked
        // root. Trace only that live candidate's exact, acyclic grant chain;
        // never substitute today's index values for the frozen projections.
        if overlap == PlaceRelation::Unknown && matches!(&probe.place.root, PlaceRoot::Storage(_))
            && facts.sites.get(loan.0).is_some_and(|site| matches!(&site.place.root, PlaceRoot::CheckedReference { .. }))
            && resolved_loan_place(facts, solver, loan).is_some_and(|active|
                ownership_prepare::relate_direct_places(probe.place, &active, |_, _| IndexRelation::Unknown)
                    == PlaceRelation::Disjoint)
        {
            return None;
        }
        Some(ObservedConflict { loan, carrier, overlap, checked: None })
    }).collect()

}
