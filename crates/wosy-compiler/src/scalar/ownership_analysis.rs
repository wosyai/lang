//! Ownership's snapshot-local derivation. Prepare receipts retain the
//! canonical values actually read even when a selected body is incomplete.
//! This artifact is intentionally not a Build acceptance certificate.

use super::ownership_descriptor_summary::{self, DescriptorPort, Provider};
use super::ownership_contexts::{self, SelectionError, StartupDispatch};
use super::ownership_closures::{observe_descriptors, DescriptorDemand};
use super::ownership_effects::{self, EffectSummaries};
use super::ownership_environment::{self, LexicalOwnerPlan};
use super::ownership_flow::{self, BodyObservations, IncomingSource, LocalOriginFacts, LoweringError,
    ProjectedArgumentDemand, ProjectedReturnDemand, TransferTarget};
use super::ownership_index::{CapturedIndex, IndexResolutions};
use super::ownership_origins::{Candidate, Loan, Origins, WitnessBirth};
use super::ownership_prepare::{IndexComparison, IndexRelation, PlaceRoot, ResourceIntent};
use super::ownership_region_effects::{BorrowedDischargeBoundary, RegionEffectMemo};
use super::ownership_resources::{self, AllocatorVersion, ArgumentDeparture, LocalReleaseRoute, PendingRoute, Placement, RegionInventory, RegionSubject, ReleaseInputs, ScalarPlacement, Violation};
use super::ownership_specialization::Context;
use super::ownership_summaries::{self, PortLens, SummaryReturns, SummarySource};
use super::{PreparedScalarProject, SemanticCaptureFact, SemanticFlowEdge, SemanticFlowGuard, SemanticFlowPoint, SemanticInvocationTarget, SemanticLocalSlot, SemanticNode, SemanticOperandRole, SemanticProjection, SemanticReads, SemanticStorageFact, SemanticType};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

pub(super) enum BodyDerivation {
    Observed {
        reads: SemanticReads,
        local: LocalOriginFacts,
        observed: BodyObservations,
        regions: RegionInventory,
        borrowed_region_returns: Vec<BorrowedRegionReturn>,
        ownership_transfers: Vec<OwnerTransfer>,
        environments: Vec<LexicalOwnerPlan>,
        proof_requests: Vec<ProofRequest>,
        direct_assignment_issues: Vec<(SemanticFlowPoint, StructuralOwnershipProblem)>,
        satisfied_access_authority: Vec<SatisfiedAccessAuthority>,
    },
    Open {
        reads: SemanticReads,
        missing: LoweringError,
    },
}

pub(super) struct OwnershipDerivation<'p> {
    pub(super) prepared: &'p PreparedScalarProject,
    pub(super) region_effects: RegionEffectMemo,
    pub(super) bodies: BTreeMap<Context, BodyDerivation>,
    pub(super) returns: BTreeMap<(Context, usize), BTreeSet<SummarySource>>,
    pub(super) reached_descriptors: BTreeMap<DescriptorPort, BTreeSet<Provider>>,
    pub(super) returned_grants: SummaryReturns,
    pub(super) referent_effects: EffectSummaries,
    pub(super) borrowed_region_calls: BTreeMap<Context, Vec<BoundBorrowedRegionReturn>>,
    pub(super) runtime_evidence: BTreeMap<Context, Vec<RuntimeObservation>>,
    pub(super) projected_returns: BTreeMap<(Context, usize, Vec<super::ownership_subplaces::Segment>), BTreeSet<SummarySource>>,
}

impl OwnershipDerivation<'_> {
    /// A local capture alone is not an escape. Admit it at a field
    /// handoff only if the exact reachable descriptor contexts and
    /// their existing referent effects prove the holder is read-only.
    pub(super) fn confined_readonly_cells(&self, parent: &Context) -> HashSet<SemanticStorageFact> {
        use super::ownership_effects::EffectSource;
        use super::ownership_prepare::AccessIntent;
        use super::ownership_flow::ReferentIntent;
        use super::ScalarReferenceMutability;
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(parent)
            else { return HashSet::new(); };
        let mut proven = HashSet::new();
        for capture in &observed.environment_cells {
            if capture.cell.owner != local.root || observed.environment_cell_may_escape(local, capture) { continue; }
            let mut work = capture.descriptors.iter().filter_map(|&index| {
                let root = &local.closures.get(index)?.construction.invocation_root;
                Context::validated(root, parent.instance.as_ref()).ok()
            }).collect::<Vec<_>>();
            if work.len() != capture.descriptors.len() { continue; }
            let mut seen = BTreeSet::new();
            let mut closed = true;
            while let Some(context) = work.pop() {
                if !seen.insert(context.clone()) { continue; }
                let Some(BodyDerivation::Observed { local: child, observed: active, .. }) = self.bodies.get(&context) else {
                    closed = false;
                    break;
                };
                let Some(effects) = self.referent_effects.bodies.get(&context) else {
                    closed = false;
                    break;
                };
                let root_is_cell = |root: &PlaceRoot| matches!(root, PlaceRoot::Captured(cell) if cell == &capture.cell);
                let live_points = child.topology().reachable_points();
                let reachable = |point| child.points.get(&point).is_some_and(|point| live_points[point.0]);
                let may_reference_cell = |loan: Loan| {
                    if let Some(row) = child.incoming_loans.iter().find(|row| row.loan == loan) {
                        // Formal and module references can alias the
                        // capture at an activation. The local body need
                        // not know which actual reference was supplied.
                        return !matches!(&row.source, IncomingSource::Capture(cell) if cell != &capture.cell);
                    }
                    !child.sites.get(loan.0).is_some_and(|site|
                        matches!(&site.place.root, PlaceRoot::Storage(SemanticStorageFact::Local(_)))
                        && site.loan == loan)
                };
                if child.places.iter().any(|row| reachable(row.point) && root_is_cell(&row.place.root)
                    && !matches!(row.intent, AccessIntent::Observe | AccessIntent::Snapshot
                        | AccessIntent::Borrow(ScalarReferenceMutability::Shared)))
                    || active.moved_storage.iter().any(|row| root_is_cell(&row.place.root))
                    || active.resources.iter().any(|(event, _)|
                        live_points[event.point.0] && !matches!(event.intent, ResourceIntent::AllocateRaw { .. }))
                    || self.referent_effects.opaque_calls.iter().any(|(at, _)| at == &context)
                    || effects.iter().any(|row| !matches!(row.mode, ReferentIntent::Read | ReferentIntent::SharedReborrow)
                        && match row.referent { EffectSource::Captured(loan) => may_reference_cell(loan),
                            EffectSource::Open | EffectSource::Formal { .. } | EffectSource::Module(_) => true })
                    || active.call_ports.outputs.values().flatten().copied().any(may_reference_cell)
                    || active.call_ports.projected_outputs(child).flat_map(|(_, loans)| loans).copied().any(may_reference_cell)
                    || active.escaping_captures().any(|row| row.source == capture.cell
                        || row.possible_loans.iter().copied().any(may_reference_cell))
                {
                    closed = false;
                    break;
                }
                for nested in &active.environment_cells {
                    if nested.cell != capture.cell { continue; }
                    if active.environment_cell_may_escape(child, nested) {
                        closed = false;
                        break;
                    }
                    for &descriptor in &nested.descriptors {
                        let next = child.closures.get(descriptor).and_then(|site|
                            Context::validated(&site.construction.invocation_root, context.instance.as_ref()).ok());
                        if let Some(next) = next { work.push(next); } else { closed = false; break; }
                    }
                }
                if !closed { break; }
            }
            if closed { proven.insert(capture.cell.storage.clone()); }
        }
        proven
    }

    /// Expose missing prepared contexts separately from observations in
    /// successfully lowered bodies. A missing body is not an empty proof
    /// request set; a request is not itself a Build diagnostic.
    pub(super) fn open_bodies(&self)
        -> impl Iterator<Item = (&Context, LoweringError, &SemanticReads)>
    {
        self.bodies.iter().filter_map(|(context, body)| match body {
            BodyDerivation::Open { reads, missing } => Some((context, *missing, reads)),
            BodyDerivation::Observed { .. } => None,
        })
    }

    /// Attach locations only after reselecting this subject in the live
    /// derivation. A potential conflict may have provenance without
    /// establishing any definite violation.
    pub(super) fn conflict_provenance(
        &self, context: &Context, request: ProofRequest,
    ) -> Option<ConflictProvenance> {
        let BodyDerivation::Observed { local, observed, .. } = self.bodies.get(context)?
            else { return None; };
        let subject = conflict_subject(local, observed, request)?;
        self.conflict_subject_provenance(context, &subject)
    }

    fn conflict_subject_provenance(
        &self, context: &Context, subject: &PreparedConflictSubject,
    ) -> Option<ConflictProvenance> {
        let span = |point| self.structural_source_span(context, point);
        let primary = span(subject.at)?;
        let related = match &subject.active {
            OriginPort::Borrow { issued } => span(*issued).filter(|location| location != &primary),
            OriginPort::DynamicSubplace { read_at, .. } => span(*read_at).filter(|location| location != &primary),
            OriginPort::InvocationOutput { executed, .. } => span(*executed).filter(|location| location != &primary),
            OriginPort::Formal { .. } | OriginPort::Capture(_) | OriginPort::Module(_) => None,
        };
        Some(ConflictProvenance { primary, related })
    }

    pub(super) fn outstanding_observations(&self)
        -> impl Iterator<Item = (&Context, ProofRequest, Option<PreparedConflictSubject>)>
    {
        self.bodies.iter().flat_map(|(context, body)| {
            let BodyDerivation::Observed { local, observed, proof_requests, .. } = body
                else { return None; };
            Some(proof_requests.iter().map(move |&request|
                (context, request, conflict_subject(local, observed, request))))
        }).flatten()
    }
}

/// The point-sensitive pass did not discharge this compiler obligation.
/// An unresolved alias is a reason not to qualify Build, not a claim
/// that a concrete execution necessarily exhibits a conflicting access.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum StructuralOwnershipProblem {
    OverlappingLiveLoan,
    UnresolvedDisjointness,
    UseOfMovedPlace,
    AssignmentDestinationsOverlap,
    UnresolvedAssignmentDisjointness,
}

pub(super) struct StructuralOwnershipFinding {
    pub(super) kind: StructuralOwnershipProblem,
    pub(super) issue: SemanticFlowPoint,
    pub(super) primary: Option<super::SourceSpan>,
    pub(super) related: Option<super::SourceSpan>,
}

impl OwnershipDerivation<'_> {
    fn structural_source_span(&self, context: &Context, point: SemanticFlowPoint) -> Option<super::SourceSpan> {
        match self.prepared.semantic_queries().current_flow_source_span(&context.scope, point) {
            super::SemanticLookup::Found(span) => Some(span),
            _ => None,
        }
    }

    /// Expose facts remaining after ownership's own graph/refinement,
    /// not the first conservative scan. A missing anchor remains a
    /// finding; dropping it would incorrectly qualify that activation.
    pub(super) fn structural_findings(&self)
        -> impl Iterator<Item = (&Context, StructuralOwnershipFinding)>
    {
        use super::ownership_prepare::PlaceRelation;
        self.outstanding_observations().filter_map(move |(context, request, subject)| {
            let (kind, issue, primary, related) = match request {
                ProofRequest::BorrowConflict { at, .. } | ProofRequest::AccessConflict { at, .. } => {
                    let overlap = subject.as_ref().map(|row| row.overlap);
                    let kind = match overlap {
                        Some(PlaceRelation::Equal | PlaceRelation::AncestorOverlap) =>
                            StructuralOwnershipProblem::OverlappingLiveLoan,
                        Some(PlaceRelation::Disjoint) => return None,
                        Some(PlaceRelation::Unknown) | None =>
                            StructuralOwnershipProblem::UnresolvedDisjointness,
                    };
                    let location = subject.as_ref().and_then(|subject|
                        self.conflict_subject_provenance(context, subject));
                    let primary = location.as_ref().map(|span| span.primary.clone())
                        .or_else(|| self.structural_source_span(context, at));
                    (kind, at, primary, location.and_then(|span| span.related))
                }
                ProofRequest::MovedUse { at, .. } => {
                    let moved = self.moved_subject(context, request);
                    let kind = match moved.as_ref().map(|row| row.overlap) {
                        Some(PlaceRelation::Equal | PlaceRelation::AncestorOverlap) =>
                            StructuralOwnershipProblem::UseOfMovedPlace,
                        Some(PlaceRelation::Disjoint) => return None,
                        Some(PlaceRelation::Unknown) | None =>
                            StructuralOwnershipProblem::UnresolvedDisjointness,
                    };
                    (kind, at, self.structural_source_span(context, at),
                        moved.and_then(|row| self.structural_source_span(context, row.moved_at)))
                }
                // These have separate semantic authorities/obligations:
                // an index read is not itself a borrow conflict, and a
                // region demand is not itself proof of a missing release.
                _ => return None,
            };
            let related = related.filter(|span| Some(span) != primary.as_ref());
            Some((context, StructuralOwnershipFinding { kind, issue, primary, related }))
        }).chain(self.bodies.iter().filter_map(move |(context, body)| {
            let BodyDerivation::Observed { direct_assignment_issues, .. } = body else { return None; };
            Some(direct_assignment_issues.iter().map(move |&(issue, kind)|
                (context, StructuralOwnershipFinding {
                    kind, issue, primary: self.structural_source_span(context, issue), related: None,
                })))
        }).flatten())
    }
}

/// Compare selectors at the actual D-0028 previous-value point before
/// the first write, using values captured at each selector's completion.
/// This decides direct subplaces of the same storage root only. Indirect
/// destinations still need exact grant/transport substitution; this pass
/// does not turn their absence of a direct proof into permission.
fn direct_assignment_issues(
    local: &LocalOriginFacts,
    mut compare: impl FnMut(IndexComparison<SemanticFlowPoint>) -> IndexRelation,
) -> Vec<(SemanticFlowPoint, StructuralOwnershipProblem)> {
    use super::ownership_prepare::{relate_direct_places, PlaceRelation};
    use StructuralOwnershipProblem as Problem;
    let reachable = local.topology().reachable_points();
    let captured = |node| {
        let completed = SemanticFlowPoint::Leave(node);
        (matches!(node, SemanticNode::Expression(_)) && local.points.contains_key(&completed))
            .then_some((completed, node))
    };
    local.assignment_destinations.iter().filter_map(|(at, places)| {
        let point = local.points.get(at)?;
        if !reachable[point.0] { return None; }
        for (right_index, right) in places.iter().enumerate() {
            for left in &places[..right_index] {
                if !matches!(&left.root, PlaceRoot::Storage(_))
                    || left.owner != right.owner || left.root != right.root
                { continue; }
                let relation = relate_direct_places(left, right, |left, right| {
                    let (Some(left), Some(right)) = (captured(left), captured(right)) else {
                        return IndexRelation::Unknown;
                    };
                    compare(IndexComparison { at: *at, left, right })
                });
                match relation {
                    PlaceRelation::Disjoint => {}
                    PlaceRelation::Equal | PlaceRelation::AncestorOverlap =>
                        return Some((*at, Problem::AssignmentDestinationsOverlap)),
                    PlaceRelation::Unknown => return Some((*at, Problem::UnresolvedAssignmentDisjointness)),
                }
            }
        }
        None
    }).collect()
}

/// A source-facing address, independent of the dense loan/point table
/// used by a particular derivation. Occurrence sites still belong to
/// this Prepare snapshot: persistence must re-anchor them using real
/// occurrence correspondences, not compare transient ordinals as IDs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum OriginPort {
    Borrow { issued: SemanticFlowPoint },
    Formal { position: usize, path: Vec<super::ownership_subplaces::Segment> },
    Capture(SemanticCaptureFact),
    Module(SemanticStorageFact),
    DynamicSubplace { read_at: SemanticFlowPoint, indices: Vec<SemanticNode> },
    InvocationOutput { selected: SemanticFlowPoint, executed: SemanticFlowPoint,
        position: usize, path: Vec<super::ownership_subplaces::Segment> },
}

/// Potential resource subjects anchored to authored Prepare effects.
/// Identity of a materialized allocation is a later proof, not this port.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ResourcePort {
    Binding { installed: SemanticFlowPoint, receiver: usize, storage: SemanticStorageFact },
    Replacement { installed: SemanticFlowPoint, previous: SemanticFlowPoint, storage: SemanticStorageFact },
    Formal { position: usize },
    ReturnedBacking { executed: SemanticFlowPoint, output: usize },
    PreviousBacking { snapshot: SemanticFlowPoint, storage: SemanticStorageFact },
    Field { constructed: SemanticFlowPoint, field: SemanticProjection },
    Explicit { executed: SemanticFlowPoint, intent: ResourceIntent },
}

pub(super) struct ResourcePorts {
    by_install: std::sync::OnceLock<HashMap<(SemanticFlowPoint, usize), Option<usize>>>,
    pub(super) bindings: Vec<ResourcePort>,
    pub(super) formals: Vec<ResourcePort>,
    pub(super) fields: Vec<ResourcePort>,
    pub(super) explicit: Vec<ResourcePort>,
}

impl ResourcePorts {
    pub(super) fn binding_index(&self, receipt: &ResourcePort) -> Result<usize, OpenReleaseSchedule> {
        use OpenReleaseSchedule::{MissingAnchor, NoBranchPartition};
        let ResourcePort::Binding { installed, receiver, .. } = receipt else { return Err(MissingAnchor); };
        let by_install = self.by_install.get_or_init(|| {
            let mut rows = HashMap::with_capacity(self.bindings.len());
            for (index, port) in self.bindings.iter().enumerate() {
                if let ResourcePort::Binding { installed, receiver, .. } = port {
                    rows.entry((*installed, *receiver)).and_modify(|row| *row = None).or_insert(Some(index));
                }
            }
            rows
        });
        let index = by_install.get(&(*installed, *receiver)).ok_or(MissingAnchor)?
            .ok_or(NoBranchPartition)?;
        (self.bindings.get(index) == Some(receipt)).then_some(index).ok_or(MissingAnchor)
    }

    fn holder(&self, index: usize) -> Option<&ResourcePort> {
        self.bindings.get(index).or_else(|| self.formals.get(index.checked_sub(self.bindings.len())?))
    }
}

/// Requests for further evidence, not Build diagnostics. Each points
/// back to an actual local operation; unknown provenance never means
/// "there is no obligation" or "definitely invalid".
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ProofRequest {
    BorrowConflict { at: SemanticFlowPoint, candidate: usize },
    AccessConflict { at: SemanticFlowPoint, candidate: usize },
    MovedUse { at: SemanticFlowPoint, candidate: usize },
    UnknownTransfer { at: SemanticFlowPoint, transport: usize },
    IndexedRead(SemanticFlowPoint),
    IndexedWrite(SemanticFlowPoint),
    RegionLifetime(AllocatorVersion),
    RegionReleaseSelection(SemanticFlowPoint),
    RegionMemberSelection(SemanticFlowPoint),
    CapturedEnvironment { at: SemanticFlowPoint, descriptor_use: usize },
}

/// A diagnostic/symbolic query for this actual conflict only. It does
/// not assert that all structural witnesses are feasible, nor that one
/// impossible witness clears the whole conflict.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PreparedConflictWitness {
    pub(super) start: SemanticFlowPoint,
    pub(super) trace: Vec<SemanticFlowEdge>,
    pub(super) active: OriginPort,
    pub(super) through: Option<OriginPort>,
}

/// What an outstanding conflict is about, addressed in Prepare rather
/// than by the per-run candidate number. Multiple causal witnesses may
/// share this subject; it is not by itself a certificate or cache key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PreparedConflictSubject {
    pub(super) at: SemanticFlowPoint,
    pub(super) active: OriginPort,
    pub(super) operation: ConflictOperation,
    pub(super) overlap: super::ownership_prepare::PlaceRelation,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ConflictProvenance {
    pub(super) primary: super::SourceSpan,
    pub(super) related: Option<super::SourceSpan>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ConflictOperation {
    Borrow { issuing: OriginPort },
    Access {
        intent: super::ownership_prepare::AccessIntent,
        place: super::ownership_prepare::PreparedPlace,
    },
}

pub(super) fn conflict_subject(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
    request: ProofRequest,
) -> Option<PreparedConflictSubject> {
    let ports = local.origin_ports();
    match request {
        ProofRequest::BorrowConflict { at, candidate } => {
            let row = observed.borrow_candidates.get(candidate)?;
            if local.point_anchors.get(row.location.0) != Some(&at) { return None; }
            Some(PreparedConflictSubject { at, overlap: row.overlap, active: ports.get(&row.existing)?.clone(),
                operation: ConflictOperation::Borrow { issuing: ports.get(&row.issuer)?.clone() } })
        }
        ProofRequest::AccessConflict { at, candidate } => {
            let row = observed.access_candidates.get(candidate)?;
            let operation = local.places.get(row.observation)?;
            if operation.point != at { return None; }
            Some(PreparedConflictSubject { at, overlap: row.overlap, active: ports.get(&row.active)?.clone(),
                operation: ConflictOperation::Access { intent: operation.intent, place: operation.place.clone() } })
        }
        _ => None,
    }
}

/// The source movement and the later access in the immutable Prepare
/// program. This preserves diagnostics and cross-analysis correspondence
/// without exporting the vector ordinal of a temporary candidate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PreparedMoveSubject {
    pub(super) moved_at: SemanticFlowPoint,
    pub(super) moved: super::ownership_prepare::PreparedPlace,
    pub(super) access_at: SemanticFlowPoint,
    pub(super) access: super::ownership_prepare::PreparedPlace,
    pub(super) overlap: super::ownership_prepare::PlaceRelation,
}

impl OwnershipDerivation<'_> {
    pub(super) fn moved_subject(&self, context: &Context, request: ProofRequest)
        -> Option<PreparedMoveSubject>
    {
        let ProofRequest::MovedUse { at, candidate } = request else { return None; };
        let BodyDerivation::Observed { local, observed, .. } = self.bodies.get(context)?
            else { return None; };
        let row = observed.moved_uses.get(candidate)?;
        if local.point_anchors.get(row.observation.0) != Some(&at) { return None; }
        let source = observed.moved_storage.get(row.moved)?;
        Some(PreparedMoveSubject {
            moved_at: *local.point_anchors.get(source.at.0)?,
            moved: source.place.clone(),
            access_at: at,
            access: row.access.clone(),
            overlap: row.overlap,
        })
    }
}

pub(super) struct OwnershipWitnesses<'a> {
    local: &'a LocalOriginFacts,
    observed: &'a BodyObservations,
    ports: &'a BTreeMap<Loan, OriginPort>,
    solver: Origins<'a>,
}

impl<'a> OwnershipWitnesses<'a> {
    pub(super) fn new(local: &'a LocalOriginFacts, observed: &'a BodyObservations) -> Self {
        let mut solver = Origins::new(&local.graph);
        solver.demand(observed.captured_call_values.iter()
            .filter_map(|row| row.origin.map(|origin| (row.point, origin))));
        solver.demand(observed.captured_publications.iter()
            .filter_map(|row| row.origin.map(|origin| (row.point, origin))));
        Self { local, observed, ports: local.origin_ports(), solver }
    }

    pub(super) fn conflict(&mut self, request: ProofRequest) -> Vec<PreparedConflictWitness> {
        let (location, origin, loan, checked) = match request {
            ProofRequest::BorrowConflict { at, candidate } => {
                let Some(row) = self.observed.borrow_candidates.get(candidate) else { return Vec::new(); };
                if self.local.point_anchors[row.location.0] != at { return Vec::new(); }
                (row.location, row.carrier, row.existing, row.checked.as_ref())
            }
            ProofRequest::AccessConflict { at, candidate } => {
                let Some(row) = self.observed.access_candidates.get(candidate) else { return Vec::new(); };
                if self.local.places[row.observation].point != at { return Vec::new(); }
                (self.local.points[&at], row.carrier, row.active, row.checked.as_ref())
            }
            _ => return Vec::new(),
        };
        let Some(active) = self.ports.get(&loan) else { return Vec::new(); };
        let anchor_trace = |edges: &[usize]| edges.iter().map(|&edge| edge_anchor(self.local, edge).ok())
            .collect::<Option<Vec<_>>>();
        if let Some(checked) = checked {
            return checked.grants.iter().filter_map(|&grant| {
                let witness = self.solver.witness_for_grant(location, (origin, loan), (checked.operand, grant))?;
                let trace = anchor_trace(&witness.trace)?;
                Some(PreparedConflictWitness { start: self.local.point_anchors[witness.start.0],
                    trace, active: active.clone(), through: Some(self.ports.get(&grant)?.clone()) })
            }).collect();
        }
        let Some(witness) = self.solver.witness(Candidate { point: location, origin, loan }) else { return Vec::new(); };
        let (start, edges) = match witness.birth {
            WitnessBirth::Incoming => (self.local.graph.entry, witness.trace),
            WitnessBirth::Edge(index) => {
                let edges = std::iter::once(index).chain(witness.trace).collect::<Vec<_>>();
                (self.local.graph.edges[index].from, edges)
            }
        };
        let Some(trace) = anchor_trace(&edges) else { return Vec::new(); };
        vec![PreparedConflictWitness { start: self.local.point_anchors[start.0], trace,
            active: active.clone(), through: None }]
    }
}

/// This satisfies one conflict with the particular grant. It neither
/// dismisses other overlapping loans nor proves backing validity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct SatisfiedAccessAuthority {
    pub(super) request: ProofRequest,
    pub(super) grant: OriginPort,
    pub(super) retained_parent: bool,
}

fn proof_requests(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
    regions: &RegionInventory,
) -> (Vec<ProofRequest>, Vec<SatisfiedAccessAuthority>) {
    let mut rows = Vec::new();
    let mut satisfied = Vec::new();
    let mut record = |request, checked: Option<&super::ownership_conflicts::CheckedCooccurrence>| {
        let proof = checked.and_then(|checked| checked.direct_authority.map(|loan| (loan, false))
            .or_else(|| checked.reborrow_authority.map(|loan| (loan, true))));
        if let Some((loan, retained_parent)) = proof {
            if let Some(grant) = local.origin_ports().get(&loan) {
                satisfied.push(SatisfiedAccessAuthority { request, grant: grant.clone(), retained_parent });
                return;
            }
        }
        rows.push(request);
    };
    for (candidate, row) in observed.borrow_candidates.iter().enumerate() {
        record(ProofRequest::BorrowConflict { at: local.point_anchors[row.location.0], candidate }, row.checked.as_ref());
    }
    for (candidate, row) in observed.access_candidates.iter().enumerate() {
        record(ProofRequest::AccessConflict { at: local.places[row.observation].point, candidate }, row.checked.as_ref());
    }
    rows.extend(observed.moved_uses.iter().enumerate().map(|(candidate, row)|
        ProofRequest::MovedUse { at: local.point_anchors[row.observation.0], candidate }));
    rows.extend(observed.unresolved_transfers.iter().map(|&transport| ProofRequest::UnknownTransfer {
        at: local.point_anchors[local.transfers[transport].commit.0], transport,
    }));
    rows.extend(observed.reachable_dynamic_reads.iter().copied().map(ProofRequest::IndexedRead));
    rows.extend(observed.reachable_dynamic_writes.iter().copied().map(ProofRequest::IndexedWrite));
    rows.extend(regions.demands.keys().copied().map(ProofRequest::RegionLifetime));
    rows.extend(regions.unknown_releases.iter().filter_map(|&index| {
        let operation = local.resource_observations.get(index)?;
        Some(ProofRequest::RegionReleaseSelection(local.point_anchors[operation.point.0]))
    }));
    rows.extend(regions.unknown_members.iter().filter_map(|subject| {
        let point = match *subject {
            RegionSubject::Binding(index) => local.bindings.get(index)?.install,
            RegionSubject::QualifiedField(index) => local.qualified_fields.get(index)?.at,
        };
        Some(ProofRequest::RegionMemberSelection(local.point_anchors[point.0]))
    }));
    rows.extend(observed.descriptors.iter().enumerate().filter(|(_, use_site)| {
        use super::ownership_closures::DescriptorDemand;
        use_site.includes_unresolved || matches!(use_site.demand,
            DescriptorDemand::Publication { .. } | DescriptorDemand::Pass { .. } | DescriptorDemand::Embed { .. }
                | DescriptorDemand::Store { .. })
    }).map(|(descriptor_use, row)| ProofRequest::CapturedEnvironment {
        at: local.point_anchors[row.point.0], descriptor_use,
    }));
    (rows, satisfied)
}

/// Authored consumption channels. These are typed logical transfers,
/// not authority to release a physical backing in the caller/callee.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum TransferPort {
    Binding(ResourcePort),
    Replacement { previous_at: SemanticFlowPoint, destination: super::ownership_prepare::PreparedPlace },
    Aggregate { occurrence: usize, member: SemanticOperandRole },
    Argument { selected: SemanticFlowPoint, callee: SemanticInvocationTarget, position: usize },
    Discarded { occurrence: usize },
    Yield { block: usize, position: usize },
    Return { position: usize },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct OwnerTransfer {
    pub(super) taken_at: SemanticFlowPoint,
    pub(super) committed_at: SemanticFlowPoint,
    pub(super) from: ResourcePort,
    pub(super) projection: Option<super::ownership_subplaces::Path>,
    pub(super) to: TransferPort,
}

fn ownership_transfers(
    body: &LocalOriginFacts,
    observed: &BodyObservations,
) -> Vec<OwnerTransfer> {
    let mut storage = HashMap::new();
    for (index, binding) in body.bindings.iter().enumerate() {
        storage.entry(&binding.storage).and_modify(|old| *old = None).or_insert(Some(index));
    }
    let ports = body.resource_ports();
    let call_at = body.calls.iter().map(|call| (call.point, call)).collect::<HashMap<_, _>>();
    let mut result = Vec::new();
    for transfer in &observed.moved_storage {
        let PlaceRoot::Storage(source) = &transfer.place.root else { continue; };
        let source = match source {
            SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position }) => ports.formals.get(*position),
            slot => storage.get(slot).copied().flatten().and_then(|index| ports.bindings.get(index)),
        };
        let Some(source) = source else { continue; };
        let projection = if transfer.place.steps.is_empty() {
            None
        } else {
            let Some(projection) = super::ownership_subplaces::place_path(&transfer.place) else { continue; };
            Some(projection)
        };
        for &destination in &transfer.destinations {
            let destination = &body.transfers[destination];
            let to = match &destination.target {
                TransferTarget::Binding(slot) => {
                    let Some(index) = storage.get(slot).copied().flatten() else { continue; };
                    TransferPort::Binding(ports.bindings[index].clone())
                }
                TransferTarget::Assignment { previous, destination } => TransferPort::Replacement {
                    previous_at: body.point_anchors[previous.0], destination: destination.clone(),
                },
                TransferTarget::Aggregate { occurrence, member } =>
                    TransferPort::Aggregate { occurrence: *occurrence, member: *member },
                TransferTarget::Argument { selection, position } => {
                    let Some(call) = call_at.get(&destination.commit) else { continue; };
                    TransferPort::Argument { selected: body.point_anchors[selection.0],
                        callee: call.invocation.call.target.clone(), position: *position }
                }
                TransferTarget::DiscardedOutput { occurrence } => TransferPort::Discarded { occurrence: *occurrence },
                TransferTarget::Published { output, .. } if destination.commit == body.completion =>
                    TransferPort::Return { position: *output },
                TransferTarget::Published { block, output } =>
                    TransferPort::Yield { block: *block, position: *output },
            };
            result.push(OwnerTransfer {
                taken_at: body.point_anchors[transfer.at.0], committed_at: body.point_anchors[destination.commit.0],
                from: source.clone(), projection: projection.clone(), to,
            });
        }
    }
    result
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum AnchoredFieldDestination {
    Storage(super::ownership_subplaces::Path),
    Return(usize),
    Argument { selected: SemanticFlowPoint, executed: SemanticFlowPoint,
        target: SemanticInvocationTarget, position: usize },
    Discarded,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AnchoredQualifiedField {
    pub(super) field: ResourcePort,
    pub(super) incoming_edges: Vec<SemanticFlowEdge>,
    pub(super) destinations: Vec<(SemanticFlowPoint, Vec<super::ownership_subplaces::Segment>, AnchoredFieldDestination)>,
    pub(super) unresolved_transport: bool,
}

pub(super) fn qualified_field_boundaries(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
) -> Result<Vec<AnchoredQualifiedField>, OpenReleaseSchedule> {
    use super::ownership_subplaces::FieldDestination;
    let fields = &local.resource_ports().fields;
    let calls = local.calls.iter().map(|row| (&row.invocation.selection, row))
        .collect::<HashMap<_, _>>();
    local.qualified_field_routes.iter().filter(|row|
        observed.reachable_qualified_fields.contains(&row.qualification)).map(|row| {
        let field = fields.get(row.qualification).ok_or(OpenReleaseSchedule::MissingAnchor)?.clone();
        let incoming_edges = row.links.iter().filter_map(|link| link.edge)
            .filter(|edge| !local.graph.impossible.contains(edge)).collect::<BTreeSet<_>>();
        let incoming_edges = incoming_edges.into_iter().map(|edge| edge_anchor(local, edge))
            .collect::<Result<Vec<_>, _>>()?;
        let destinations = row.destinations.iter().map(|transfer| {
            let commit = local.point_anchors[transfer.commit.0];
            let destination = match &transfer.destination {
                FieldDestination::Installed(path) => AnchoredFieldDestination::Storage(path.clone()),
                FieldDestination::Returned(position) => AnchoredFieldDestination::Return(*position),
                FieldDestination::Discarded => AnchoredFieldDestination::Discarded,
                FieldDestination::Argument { selected, position } => {
                    let selected = local.point_anchors[selected.0];
                    let call = calls.get(&selected).ok_or(OpenReleaseSchedule::MissingAnchor)?;
                    AnchoredFieldDestination::Argument { selected, executed: call.invocation.execution,
                        target: call.invocation.call.target.clone(), position: *position }
                }
            };
            Ok((commit, transfer.input.suffix.clone(), destination))
        }).collect::<Result<Vec<_>, OpenReleaseSchedule>>()?;
        Ok(AnchoredQualifiedField { field, incoming_edges, destinations, unresolved_transport: row.open })
    }).collect()
}

/// A returned member can keep riding a caller-owned allocator
/// instance. This pairs real output/qualification channels without
/// implying the callee owns that instance or may discharge it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BorrowedRegionReturn {
    pub(super) member: ResourcePort,
    pub(super) allocator_formal: ResourcePort,
    pub(super) allocator_selection: SemanticFlowPoint,
    pub(super) region_only: bool,
    pub(super) output: usize,
    pub(super) output_path: Vec<super::ownership_subplaces::Segment>,
    pub(super) checked_address: Option<OriginPort>,
}

fn borrowed_region_returns(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
    regions: &RegionInventory,
    moved: &[OwnerTransfer],
) -> Vec<BorrowedRegionReturn> {
    use super::ownership_subplaces::FieldDestination;
    let mut results = Vec::new();
    if regions.borrowed_members.is_empty() { return results; }
    let ports = local.resource_ports();
    for row in &regions.borrowed_members {
        let Some(allocator_formal) = ports.formals.get(row.formal) else { continue; };
        let origin = local.point_anchors[row.chosen_at.0];
        let retained = |member: &ResourcePort, output, output_path, checked_address| BorrowedRegionReturn {
            member: member.clone(), allocator_formal: allocator_formal.clone(),
            allocator_selection: origin, region_only: row.region_only, output, output_path, checked_address,
        };
        match row.subject {
            RegionSubject::Binding(index) => {
                let Some((site, member)) = local.bindings.get(index).zip(ports.bindings.get(index))
                    else { continue; };
                for (&output, loans) in &observed.call_ports.outputs {
                    for loan in loans {
                        let Some(issued) = local.sites.get(loan.0) else { continue; };
                        if matches!(&issued.place.root, PlaceRoot::Storage(storage) if *storage == site.storage) {
                            results.push(retained(member, output, Vec::new(), local.origin_ports().get(loan).cloned()));
                        }
                    }
                }
                for transfer in moved.iter().filter(|edge| edge.from == *member && edge.projection.is_none()) {
                    if let TransferPort::Return { position } = transfer.to {
                        results.push(retained(member, position, Vec::new(), None));
                    }
                }
            }
            RegionSubject::QualifiedField(index) => {
                let Some((member, route)) = ports.fields.get(index).zip(local.qualified_field_routes.get(index))
                    else { continue; };
                if route.open { continue; }
                for transfer in &route.destinations {
                    if let FieldDestination::Returned(output) = transfer.destination {
                        results.push(retained(member, output, transfer.input.suffix.clone(), None));
                    }
                }
            }
        }
    }
    results
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ReceivingAllocator {
    Local(ResourcePort),
    BorrowedFormal(ResourcePort),
    Unresolved,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BoundBorrowedRegionReturn {
    pub(super) callee: Context,
    pub(super) selected: SemanticFlowPoint,
    pub(super) executed: SemanticFlowPoint,
    pub(super) receiver: Option<ResourcePort>,
    pub(super) allocator: ReceivingAllocator,
    pub(super) member: BorrowedRegionReturn,
}

/// Resolve one executable provider from the same snapshot-local
/// descriptor facts already used by call effect composition.
fn observed_call_callee(
    caller: &Context, local: &LocalOriginFacts, observed: &BodyObservations, invocation: usize,
) -> Option<Context> {
    if !observed.reachable_calls.contains(&invocation) { return None; }
    let call = local.calls.get(invocation)?;
    let descriptor = if matches!(call.invocation.call.target, SemanticInvocationTarget::Instance(_)) {
        None
    } else {
        let mut observations = observed.descriptors.iter()
            .filter(|row| row.demand == (DescriptorDemand::Invocation { index: invocation }));
        let row = observations.next();
        if observations.next().is_some() { return None; }
        row
    };
    let (mut selected, open) = ownership_summaries::invocation_targets(local, caller, invocation, descriptor);
    if open || selected.len() != 1 { return None; }
    selected.pop()
}

fn bind_borrowed_region_calls(
    bodies: &BTreeMap<Context, BodyDerivation>,
) -> BTreeMap<Context, Vec<BoundBorrowedRegionReturn>> {
    use ownership_resources::{ActualRegionAllocator, ActualRegionArguments};
    let mut result = BTreeMap::new();
    if !bodies.values().any(|body| matches!(body,
        BodyDerivation::Observed { borrowed_region_returns, .. } if !borrowed_region_returns.is_empty()))
    {
        return result;
    }
    for (caller, body) in bodies {
        let BodyDerivation::Observed { local, observed, .. } = body else { continue; };
        let mut arguments = None;
        let mut bindings = None;
        for &index in &observed.reachable_calls {
            let call = &local.calls[index].invocation;
            let Some(callee) = observed_call_callee(caller, local, observed, index) else { continue; };
            let Some(BodyDerivation::Observed { local: provider, borrowed_region_returns, .. }) = bodies.get(&callee)
                else { continue; };
            if provider.formal_types != call.call.signature.inputs { continue; }
            if borrowed_region_returns.is_empty() { continue; }
            let resolver = arguments.get_or_insert_with(|| ActualRegionArguments::new(local, observed));
            let transfers = bindings.get_or_insert_with(|| {
                let mut map = HashMap::<_, Option<&super::ownership_flow::TransferUse>>::new();
                for row in &local.transfers {
                    map.entry((row.producer, row.projection)).and_modify(|old| *old = None).or_insert(Some(row));
                }
                map
            });
            let ports = local.resource_ports();
            let allocation_ports = borrowed_region_returns.iter().filter_map(|member| {
                let ResourcePort::Formal { position } = &member.allocator_formal else { return None; };
                let &(_, actual) = call.arguments.iter().find(|(argument, _)| argument == position)?;
                let allocator = match resolver.resolve(actual, call.execution) {
                    ActualRegionAllocator::Local(version) => ports.bindings.get(version.binding).cloned()
                        .map_or(ReceivingAllocator::Unresolved, ReceivingAllocator::Local),
                    ActualRegionAllocator::BorrowedFormal(position) => ports.formals.get(position).cloned()
                        .map_or(ReceivingAllocator::Unresolved, ReceivingAllocator::BorrowedFormal),
                    ActualRegionAllocator::Unresolved => ReceivingAllocator::Unresolved,
                };
                let SemanticFlowPoint::Execute(SemanticNode::Expression(producer)) = call.execution else { return None; };
                let receiver = transfers.get(&(producer, member.output)).copied().flatten().and_then(|row| {
                    let TransferTarget::Binding(storage) = &row.target else { return None; };
                    let index = local.bindings.iter().position(|site| site.install == row.commit && &site.storage == storage)?;
                    ports.bindings.get(index).cloned()
                });
                Some(BoundBorrowedRegionReturn { callee: callee.clone(), selected: call.selection,
                    executed: call.execution, receiver, allocator, member: member.clone() })
            });
            result.entry(caller.clone()).or_insert_with(Vec::new).extend(allocation_ports);
        }
    }
    result
}

/// An actual, reached invocation boundary as represented by Prepare.
/// A grant designates the reference value that traveled to the selected
/// callable; it does not itself clear interference or prove validity of
/// the backing. Opaque alternatives remain visible even when one known
/// selected target contributed a grant.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AnchoredInvocationEffects {
    pub(super) selected: SemanticFlowPoint,
    pub(super) executed: SemanticFlowPoint,
    pub(super) opaque_target: bool,
    pub(super) referents: Vec<(ownership_flow::ReferentIntent, Option<OriginPort>)>,
}

impl OwnershipDerivation<'_> {
    pub(super) fn invocation_effects(&self, context: &Context) -> Vec<AnchoredInvocationEffects> {
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(context) else {
            return Vec::new();
        };
        let loans = local.origin_ports();
        observed.reachable_calls.iter().filter_map(|&index| {
            let call = &local.calls.get(index)?.invocation;
            if matches!(call.call.target, SemanticInvocationTarget::Core(_)) {
                return None; // explicit allocator/resource effects use their own evidence
            }
            let key = (context.clone(), index);
            let referents = self.referent_effects.applied.get(&key).into_iter().flatten()
                .map(|effect| (effect.mode, effect.grant.and_then(|loan| loans.get(&loan).cloned())))
                .collect();
            Some(AnchoredInvocationEffects {
                selected: call.selection, executed: call.execution, referents,
                opaque_target: self.referent_effects.opaque_calls.contains(&key),
            })
        }).collect()
    }
}

/// A caller's logical movement and the exact value formal receiving
/// it. This does not itself demonstrate physical materialization or
/// that its allocator can cross the call.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct OwnerCallBoundary {
    pub(super) caller: Context,
    pub(super) callee: Context,
    pub(super) executed: SemanticFlowPoint,
    pub(super) formal: ResourcePort,
    pub(super) possible_handoffs: Vec<OwnerTransfer>,
}

impl OwnershipDerivation<'_> {
    pub(super) fn direct_owner_call(
        &self,
        caller: &Context,
        selected: SemanticFlowPoint,
        position: usize,
    ) -> Option<OwnerCallBoundary> {
        let BodyDerivation::Observed { local, ownership_transfers, .. } = self.bodies.get(caller)? else {
            return None;
        };
        let mut calls = local.calls.iter().enumerate().filter(|(_, site)| site.invocation.selection == selected);
        let (index, site) = calls.next()?;
        if calls.next().is_some() { return None; }
        let input_type = site.invocation.call.signature.inputs.get(position)?;
        let callee = self.unique_observed_callee(caller, index).ok()?;
        let BodyDerivation::Observed { local: receiving, .. } = self.bodies.get(&callee)? else {
            return None;
        };
        if receiving.formal_types.get(position)? != input_type { return None; }
        let formal = receiving.resource_ports().formals.get(position)?.clone();
        let possible_handoffs = ownership_transfers.iter().filter(|row| matches!(&row.to,
            TransferPort::Argument { selected: from, callee: target, position: input }
                if *from == selected && target == &site.invocation.call.target && *input == position
        )).cloned().collect::<Vec<_>>();
        if possible_handoffs.is_empty() {
            return None;
        }
        Some(OwnerCallBoundary { caller: caller.clone(), callee, executed: site.invocation.execution,
            formal, possible_handoffs })
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AnchoredArgumentHandoff {
    pub(super) edge: SemanticFlowEdge,
    pub(super) order: usize,
    pub(super) predecessor_partition: Option<Vec<SemanticFlowEdge>>,
    pub(super) allocation: ResourcePort,
    pub(super) formal: ResourcePort,
}

pub(super) struct PlannedArgumentHandoff {
    pub(super) boundary: OwnerCallBoundary,
    pub(super) caller_releases: Vec<AnchoredRelease>,
    pub(super) transferred: Vec<AnchoredArgumentHandoff>,
    pub(super) callee: PlannedOwnerHandoff,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum OpenArgumentHandoff {
    OpaqueCall,
    Caller(OpenReleaseSchedule),
    Callee(OpenReleaseSchedule),
}

impl OwnershipDerivation<'_> {
    /// Complementary standard-owner plans. The caller releases only its
    /// remaining paths; the callee acquires the existing backing strictly
    /// through this value formal. A returned owner remains an obligation.
    pub(super) fn standard_call_handoff(
        &self,
        caller: &Context,
        selected: SemanticFlowPoint,
        position: usize,
        placement: Placement,
        returned: Option<usize>,
    ) -> Result<PlannedArgumentHandoff, OpenArgumentHandoff> {
        let boundary = self.direct_owner_call(caller, selected, position)
            .ok_or(OpenArgumentHandoff::OpaqueCall)?;
        let BodyDerivation::Observed { local, observed, .. } = &self.bodies[caller] else {
            return Err(OpenArgumentHandoff::OpaqueCall);
        };
        let BodyDerivation::Observed { local: receiving, observed: receives, .. } =
            &self.bodies[&boundary.callee] else { return Err(OpenArgumentHandoff::OpaqueCall); };
        let ports = local.resource_ports();
        let allocation = ports.bindings.get(placement.receiver)
            .ok_or(OpenArgumentHandoff::Caller(OpenReleaseSchedule::MissingAnchor))?;
        let mut input = ReleaseInputs::new(local, observed);
        let route = ownership_resources::standard_argument_handoff(&mut input, placement, ArgumentDeparture {
            selection: local.points[&selected], execution: local.points[&boundary.executed], position,
        }).map_err(|reason| OpenArgumentHandoff::Caller(OpenReleaseSchedule::Route(reason)))?;
        if route.argument.is_none() {
            return Err(OpenArgumentHandoff::OpaqueCall);
        }
        let transferred = route.obligations.handoffs.iter().map(|row| {
            let predecessor_partition = if route.obligations.conditional_handoffs.contains(row) {
                let partition = route.obligations.handoff_predecessors.get(row).ok_or(OpenReleaseSchedule::NoBranchPartition)?;
                Some(partition.iter().map(|&index| edge_anchor(local, index)).collect::<Result<Vec<_>, _>>()?)
            } else { None };
            Ok(AnchoredArgumentHandoff { edge: edge_anchor(local, row.edge)?, order: row.action,
                predecessor_partition, allocation: allocation.clone(), formal: boundary.formal.clone() })
        }).collect::<Result<Vec<_>, _>>().map_err(OpenArgumentHandoff::Caller)?;
        let caller_releases = anchor_release_schedule(local, ports, allocation, route)
            .map_err(OpenArgumentHandoff::Caller)?;
        let callee = formal_owner_schedule(receiving, receives, position, returned)
            .map_err(OpenArgumentHandoff::Callee)?;
        Ok(PlannedArgumentHandoff { boundary, caller_releases, transferred, callee })
    }
}

/// Match an actual returned checked output to its selected callee's
/// backing transfer and the caller's pre-release ownership obligation.
/// The receiving reference slot is not the allocation identity. A
/// complete schedule must still transport/discharge the imported owner.
pub(super) struct ReturnedReferenceBoundary {
    pub(super) caller: Context,
    pub(super) callee: Context,
    pub(super) executed: SemanticFlowPoint,
    pub(super) reference: OriginPort,
    pub(super) receiving_binding: ResourcePort,
    pub(super) retained_aliases: Vec<(usize, ResourcePort)>,
    pub(super) receiving_backing: ResourcePort,
    pub(super) owner_handoff: Arc<PlannedOwnerHandoff>,
    pub(super) receiving_releases: Vec<AnchoredRelease>,
    pub(super) authored_edges: Vec<SemanticFlowEdge>,
    pub(super) single_normal_scope_ingress: bool,
    pub(super) clears_receipt_at_entry: bool,
}

enum CalleeHandoff<'a, 'p> {
    FromLocalPlacement(Placement),
    FromProducerAbi(&'a super::ownership_emission::OwnerResultAbi<'p>),
}

impl OwnershipDerivation<'_> {
    fn prepared_callee_handoff(
        &self, callee: &Context, output: usize, request: CalleeHandoff<'_, '_>,
    ) -> Result<Arc<PlannedOwnerHandoff>, OpenArgumentHandoff> {
        match request {
            CalleeHandoff::FromLocalPlacement(placement) => {
                let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(callee)
                    else { return Err(OpenArgumentHandoff::OpaqueCall); };
                local_reference_owner_handoff(local, observed, placement, output)
                    .map(Arc::new).map_err(OpenArgumentHandoff::Callee)
            }
            CalleeHandoff::FromProducerAbi(abi) => abi.bind(self.prepared, callee)
                .map_err(OpenArgumentHandoff::Callee)?.get(&output).cloned()
                .ok_or(OpenArgumentHandoff::OpaqueCall),
        }
    }

    pub(super) fn unique_observed_callee(
        &self, caller: &Context, invocation: usize,
    ) -> Result<Context, OpenArgumentHandoff> {
        use OpenArgumentHandoff::OpaqueCall;
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(caller)
            else { return Err(OpaqueCall); };
        observed_call_callee(caller, local, observed, invocation).ok_or(OpaqueCall)
    }

    pub(super) fn standard_returned_reference_boundary(
        &self,
        caller: &Context,
        selected: SemanticFlowPoint,
        position: usize,
        placement: Placement,
    ) -> Result<ReturnedReferenceBoundary, OpenArgumentHandoff> {
        self.returned_reference_boundary(caller, selected, position, CalleeHandoff::FromLocalPlacement(placement))
    }

    pub(super) fn returned_reference_from_abi(
        &self, caller: &Context, selected: SemanticFlowPoint, position: usize,
        abi: &super::ownership_emission::OwnerResultAbi<'_>,
    ) -> Result<ReturnedReferenceBoundary, OpenArgumentHandoff> {
        self.returned_reference_boundary(caller, selected, position, CalleeHandoff::FromProducerAbi(abi))
    }

    fn returned_reference_boundary(
        &self, caller: &Context, selected: SemanticFlowPoint, position: usize, handoff: CalleeHandoff<'_, '_>,
    ) -> Result<ReturnedReferenceBoundary, OpenArgumentHandoff> {
        use OpenArgumentHandoff as Open;
        let Some(BodyDerivation::Observed { local, observed: receives, .. }) = self.bodies.get(caller)
            else { return Err(Open::OpaqueCall); };
        let mut calls = local.calls.iter().enumerate().filter(|(_, row)| row.invocation.selection == selected);
        let (index, invocation) = calls.next().ok_or(Open::OpaqueCall)?;
        if calls.next().is_some() { return Err(Open::OpaqueCall); }
        if !matches!(invocation.invocation.call.signature.outputs.get(position),
            Some(SemanticType::CheckedReference { .. }))
        {
            return Err(Open::OpaqueCall);
        }
        let callee = self.unique_observed_callee(caller, index)?;
        let executed = invocation.invocation.execution;
        let SemanticFlowPoint::Execute(SemanticNode::Expression(producer)) = executed
            else { return Err(Open::OpaqueCall); };
        let mut receivers = local.transfers.iter().filter(|row| row.producer == producer && row.projection == position);
        let transfer = receivers.next().ok_or(Open::OpaqueCall)?;
        if receivers.next().is_some() { return Err(Open::OpaqueCall); }
        let (receiving, replacement) = match &transfer.target {
            TransferTarget::Binding(storage) => {
                let receiver = local.bindings.iter().position(|site| site.install == transfer.commit
                    && &site.storage == storage).ok_or(Open::OpaqueCall)?;
                (receiver, None)
            }
            TransferTarget::Assignment { previous, destination } => {
                let PlaceRoot::Storage(storage @ SemanticStorageFact::Local(_)) = &destination.root else {
                    return Err(Open::OpaqueCall);
                };
                let site = *local.point_anchors.get(transfer.commit.0)
                    .ok_or(Open::Caller(OpenReleaseSchedule::MissingAnchor))?;
                let previous_site = local.point_anchors.get(previous.0).copied()
                    .ok_or(Open::Caller(OpenReleaseSchedule::MissingAnchor))?;
                use super::SemanticAssignmentSite;
                let exact_destination = match (previous_site, site) {
                    (SemanticFlowPoint::PreviousValues(SemanticAssignmentSite::Block { block: b, item: i }),
                        SemanticFlowPoint::Install { block, item }) => b == block && i == item,
                    (SemanticFlowPoint::PreviousValues(SemanticAssignmentSite::Expression { occurrence }),
                        SemanticFlowPoint::Execute(SemanticNode::Expression(at))) => occurrence == at,
                    _ => false,
                };
                if !destination.steps.is_empty()
                    || !matches!(destination.ty, SemanticType::CheckedReference { .. })
                    || !exact_destination
                { return Err(Open::OpaqueCall); }
                let mut bindings = local.bindings.iter().enumerate().filter(|(_, row)| &row.storage == storage);
                let (index, original) = bindings.next().ok_or(Open::OpaqueCall)?;
                if bindings.next().is_some() || original.ty != destination.ty {
                    return Err(Open::OpaqueCall);
                }
                (index, Some((*previous, transfer.commit)))
            }
            _ => return Err(Open::OpaqueCall),
        };
        // A receiving scope may be reached without its assignment.
        // Arm its receipt from the activation entry only when this
        // placement and endpoint cannot repeat in that activation.
        let clears_receipt_at_entry = if let Some((_, installed)) = replacement {
            let endpoint = local.bindings[receiving].lexical_exit.ok_or(Open::OpaqueCall)?;
            let topology = local.topology();
            let bypass = topology.reachable_avoiding(local.graph.entry, endpoint, &[installed]);
            if bypass {
                let repeats = |point| topology.outgoing(point).iter().any(|&edge|
                    topology.reachable_avoiding(local.graph.edges[edge].to, point, &[]));
                if repeats(installed) || repeats(endpoint) {
                    return Err(Open::Caller(OpenReleaseSchedule::NoBranchPartition));
                }
            }
            bypass
        } else { false };
        let receiving_binding = if let Some((previous, installed)) = replacement {
            ResourcePort::Replacement {
                installed: local.point_anchors[installed.0], previous: local.point_anchors[previous.0],
                storage: local.bindings[receiving].storage.clone(),
            }
        } else {
            local.resource_ports().bindings.get(receiving).cloned()
                .ok_or(Open::Caller(OpenReleaseSchedule::MissingAnchor))?
        };
        let loan = local.call_loans.iter().find(|loan|
            loan.invocation == index && loan.output == position && loan.projection.is_none())
            .ok_or(Open::OpaqueCall)?;
        let reference = local.origin_ports().get(&loan.loan).cloned()
            .ok_or(Open::Caller(OpenReleaseSchedule::MissingAnchor))?;
        let owner_handoff = self.prepared_callee_handoff(&callee, position, handoff)?;
        if replacement.is_some() && owner_handoff.returned_alias_outputs.as_slice() != [position] {
            return Err(Open::Caller(OpenReleaseSchedule::NoBranchPartition));
        }
        let receivers = owner_handoff.receiving_aliases(local, producer, (position, receiving))
            .map_err(Open::Caller)?;
        let optional = owner_handoff.exact_optional_result().map_err(Open::Callee)?;
        let mut input = ReleaseInputs::new(local, receives);
        let route = ownership_resources::local_imported_reference_release(&mut input, index, &receivers, optional, replacement)
            .map_err(|error| Open::Caller(OpenReleaseSchedule::Route(error)))?;
        let owner_output = *owner_handoff.returned_alias_outputs.first().ok_or(Open::OpaqueCall)?;
        let receiving_backing = ResourcePort::ReturnedBacking { executed, output: owner_output };
        let original_receipt = (optional || clears_receipt_at_entry || !route.authored_releases.is_empty()).then_some((&receiving_binding,
            ReleaseGuard::ReturnedOwner { executed, output: owner_output }));
        let receiving_releases = anchor_release_schedule_with_holder(
            local, local.resource_ports(), &receiving_backing, route.route, original_receipt,
            replacement.map(|_| (receiving, &receiving_binding)))
            .map_err(Open::Caller)?;
        let authored_edges = route.authored_releases.into_iter().map(|point| {
            let at = local.point_anchors.get(point.0).ok_or(Open::Caller(OpenReleaseSchedule::MissingAnchor))?;
            let mut authored = receiving_releases.iter().filter(|release| &release.edge.from == at);
            let release = authored.next().ok_or(Open::Caller(OpenReleaseSchedule::NoBranchPartition))?;
            if authored.next().is_some() || release.guard != ReleaseGuard::ProvenLive {
                return Err(Open::Caller(OpenReleaseSchedule::NoBranchPartition));
            }
            Ok(release.edge)
        }).collect::<Result<Vec<_>, _>>()?;
        let mut lexical = receiving_releases.iter().filter(|row| !authored_edges.contains(&row.edge));
        let single_normal_scope_ingress = if let (Some(release), None) = (lexical.next(), lexical.next()) {
            let leave = local.points.get(&release.edge.to).copied().ok_or(Open::Caller(OpenReleaseSchedule::MissingAnchor))?;
            // Ignore only predecessors excluded in this exact Build
            // graph. A live second path still requires its own schedule.
            match local.topology().only_reachable_incoming(leave) {
                Some(edge) => edge_anchor(local, edge).map_err(Open::Caller)? == release.edge,
                None => false,
            }
        } else { false };
        let retained_aliases = receivers.into_iter().map(|(output, receiver)| {
            let port = if replacement.is_some() { receiving_binding.clone() }
                else { local.resource_ports().bindings[receiver].clone() };
            (output, port)
        }).collect();
        Ok(ReturnedReferenceBoundary { caller: caller.clone(), callee, executed,
            reference, receiving_binding, retained_aliases, receiving_backing, owner_handoff, receiving_releases, authored_edges, single_normal_scope_ingress, clears_receipt_at_entry })
    }
}

/// A discarded checked result still carries its already-created backing.
/// It cannot be released as a named caller binding because no such
/// binding was installed, and it never transfers to an arbitrary sibling.
pub(super) struct DiscardedReferenceBoundary {
    pub(super) callee: Context,
    pub(super) executed: SemanticFlowPoint,
    pub(super) output: usize,
    pub(super) owner_handoff: Arc<PlannedOwnerHandoff>,
    pub(super) caller_releases: Vec<AnchoredRelease>,
    pub(super) single_commit_successor: bool,
}

impl OwnershipDerivation<'_> {
    pub(super) fn standard_discarded_returned_reference(
        &self,
        caller: &Context,
        selected: SemanticFlowPoint,
        output: usize,
        placement: Placement,
    ) -> Result<DiscardedReferenceBoundary, OpenArgumentHandoff> {
        self.discarded_returned_reference(caller, selected, output, CalleeHandoff::FromLocalPlacement(placement))
    }

    pub(super) fn discarded_reference_from_abi(
        &self, caller: &Context, selected: SemanticFlowPoint, output: usize,
        abi: &super::ownership_emission::OwnerResultAbi<'_>,
    ) -> Result<DiscardedReferenceBoundary, OpenArgumentHandoff> {
        self.discarded_returned_reference(caller, selected, output, CalleeHandoff::FromProducerAbi(abi))
    }

    fn discarded_returned_reference(
        &self, caller: &Context, selected: SemanticFlowPoint, output: usize, handoff: CalleeHandoff<'_, '_>,
    ) -> Result<DiscardedReferenceBoundary, OpenArgumentHandoff> {
        use OpenArgumentHandoff as Open;
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(caller)
            else { return Err(Open::OpaqueCall); };
        let mut reached = observed.reachable_calls.iter().filter_map(|&index| {
            let inv = &local.calls[index].invocation;
            (inv.selection == selected).then_some((index, inv))
        });
        let (index, call) = reached.next().ok_or(Open::OpaqueCall)?;
        if reached.next().is_some() { return Err(Open::OpaqueCall); }
        if !matches!(call.call.signature.outputs.get(output), Some(SemanticType::CheckedReference { .. })) {
            return Err(Open::OpaqueCall);
        }
        let SemanticFlowPoint::Execute(SemanticNode::Expression(producer)) = call.execution
            else { return Err(Open::OpaqueCall); };
        let mut consumers = local.transfers.iter().filter(|row| row.producer == producer && row.projection == output);
        let use_site = consumers.next().ok_or(Open::OpaqueCall)?;
        if consumers.next().is_some() || !matches!(use_site.target, TransferTarget::DiscardedOutput { .. }) {
            return Err(Open::OpaqueCall);
        }
        let callee = self.unique_observed_callee(caller, index)?;
        let owner_handoff = self.prepared_callee_handoff(&callee, output, handoff)?;
        owner_handoff.verify_group_discarded_at(local, producer, output, use_site.commit)
            .map_err(Open::Caller)?;
        let optional = owner_handoff.exact_optional_result().map_err(Open::Callee)?;
        let mut receives = ReleaseInputs::new(local, observed);
        let route = ownership_resources::local_discarded_reference_release(&mut receives, index, output, use_site.commit, optional)
            .map_err(|why| Open::Caller(OpenReleaseSchedule::Route(why)))?;
        let allocation = ResourcePort::ReturnedBacking { executed: call.execution, output };
        let ports = ResourcePorts { by_install: std::sync::OnceLock::new(), bindings: vec![allocation.clone()], formals: Vec::new(),
            fields: Vec::new(), explicit: Vec::new() };
        let receipt = optional.then_some((&allocation, ReleaseGuard::ReturnedOwner { executed: call.execution, output }));
        let caller_releases = anchor_release_schedule_with_receipt(local, &ports, &allocation, route, receipt)
            .map_err(Open::Caller)?;
        let single_commit_successor = sole_release_edge(local, use_site.commit, &caller_releases)
            .map_err(Open::Caller)?;
        Ok(DiscardedReferenceBoundary { callee, executed: call.execution, output,
            owner_handoff, caller_releases, single_commit_successor })
    }
}

fn sole_release_edge(
    local: &LocalOriginFacts, point: super::ownership_origins::Point, releases: &[AnchoredRelease],
) -> Result<bool, OpenReleaseSchedule> {
    match (local.topology().outgoing(point), releases) {
        ([successor], [release]) => Ok(edge_anchor(local, *successor)? == release.edge),
        _ => Ok(false),
    }
}

/// Backend-neutral schedule for one unescaped local allocation. This
/// deliberately does not certify unsupported bodies or decide if any
/// allocation is necessary. The same rows can drive Native64 and WASI.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AnchoredRelease {
    pub(super) edge: SemanticFlowEdge,
    pub(super) order: usize,
    pub(super) guard: ReleaseGuard,
    pub(super) allocation: ResourcePort,
    pub(super) holder: ResourcePort,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ReleaseGuard {
    ProvenLive,
    Predecessors(Vec<SemanticFlowEdge>),
    /// Exact receipt produced by the binding's existing materialization.
    /// Failure never installs an owner; no pointer inspection is permitted.
    MaterializedAt(SemanticFlowEdge),
    /// This returned receipt still owns its allocation. Birth installs
    /// the bit and any proved authored discharge clears it before a join.
    ReturnedOwner { executed: SemanticFlowPoint, output: usize },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum OpenReleaseSchedule {
    Route(PendingRoute),
    InvalidObligations(Vec<AnchoredViolation>),
    LiveTerminalOwner,
    NoBranchPartition,
    SharedReturnedBacking { outputs: Vec<usize> },
    MissingOriginalBackingReceipt { executed: SemanticFlowPoint, output: usize },
    MissingCapturedAllocatorReceipt { executed: SemanticFlowPoint, output: usize },
    MissingAnchor,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum AnchoredViolation {
    AtEdge { edge: SemanticFlowEdge, order: usize, cause: Violation },
    AtExit { point: SemanticFlowPoint, cause: Violation },
}

pub(super) fn local_release_schedule(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
    placement: Placement,
) -> Result<Vec<AnchoredRelease>, OpenReleaseSchedule> {
    local_release_schedules(local, observed, [placement])
        .remove(&placement).expect("requested placement always has a result")
}

/// Exact previous-value receipt: a release of the staged owner cannot
/// be implemented as a release of the just-installed replacement slot.
pub(super) fn discarded_previous_owner_schedule(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
    placement: Placement,
    discarded: &super::ownership_transport::OldValueDiscard,
) -> Result<Vec<AnchoredRelease>, OpenReleaseSchedule> {
    let source = local.bindings.get(placement.receiver).ok_or(OpenReleaseSchedule::MissingAnchor)?;
    let allocation = local.resource_ports().bindings.get(placement.receiver)
        .cloned().ok_or(OpenReleaseSchedule::MissingAnchor)?;
    let saved = ResourcePort::PreviousBacking {
        snapshot: *local.point_anchors.get(discarded.previous.0).ok_or(OpenReleaseSchedule::MissingAnchor)?, storage: source.storage.clone(),
    };
    let mut inputs = ReleaseInputs::new(local, observed);
    let plan = ownership_resources::previous::discarded_previous(&mut inputs, placement, discarded)
        .map_err(OpenReleaseSchedule::Route)?;
    let ports = ResourcePorts { by_install: std::sync::OnceLock::new(), bindings: vec![allocation.clone(), saved], formals: Vec::new(),
        fields: Vec::new(), explicit: Vec::new() };
    anchor_release_schedule(local, &ports, &allocation, plan)
}

pub(super) fn local_release_schedules(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
    placements: impl IntoIterator<Item = Placement>,
) -> BTreeMap<Placement, Result<Vec<AnchoredRelease>, OpenReleaseSchedule>> {
    let selected = placements.into_iter().collect::<BTreeSet<_>>();
    if selected.is_empty() {
        return BTreeMap::new();
    }
    let ports = local.resource_ports();
    let mut inputs = ReleaseInputs::new(local, observed);
    let reachable = local.topology().reachable_points();
    let no_owner_mutations = !observed.resources.iter().any(|(operation, _)| {
        reachable[operation.point.0] && !matches!(operation.intent, ResourceIntent::AllocateRaw { .. })
    });
    selected.into_iter().map(|placement| {
        let plan = ownership_resources::local_release_route_with(&mut inputs, placement)
            .map_err(OpenReleaseSchedule::Route)
            .and_then(|route| {
                let allocation = ports.bindings.get(placement.receiver).ok_or(OpenReleaseSchedule::MissingAnchor)?;
                let binding = &local.bindings[placement.receiver];
                let birth = (no_owner_mutations && binding.success_edge == Some(placement.materialization)
                    && route.holders.len() == 1 && route.holders.contains(&placement.receiver)
                    && route.obligations.release.len() == 1)
                    .then_some(placement.materialization);
                let receipt = birth.map(|edge| edge_anchor(local, edge)
                    .map(|at| (allocation, ReleaseGuard::MaterializedAt(at)))).transpose()?;
                anchor_release_schedule_with_receipt(local, ports, allocation, route, receipt)
            });
        (placement, plan)
    }).collect()
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AnchoredHandoff {
    pub(super) edge: SemanticFlowEdge,
    pub(super) order: usize,
    pub(super) guard: ReleaseGuard,
    pub(super) allocation: ResourcePort,
    pub(super) output: usize,
}

/// Identify the allocation before projecting the returned checked address.
pub(super) struct OriginalBacking {
    pub(super) resource: ResourcePort,
    pub(super) acquired: SemanticFlowEdge,
    pub(super) ty: SemanticType,
}

pub(super) struct TransportedAllocator {
    pub(super) owner: ResourcePort,
    pub(super) captured_callback: super::ownership_emission::AllocatorReceipt,
}

pub(super) struct PlannedOwnerHandoff {
    /// A receipt must not materialize ownership on a normal return
    /// where the producing body never transferred the backing.
    pub(super) owns_on_all_normal_returns: bool,
    pub(super) local_releases: Vec<AnchoredRelease>,
    pub(super) returned_owner: Vec<AnchoredHandoff>,
    /// The callee's actual checked address; when interior, the stored
    /// receipt must supply the original allocation base separately.
    pub(super) returned_addresses: Vec<super::ownership_subplaces::Path>,
    pub(super) returned_alias_outputs: Vec<usize>,
    pub(super) original_backing: Option<OriginalBacking>,
    /// An individual custom backing retains this exact callback and its
    /// environment; it never silently becomes a standard allocation.
    pub(super) returned_allocator: Option<TransportedAllocator>,
}

impl PlannedOwnerHandoff {
    pub(super) fn requires_original_base(&self) -> bool {
        self.returned_addresses.iter().any(|path| !path.suffix().is_empty())
    }

    fn receiving_aliases(
        &self, local: &LocalOriginFacts, producer: usize, selected: (usize, usize),
    ) -> Result<Vec<(usize, usize)>, OpenReleaseSchedule> {
        if self.returned_alias_outputs.as_slice() == [selected.0] { return Ok(vec![selected]); }
        let shared = || OpenReleaseSchedule::SharedReturnedBacking { outputs: self.returned_alias_outputs.clone() };
        let mut seen = BTreeSet::from([selected.0]);
        let mut receivers = vec![selected];
        for row in local.transfers.iter().filter(|row| row.producer == producer && row.projection != selected.0
            && self.returned_alias_outputs.binary_search(&row.projection).is_ok())
        {
            if !seen.insert(row.projection) { return Err(shared()); }
            match &row.target {
                TransferTarget::DiscardedOutput { .. } => {}
                TransferTarget::Binding(storage) => {
                    let receiver = local.bindings.iter().position(|site|
                        site.install == row.commit && &site.storage == storage).ok_or_else(shared)?;
                    receivers.push((row.projection, receiver));
                }
                _ => return Err(shared()),
            }
        }
        if seen.len() != self.returned_alias_outputs.len() { return Err(shared()); }
        receivers.sort_unstable_by_key(|&(output, _)| output);
        if receivers.first() != Some(&selected) { return Err(shared()); }
        Ok(receivers)
    }

    /// Completely discarded groups retire once at the actual common
    /// discard event; no lexical slot is installed for any result lane.
    fn verify_group_discarded_at(
        &self, local: &LocalOriginFacts, producer: usize, selected: usize,
        endpoint: super::ownership_origins::Point,
    ) -> Result<(), OpenReleaseSchedule> {
        if self.returned_alias_outputs.as_slice() == [selected] { return Ok(()); }
        let shared = || OpenReleaseSchedule::SharedReturnedBacking { outputs: self.returned_alias_outputs.clone() };
        if self.returned_alias_outputs.first() != Some(&selected) {
            return Err(shared());
        }
        let mut discarded = BTreeSet::new();
        for row in local.transfers.iter().filter(|row| row.producer == producer && row.projection != selected
            && self.returned_alias_outputs.binary_search(&row.projection).is_ok())
        {
            if !matches!(&row.target, TransferTarget::DiscardedOutput { .. })
                || row.commit != endpoint
                || !discarded.insert(row.projection) {
                return Err(shared());
            }
        }
        if discarded.len() + 1 != self.returned_alias_outputs.len() { return Err(shared()); }
        Ok(())
    }

    fn exact_optional_result(&self) -> Result<bool, OpenReleaseSchedule> {
        if self.owns_on_all_normal_returns { return Ok(false); }
        if let [AnchoredHandoff { guard: ReleaseGuard::MaterializedAt(_), .. }] = self.returned_owner.as_slice() {
            return Ok(true);
        }
        Err(OpenReleaseSchedule::NoBranchPartition)
    }
}

pub(super) fn local_owner_handoff(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
    placement: Placement,
    output: usize,
) -> Result<PlannedOwnerHandoff, OpenReleaseSchedule> {
    let mut inputs = ReleaseInputs::new(local, observed);
    let route = ownership_resources::standard_owner_handoff(&mut inputs, placement, output)
        .map_err(OpenReleaseSchedule::Route)?;
    let ports = local.resource_ports();
    let allocation = ports.bindings.get(placement.receiver).ok_or(OpenReleaseSchedule::MissingAnchor)?;
    let allocator = transported_allocator(local, ports, placement, route.returned_allocator_version)?;
    let mut plan = anchor_owner_handoff(local, ports, allocation, route, None)?;
    plan.returned_allocator = allocator;
    Ok(plan)
}

pub(super) fn local_reference_owner_handoff(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
    placement: Placement,
    output: usize,
) -> Result<PlannedOwnerHandoff, OpenReleaseSchedule> {
    let mut inputs = ReleaseInputs::new(local, observed);
    let route = ownership_resources::standard_reference_handoff(&mut inputs, placement, output)
        .map_err(OpenReleaseSchedule::Route)?;
    let ports = local.resource_ports();
    let allocation = ports.bindings.get(placement.receiver).ok_or(OpenReleaseSchedule::MissingAnchor)?;
    let binding = &local.bindings[placement.receiver];
    let birth = binding.success_edge.filter(|&edge| edge == placement.materialization);
    let allocator = transported_allocator(local, ports, placement, route.returned_allocator_version)?;
    let mut plan = anchor_owner_handoff(local, ports, allocation, route, birth)?;
    let acquired = edge_anchor(local, placement.materialization)?;
    if plan.requires_original_base() {
        plan.original_backing = Some(OriginalBacking {
            resource: allocation.clone(), acquired, ty: binding.ty.clone(),
        });
    }
    plan.returned_allocator = allocator;
    Ok(plan)
}

fn transported_allocator(
    local: &LocalOriginFacts, ports: &ResourcePorts, placement: Placement,
    version: Option<ownership_resources::AllocatorVersion>,
) -> Result<Option<TransportedAllocator>, OpenReleaseSchedule> {
    let binding = local.bindings.get(placement.receiver).ok_or(OpenReleaseSchedule::MissingAnchor)?;
    match (&binding.allocator, version) {
        (Some(allocator), Some(version)) if local.bindings.get(version.binding)
            .is_some_and(|owner| owner.install == version.installed_at) => {
            let owner = ports.bindings.get(version.binding).cloned().ok_or(OpenReleaseSchedule::MissingAnchor)?;
            let acquired = edge_anchor(local, placement.materialization)?;
            let captured_callback = local.capture_allocator(allocator, acquired, placement.materialization)?;
            Ok(Some(TransportedAllocator { owner, captured_callback }))
        }
        (None, None) => Ok(None),
        _ => Err(OpenReleaseSchedule::MissingAnchor),
    }
}

pub(super) fn formal_owner_schedule(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
    position: usize,
    publish: Option<usize>,
) -> Result<PlannedOwnerHandoff, OpenReleaseSchedule> {
    let mut inputs = ReleaseInputs::new(local, observed);
    let route = ownership_resources::standard_formal_route(&mut inputs, position, publish)
        .map_err(OpenReleaseSchedule::Route)?;
    let ports = local.resource_ports();
    let allocation = ports.formals.get(position).ok_or(OpenReleaseSchedule::MissingAnchor)?;
    anchor_owner_handoff(local, ports, allocation, route, None)
}

fn anchor_owner_handoff(
    local: &LocalOriginFacts,
    ports: &ResourcePorts,
    allocation: &ResourcePort,
    mut route: LocalReleaseRoute,
    materialized_at: Option<usize>,
) -> Result<PlannedOwnerHandoff, OpenReleaseSchedule> {
    let returned_addresses = std::mem::take(&mut route.returned_addresses);
    let returned_alias_outputs = std::mem::take(&mut route.returned_alias_outputs);
    let output = route.published;
    let rows = &route.obligations;
    let returned_owner = rows.handoffs.iter().map(|row| {
        let guard = if !rows.conditional_handoffs.contains(row) {
            ReleaseGuard::ProvenLive
        } else if let Some(birth) = materialized_at.filter(|_| ports.holder(row.holder.0) == Some(allocation)) {
            ReleaseGuard::MaterializedAt(edge_anchor(local, birth)?)
        } else {
            let partition = rows.handoff_predecessors.get(row).ok_or(OpenReleaseSchedule::NoBranchPartition)?;
            ReleaseGuard::Predecessors(partition.iter().map(|&index| edge_anchor(local, index))
                .collect::<Result<Vec<_>, _>>()?)
        };
        Ok(AnchoredHandoff { edge: edge_anchor(local, row.edge)?, order: row.action,
            guard, allocation: allocation.clone(), output: output.ok_or(OpenReleaseSchedule::MissingAnchor)? })
    }).collect::<Result<Vec<_>, _>>()?;
    let owns_on_all_normal_returns = rows.at.get(&local.completion) ==
        Some(&BTreeSet::from([ownership_resources::State::Transferred]));
    let local_releases = anchor_release_schedule(local, ports, allocation, route)?;
    Ok(PlannedOwnerHandoff { owns_on_all_normal_returns, local_releases, returned_owner,
        returned_addresses, returned_alias_outputs, original_backing: None, returned_allocator: None })
}

pub(super) fn edge_anchor(local: &LocalOriginFacts, index: usize) -> Result<SemanticFlowEdge, OpenReleaseSchedule> {
    let edge = local.graph.edges.get(index).ok_or(OpenReleaseSchedule::MissingAnchor)?;
    Ok(SemanticFlowEdge { from: local.point_anchors[edge.from.0], to: local.point_anchors[edge.to.0],
        guard: *local.edge_guards.get(index).ok_or(OpenReleaseSchedule::MissingAnchor)? })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AnchoredFieldRelease {
    pub(super) field: ResourcePort,
    pub(super) holder: FieldBackingHolder,
    pub(super) edge: SemanticFlowEdge,
    pub(super) order: usize,
    pub(super) predecessor_partition: Option<Vec<SemanticFlowEdge>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum FieldBackingHolder {
    Installed(super::ownership_subplaces::Path),
    Saved { snapshot: SemanticFlowPoint, source: super::ownership_subplaces::Path },
}

pub(super) fn local_qualified_field_schedule(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
    placements: &[ownership_resources::FieldPlacement],
) -> Vec<Result<Vec<AnchoredFieldRelease>, OpenReleaseSchedule>> {
    if placements.is_empty() { return Vec::new(); }
    let fields = &local.resource_ports().fields;
    let mut inputs = ReleaseInputs::new(local, observed);
    placements.iter().map(|&placement| {
        let proof = ownership_resources::local_qualified_field_release(&mut inputs, placement)
            .map_err(OpenReleaseSchedule::Route)?;
        require_no_violations(local, &proof.obligations)?;
        if proof.live_terminal_owner { return Err(OpenReleaseSchedule::LiveTerminalOwner); }
        let field = fields.get(placement.qualification).ok_or(OpenReleaseSchedule::MissingAnchor)?;
        proof.obligations.release.iter().map(|row| {
            let predecessor_partition = if proof.obligations.conditional_release.contains(row) {
                let partition = proof.obligations.release_predecessors.get(row).ok_or(OpenReleaseSchedule::NoBranchPartition)?;
                Some(partition.iter().map(|&edge| edge_anchor(local, edge)).collect::<Result<Vec<_>, _>>()?)
            } else { None };
            let holder = if let Some((point, source)) = proof.snapshots.get(&row.holder) {
                FieldBackingHolder::Saved { snapshot: *local.point_anchors.get(point.0)
                    .ok_or(OpenReleaseSchedule::MissingAnchor)?, source: source.clone() }
            } else {
                FieldBackingHolder::Installed(proof.holders.get(row.holder.0)
                    .ok_or(OpenReleaseSchedule::MissingAnchor)?.clone())
            };
            Ok(AnchoredFieldRelease { field: field.clone(), holder,
                edge: edge_anchor(local, row.edge)?, order: row.action, predecessor_partition })
        }).collect::<Result<Vec<_>, _>>()
    }).collect()
}

/// A selected transfer reads the runtime-array descriptor in a live
/// installed holder. Its original backing can outlive the holder itself.
pub(super) struct AnchoredFieldPublication {
    pub(super) field: ResourcePort,
    pub(super) descriptor: super::ownership_subplaces::Path,
    pub(super) address: super::ownership_subplaces::Path,
    pub(super) allocator: ResourcePort,
    pub(super) handoffs: Vec<AnchoredHandoff>,
}

pub(super) fn qualified_element_schedule(
    local: &LocalOriginFacts, observed: &BodyObservations,
    placement: ownership_resources::FieldPlacement, output: usize,
    confined_reads: &HashSet<SemanticStorageFact>,
) -> Result<AnchoredFieldPublication, OpenReleaseSchedule> {
    let proof = ownership_resources::local_qualified_element_publication(
        &mut ReleaseInputs::new(local, observed), placement, output, confined_reads,
    ).map_err(OpenReleaseSchedule::Route)?;
    require_no_violations(local, &proof.obligations)?;
    if proof.live_terminal_owner { return Err(OpenReleaseSchedule::LiveTerminalOwner); }
    // Earlier or alternative local releases must have their own
    // projected descriptor operation; this receipt is publication only.
    if !proof.obligations.release.is_empty() {
        return Err(OpenReleaseSchedule::NoBranchPartition);
    }
    let field = local.resource_ports().fields.get(placement.qualification)
        .ok_or(OpenReleaseSchedule::MissingAnchor)?.clone();
    let (descriptor, address, version) = proof.published_descriptor.ok_or(OpenReleaseSchedule::MissingAnchor)?;
    if local.bindings.get(version.binding).is_none_or(|row| row.install != version.installed_at) {
        return Err(OpenReleaseSchedule::MissingAnchor);
    }
    let allocator = local.resource_ports().bindings.get(version.binding)
        .ok_or(OpenReleaseSchedule::MissingAnchor)?.clone();
    let handoffs = proof.obligations.handoffs.iter().map(|handoff| Ok(AnchoredHandoff {
        edge: edge_anchor(local, handoff.edge)?, order: handoff.action, guard: ReleaseGuard::ProvenLive,
        allocation: field.clone(), output,
    })).collect::<Result<Vec<_>, _>>()?;
    Ok(AnchoredFieldPublication { field, descriptor, address, allocator, handoffs })
}

/// Local region evidence is distinct from an emitter release instruction:
/// each discharge here is an authored call, associated with the exact
/// owner acquisition and only the backed members that were supplied.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AnchoredRegionProof {
    pub(super) owner: ResourcePort,
    pub(super) acquired: Vec<SemanticFlowEdge>,
    pub(super) members: Vec<(ResourcePort, SemanticFlowEdge)>,
    pub(super) authored_discharges: Vec<SemanticFlowEdge>,
    pub(super) published_owner: Option<(usize, Vec<SemanticFlowEdge>)>,
}

/// Choose only an actual whole allocator returned by this body. A
/// hidden owner token, copied descriptor, or selected indirect escape
/// uses another proof; this function cannot invent an owner result.
pub(super) fn select_local_region_publication(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
    moved: &[OwnerTransfer],
    inventory: &RegionInventory,
    version: AllocatorVersion,
) -> Result<ownership_resources::RegionPublication, OpenReleaseSchedule> {
    let region = inventory.demands.get(&version)
        .filter(|region| region.without_individual_release)
        .ok_or(OpenReleaseSchedule::Route(PendingRoute::Escape))?;
    let owner = local.resource_ports().bindings.get(version.binding).ok_or(OpenReleaseSchedule::MissingAnchor)?;
    let mut publications = moved.iter().filter_map(|row| match row.to {
        TransferPort::Return { position } if row.from == *owner && row.projection.is_none() =>
            Some((row.taken_at, position)),
        _ => None,
    });
    let (taken, owner_output) = publications.next().ok_or(OpenReleaseSchedule::Route(PendingRoute::Escape))?;
    if publications.next().is_some() { return Err(OpenReleaseSchedule::NoBranchPartition); }
    let taken = *local.points.get(&taken).ok_or(OpenReleaseSchedule::MissingAnchor)?;
    let storage = region.members.iter().filter_map(|subject| match subject {
        RegionSubject::Binding(index) => local.bindings.get(*index).map(|row| &row.storage),
        _ => None,
    }).collect::<std::collections::HashSet<_>>();
    let direct_loans = local.sites.iter().filter_map(|site|
        matches!(&site.place.root, PlaceRoot::Storage(place) if storage.contains(place)).then_some(site.loan));
    let family = ownership_resources::region_loan_family(direct_loans, &observed.reborrow_grants);
    let mut returned_checked = BTreeMap::<ownership_resources::RegionOutputPath, BTreeSet<Loan>>::new();
    // One port can publish more than one grant on alternative incoming
    // paths. Keep its whole selected set, not just the first witness.
    for (&output, loans) in &observed.call_ports.outputs {
        let selected = loans.iter().copied().filter(|loan| family.contains(loan)).collect::<BTreeSet<_>>();
        if !selected.is_empty() { returned_checked.insert((output, Vec::new()), selected); }
    }
    for (path, loans) in observed.call_ports.projected_outputs(local) {
        let selected = loans.iter().copied().filter(|loan| family.contains(loan)).collect::<BTreeSet<_>>();
        if !selected.is_empty() {
            returned_checked.entry((path.output, path.suffix.clone())).or_default().extend(selected);
        }
    }
    Ok(ownership_resources::RegionPublication { taken, owner_output, returned_checked })
}

pub(super) fn local_region_proof(
    local: &LocalOriginFacts,
    observed: &BodyObservations,
    instance: AllocatorVersion,
    inventory: &RegionInventory,
    acquisitions: &[usize],
    members: &[Placement],
    fields: &[ownership_resources::FieldPlacement],
    scalar_placements: &[ScalarPlacement],
    published: Option<&ownership_resources::RegionPublication>,
) -> Result<AnchoredRegionProof, OpenReleaseSchedule> {
    let route = ownership_resources::local_region_lifetime(
        local, observed, instance, inventory, ownership_resources::LocalRegionPlacements {
            acquisitions, members, fields, value_only: scalar_placements,
        }, published, None, &BTreeSet::new()).map_err(OpenReleaseSchedule::Route)?;
    require_no_violations(local, &route.obligations)?;
    let ports = local.resource_ports();
    let owner = ports.bindings.get(instance.binding).ok_or(OpenReleaseSchedule::MissingAnchor)?.clone();
    let acquired = acquisitions.iter().map(|&edge| edge_anchor(local, edge)).collect::<Result<_, _>>()?;
    let mut members = members.iter().map(|row| {
        let member = ports.bindings.get(row.receiver).ok_or(OpenReleaseSchedule::MissingAnchor)?;
        Ok((member.clone(), edge_anchor(local, row.materialization)?))
    }).collect::<Result<Vec<_>, _>>()?;
    for field in fields {
        let member = ports.fields.get(field.qualification).ok_or(OpenReleaseSchedule::MissingAnchor)?;
        members.push((member.clone(), edge_anchor(local, field.materialization)?));
    }
    let authored_discharges = route.discharges.into_iter().map(|edge| edge_anchor(local, edge)).collect::<Result<_, _>>()?;
    let published_owner = if let Some(publication) = published {
        if route.obligations.handoffs.is_empty() || !route.obligations.conditional_handoffs.is_empty() {
            return Err(OpenReleaseSchedule::NoBranchPartition);
        }
        let edges = route.obligations.handoffs.iter().map(|row| edge_anchor(local, row.edge))
            .collect::<Result<Vec<_>, _>>()?;
        Some((publication.owner_output, edges))
    } else { None };
    Ok(AnchoredRegionProof { owner, acquired, members, authored_discharges, published_owner })
}

/// An owned-region transfer at a reached call is not a fresh allocation
/// and must not inherit the callee's dense holder or loan indices.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BoundOwnedRegionReturn {
    pub(super) callee: Context,
    pub(super) selected: SemanticFlowPoint,
    pub(super) executed: SemanticFlowPoint,
    pub(super) published_at: Vec<SemanticFlowEdge>,
    pub(super) receiver: ResourcePort,
    receiver_version: AllocatorVersion,
    receiver_edges: Vec<usize>,
    member_loans: BTreeSet<Loan>,
    pub(super) installed_at: Vec<SemanticFlowEdge>,
    pub(super) member_outputs: Vec<ownership_resources::RegionOutputPath>,
}

impl OwnershipDerivation<'_> {
    pub(super) fn bind_owned_region_return(
        &self,
        caller: &Context,
        selected: SemanticFlowPoint,
        version: AllocatorVersion,
        placements: ownership_resources::LocalRegionPlacements<'_>,
    ) -> Result<BoundOwnedRegionReturn, OpenReleaseSchedule> {
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(caller) else {
            return Err(OpenReleaseSchedule::MissingAnchor);
        };
        let mut calls = observed.reachable_calls.iter().filter_map(|&i| {
            let typed = &local.calls[i].invocation;
            (typed.selection == selected).then_some((i, typed))
        });
        let (invocation, call) = calls.next().ok_or(OpenReleaseSchedule::MissingAnchor)?;
        if calls.next().is_some() { return Err(OpenReleaseSchedule::NoBranchPartition); }
        let callee = self.unique_observed_callee(caller, invocation)
            .map_err(|_| OpenReleaseSchedule::MissingAnchor)?;
        let Some(BodyDerivation::Observed { local: body, observed: actions, ownership_transfers, regions, .. }) =
            self.bodies.get(&callee) else { return Err(OpenReleaseSchedule::MissingAnchor); };
        let publication = select_local_region_publication(body, actions, ownership_transfers, regions, version)?;
        let proof = local_region_proof(body, actions, version, regions, placements.acquisitions,
            placements.members, placements.fields, placements.value_only, Some(&publication))?;
        let (output, published_at) = proof.published_owner.ok_or(OpenReleaseSchedule::MissingAnchor)?;
        let SemanticFlowPoint::Execute(SemanticNode::Expression(producer)) = call.execution else {
            return Err(OpenReleaseSchedule::MissingAnchor);
        };
        let mut uses = local.transfers.iter().filter(|row| row.producer == producer && row.projection == output);
        let receiver = uses.next().ok_or(OpenReleaseSchedule::Route(PendingRoute::Escape))?;
        if uses.next().is_some() { return Err(OpenReleaseSchedule::NoBranchPartition); }
        let TransferTarget::Binding(storage) = &receiver.target else {
            return Err(OpenReleaseSchedule::Route(PendingRoute::Escape));
        };
        let (index, binding) = local.bindings.iter().enumerate()
            .find(|(_, site)| site.install == receiver.commit && &site.storage == storage)
            .ok_or(OpenReleaseSchedule::MissingAnchor)?;
        // The callee has already handed out a live region. A fallible
        // receiving storage attempt would need an explicit failure-edge
        // owner; simply not acquiring at that edge would lose it.
        if binding.failure_edge.is_some() || binding.success_edge.is_some() || binding.allocator.is_some() {
            return Err(OpenReleaseSchedule::Route(PendingRoute::UnknownPlacement));
        }
        let receiver_version = AllocatorVersion { binding: index, installed_at: binding.install };
        let receive = local.resource_ports().bindings.get(index).ok_or(OpenReleaseSchedule::MissingAnchor)?.clone();
        let got = *local.points.get(&call.execution).ok_or(OpenReleaseSchedule::MissingAnchor)?;
        let topology = local.topology();
        if topology.reachable_avoiding(local.graph.entry, binding.install, &[got]) {
            return Err(OpenReleaseSchedule::NoBranchPartition);
        }
        let receiver_edges = local.graph.edges.iter().enumerate().filter(|(_, edge)|
            edge.from == binding.install)
            .map(|(i, _)| i).collect::<Vec<_>>();
        let installed_at = receiver_edges.iter().map(|&i| edge_anchor(local, i)).collect::<Result<Vec<_>, _>>()?;
        if installed_at.is_empty() { return Err(OpenReleaseSchedule::MissingAnchor); }
        let member_loans = publication.returned_checked.keys().map(|(output, suffix)| {
            let mut loans = local.call_loans.iter().filter(|row|
                row.invocation == invocation && row.output == *output
                    && row.projection.as_deref().unwrap_or_default() == suffix);
            let loan = loans.next().ok_or(OpenReleaseSchedule::MissingAnchor)?.loan;
            if loans.next().is_some() { return Err(OpenReleaseSchedule::NoBranchPartition); }
            Ok(loan)
        }).collect::<Result<BTreeSet<_>, _>>()?;
        Ok(BoundOwnedRegionReturn { callee, selected, executed: call.execution, published_at,
            receiver: receive, receiver_version, receiver_edges, member_loans, installed_at, member_outputs: publication.returned_checked.keys().cloned().collect() })
    }

    /// Validate a helper's recorded release at the actual call edge.
    /// The emitter still runs the authored call and never emits a second
    /// free_all at this location.
    pub(super) fn discharge_local_region_through_helpers(
        &self,
        caller: &Context,
        version: AllocatorVersion,
        placements: ownership_resources::LocalRegionPlacements<'_>,
        applications: &[(SemanticFlowPoint, usize)],
    ) -> Result<Vec<(BorrowedDischargeBoundary, Vec<SemanticFlowEdge>)>, OpenReleaseSchedule> {
        let Some(BodyDerivation::Observed { local, observed, regions, .. }) = self.bodies.get(caller)
            else { return Err(OpenReleaseSchedule::MissingAnchor); };
        let mut at = BTreeSet::new();
        let mut helpers = Vec::new();
        for &(selected, position) in applications {
            let boundary = self.bind_authored_borrowed_discharge(caller, selected, position)?;
            if boundary.local_version != Some(version) {
                return Err(OpenReleaseSchedule::Route(PendingRoute::UnknownHolder));
            }
            let &point = local.points.get(&boundary.invoked).ok_or(OpenReleaseSchedule::MissingAnchor)?;
            if !at.insert(point) { return Err(OpenReleaseSchedule::NoBranchPartition); }
            helpers.push((point, boundary));
        }
        let route = ownership_resources::local_region_lifetime(
            local, observed, version, regions, placements, None, None, &at)
            .map_err(OpenReleaseSchedule::Route)?;
        require_no_violations(local, &route.obligations)?;
        let mut by_call = BTreeMap::<_, Vec<_>>::new();
        for edge in route.delegated_discharges {
            by_call.entry(local.graph.edges[edge].from).or_default().push(edge_anchor(local, edge)?);
        }
        helpers.into_iter().map(|(point, boundary)| {
            let effects = by_call.remove(&point).ok_or(OpenReleaseSchedule::MissingAnchor)?;
            Ok((boundary, effects))
        }).collect()
    }

    pub(super) fn discharge_received_region(
        &self,
        caller: &Context,
        selected: SemanticFlowPoint,
        version: AllocatorVersion,
        callee_placements: ownership_resources::LocalRegionPlacements<'_>,
        caller_members: &[Placement],
        caller_fields: &[ownership_resources::FieldPlacement],
    ) -> Result<(BoundOwnedRegionReturn, Vec<SemanticFlowEdge>), OpenReleaseSchedule> {
        let handoff = self.bind_owned_region_return(caller, selected, version, callee_placements)?;
        let Some(BodyDerivation::Observed { local, observed, regions, .. }) =
            self.bodies.get(caller) else { return Err(OpenReleaseSchedule::MissingAnchor); };
        let plan = ownership_resources::local_region_lifetime(
            local, observed, handoff.receiver_version, regions, ownership_resources::LocalRegionPlacements {
                acquisitions: &handoff.receiver_edges, members: caller_members,
                fields: caller_fields, value_only: &observed.scalar_placements,
            }, None, Some(&handoff.member_loans), &BTreeSet::new()).map_err(OpenReleaseSchedule::Route)?;
        require_no_violations(local, &plan.obligations)?;
        let authored = plan.discharges.into_iter().map(|edge| edge_anchor(local, edge))
            .collect::<Result<_, _>>()?;
        Ok((handoff, authored))
    }

}

fn require_no_violations(
    local: &LocalOriginFacts,
    rows: &ownership_resources::Obligations,
) -> Result<(), OpenReleaseSchedule> {
    let mut violations = rows.edge_issues.iter().map(|row| {
        Ok(AnchoredViolation::AtEdge { edge: edge_anchor(local, row.edge)?,
            order: row.action, cause: row.problem })
    }).collect::<Result<Vec<_>, _>>()?;
    violations.extend(rows.exit_issues.iter().map(|&(point, cause)| AnchoredViolation::AtExit {
        point: local.point_anchors[point.0], cause,
    }));
    if violations.is_empty() { Ok(()) } else { Err(OpenReleaseSchedule::InvalidObligations(violations)) }
}

fn anchor_release_schedule(
    local: &LocalOriginFacts,
    ports: &ResourcePorts,
    allocation: &ResourcePort,
    route: LocalReleaseRoute,
) -> Result<Vec<AnchoredRelease>, OpenReleaseSchedule> {
    anchor_release_schedule_with_receipt(local, ports, allocation, route, None)
}

fn anchor_release_schedule_with_receipt(
    local: &LocalOriginFacts,
    ports: &ResourcePorts,
    allocation: &ResourcePort,
    route: LocalReleaseRoute,
    receipt: Option<(&ResourcePort, ReleaseGuard)>,
) -> Result<Vec<AnchoredRelease>, OpenReleaseSchedule> {
    anchor_release_schedule_with_holder(local, ports, allocation, route, receipt, None)
}

fn anchor_release_schedule_with_holder(
    local: &LocalOriginFacts,
    ports: &ResourcePorts,
    allocation: &ResourcePort,
    route: LocalReleaseRoute,
    receipt: Option<(&ResourcePort, ReleaseGuard)>,
    replacement: Option<(usize, &ResourcePort)>,
) -> Result<Vec<AnchoredRelease>, OpenReleaseSchedule> {
    let rows = &route.obligations;
    require_no_violations(local, rows)?;
    if route.terminal_states.iter().any(|state|
        matches!(state, ownership_resources::State::Owned(_) | ownership_resources::State::Rebound { .. }))
    {
        return Err(OpenReleaseSchedule::LiveTerminalOwner);
    }
    rows.release.iter().map(|row| {
        // The solver tracks the physical slot; this route installs a new
        // owner at the assignment, not at that slot's initial declaration.
        let holder = replacement.filter(|(slot, _)| *slot == row.holder.0)
            .map(|(_, holder)| holder).or_else(|| ports.holder(row.holder.0))
            .ok_or(OpenReleaseSchedule::MissingAnchor)?;
        let guard = if !rows.conditional_release.contains(row) {
            ReleaseGuard::ProvenLive
        } else if let Some((_, guard)) = receipt.as_ref().filter(|(receiving, _)| *receiving == holder) {
            guard.clone()
        } else {
            let required = rows.release_predecessors.get(row).ok_or(OpenReleaseSchedule::NoBranchPartition)?;
            ReleaseGuard::Predecessors(required.iter().map(|&edge| edge_anchor(local, edge))
                .collect::<Result<Vec<_>, _>>()?)
        };
        Ok(AnchoredRelease { edge: edge_anchor(local, row.edge)?, order: row.action, guard,
            allocation: allocation.clone(), holder: holder.clone() })
    }).collect()
}

impl LocalOriginFacts {
    pub(super) fn resource_ports(&self) -> &ResourcePorts {
        self.resource_anchors.get_or_init(|| ResourcePorts {
            by_install: std::sync::OnceLock::new(),
            bindings: self.bindings.iter().map(|site| ResourcePort::Binding {
                installed: self.point_anchors[site.install.0], receiver: site.position, storage: site.storage.clone(),
            }).collect(),
            formals: (0..self.formal_types.len()).map(|position| ResourcePort::Formal { position }).collect(),
            fields: self.qualified_fields.iter().map(|site| ResourcePort::Field {
                constructed: self.point_anchors[site.at.0], field: site.field.clone(),
            }).collect(),
            explicit: self.resource_observations.iter().map(|row| ResourcePort::Explicit {
                executed: self.point_anchors[row.point.0], intent: row.intent,
            }).collect(),
        })
    }

    pub(super) fn origin_ports(&self) -> &BTreeMap<Loan, OriginPort> {
        self.origin_anchors.get_or_init(|| {
            let local = self.sites.iter().map(|site|
                (site.loan, OriginPort::Borrow { issued: self.point_anchors[site.creation.0] }));
            let input = self.incoming_loans.iter().map(|input| {
                let origin = match &input.source {
                    IncomingSource::Parameter { position, .. } =>
                        OriginPort::Formal { position: *position, path: Vec::new() },
                    IncomingSource::ProjectedParameter(port) =>
                        OriginPort::Formal { position: port.position, path: port.suffix.clone() },
                    IncomingSource::Capture(cell) => OriginPort::Capture(cell.clone()),
                    IncomingSource::Module { storage, .. } => OriginPort::Module(storage.clone()),
                };
                (input.loan, origin)
            });
            let invoked = self.call_loans.iter().map(|port| {
                let call = &self.calls[port.invocation].invocation;
                (port.loan, OriginPort::InvocationOutput {
                    selected: call.selection, executed: call.execution,
                    position: port.output, path: port.projection.clone().unwrap_or_default(),
                })
            });
            let dynamic = self.dynamic_references.iter().zip(&self.index_ports).map(|(demand, &(_, loan))|
                (loan, OriginPort::DynamicSubplace { read_at: demand.at, indices: demand.indices.clone() }));
            local.chain(input).chain(invoked).chain(dynamic).collect()
        })
    }
}

/// A single future Build-facing derivation from its authoritative
/// entry points. Context selection reads and per-body proof reads are
/// kept separately; neither relies on a prior Check execution.
pub(super) struct OwnershipFromRoots<'p> {
    pub(super) selection_reads: SemanticReads,
    pub(super) opaque_calls: BTreeMap<super::SemanticExecutionAddress, BTreeSet<usize>>,
    pub(super) startup: Vec<StartupDispatch>,
    pub(super) analysis: OwnershipDerivation<'p>,
}

pub(super) struct OwnershipForEmission<'p> {
    pub(super) inventory_reads: SemanticReads,
    pub(super) from_roots: OwnershipFromRoots<'p>,
}

/// Single Prepare snapshot for ordinary bodies, authored startup, and
/// concrete emitter roots. Runtime knowledge is queried independently;
/// no Check verdict or second body graph supplies liveness.
pub(super) fn derive_for_emission(
    prepared: &PreparedScalarProject,
    exports: impl IntoIterator<Item = Context>,
    runtime: impl RuntimeFacts,
) -> Result<OwnershipForEmission<'_>, SelectionError> {
    let roots = ownership_contexts::build_roots(prepared, exports)?;
    let from_roots = derive_from_roots_with_runtime_facts(prepared, roots.contexts, runtime)?;
    Ok(OwnershipForEmission { inventory_reads: roots.inventory, from_roots })
}

pub(super) fn derive_from_roots(
    prepared: &PreparedScalarProject,
    roots: impl IntoIterator<Item = Context>,
    compare_indexes: impl FnMut(&Context, IndexComparison<SemanticFlowPoint>) -> IndexRelation,
    exact_index: impl FnMut(&Context, CapturedIndex) -> Option<BigInt>,
) -> Result<OwnershipFromRoots<'_>, SelectionError> {
    derive_from_roots_with_runtime_facts(prepared, roots, runtime_observer(compare_indexes, exact_index, |_, _| EdgeEvidence::Unresolved))
}

pub(super) fn derive_from_roots_with_runtime_facts(
    prepared: &PreparedScalarProject,
    roots: impl IntoIterator<Item = Context>,
    runtime: impl RuntimeFacts,
) -> Result<OwnershipFromRoots<'_>, SelectionError> {
    let selection = ownership_contexts::selected_contexts(prepared, roots)?;
    let analysis = derive_with_runtime_facts(prepared, selection.selected, runtime);
    Ok(OwnershipFromRoots { selection_reads: selection.reads,
        opaque_calls: selection.opaque_calls, startup: selection.startup, analysis })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum EdgeEvidence {
    Impossible,
    Unresolved,
}

/// Valid only for this one exact ordered corridor in the selected
/// activation. Observed does not prove aliasing; impossible never
/// certifies that all alternative histories of a loan are impossible.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CorridorEvidence {
    Observed,
    Impossible,
    Unknown,
}

pub(super) struct ConflictedCorridor {
    pub(super) witness: PreparedConflictWitness,
    pub(super) evidence: CorridorEvidence,
    pub(super) reads: Option<SemanticReads>,
}

impl OwnershipDerivation<'_> {
    pub(super) fn conflict_observer(&self, context: &Context) -> Option<OwnershipWitnesses<'_>> {
        let BodyDerivation::Observed { local, observed, .. } = self.bodies.get(context)?
            else { return None; };
        Some(OwnershipWitnesses::new(local, observed))
    }
}

impl OwnershipWitnesses<'_> {
    pub(super) fn observe_conflict_corridors(
        &mut self, request: ProofRequest, runtime: &mut impl RuntimeFacts,
    ) -> Option<(PreparedConflictSubject, Vec<ConflictedCorridor>)> {
        let subject = conflict_subject(self.local, self.observed, request)?;
        let witnesses = self.conflict(request).into_iter().map(|witness| {
            let contiguous = witness.trace.first().map_or(witness.start == subject.at, |edge|
                edge.from == witness.start)
                && witness.trace.last().is_none_or(|edge| edge.to == subject.at)
                && witness.trace.windows(2).all(|edges| edges[0].to == edges[1].from);
            let (evidence, reads) = if contiguous {
                let evidence = runtime.corridor(&self.local.context, witness.start, &witness.trace);
                (evidence, runtime.take_prepared_reads())
            } else { (CorridorEvidence::Unknown, None) };
            ConflictedCorridor { witness, evidence, reads }
        }).collect();
        Some((subject, witnesses))
    }
}

/// The batch has a real typed request per edge and may share one
/// Prepare receipt set when the provider establishes all answers in
/// one observation, instead of reexecuting the body once per edge.
pub(super) struct RuntimeEdgeObservation {
    pub(super) query: SemanticFlowEdge,
    pub(super) relation: EdgeEvidence,
    pub(super) reads: Option<Arc<SemanticReads>>,
}

/// Independent Build-local observations over the same typed program.
/// No method accepts, runs, or consumes a wosy check verdict.
pub(super) trait RuntimeFacts {
    fn compare_indexes(&mut self, context: &Context, row: IndexComparison<SemanticFlowPoint>) -> IndexRelation;
    fn exact_index(&mut self, _context: &Context, _row: CapturedIndex) -> Option<BigInt> { None }

    fn edge(&mut self, _context: &Context, _edge: SemanticFlowEdge) -> EdgeEvidence {
        EdgeEvidence::Unresolved
    }

    fn observe_edges(&mut self, context: &Context, rows: &[SemanticFlowEdge])
        -> Vec<RuntimeEdgeObservation>
    {
        rows.iter().map(|&query| {
            let relation = self.edge(context, query);
            RuntimeEdgeObservation { query, relation, reads: self.take_prepared_reads().map(Arc::new) }
        }).collect()
    }

    fn corridor(
        &mut self, _context: &Context, _start: SemanticFlowPoint, _edges: &[SemanticFlowEdge],
    ) -> CorridorEvidence {
        CorridorEvidence::Unknown
    }

    /// Consume only the reads produced by the immediately previous
    /// request. Test providers may have no Prepare receipts; such rows
    /// do not establish a reusable dependency.
    fn take_prepared_reads(&mut self) -> Option<SemanticReads> { None }
}

/// Observed evidence, including unresolved replies. This records what
/// Ownership read, not independent validation of the producer's proof.
/// Persistence must bind the real producer receipts and stable anchors.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum RuntimeEvidence {
    Indexes { query: IndexComparison<SemanticFlowPoint>, relation: IndexRelation },
    CapturedIndex { query: CapturedIndex, value: Option<BigInt> },
    Edge { query: SemanticFlowEdge, relation: EdgeEvidence },
}

#[derive(Debug)]
pub(super) struct RuntimeObservation {
    pub(super) result: RuntimeEvidence,
    pub(super) reads: Option<Arc<SemanticReads>>,
}

#[derive(Default)]
struct RuntimeBodyReads {
    rows: Vec<RuntimeObservation>,
    pair: HashMap<IndexComparison<SemanticFlowPoint>, IndexRelation>,
}

struct ObservedRuntime<R> {
    runtime: R,
    bodies: BTreeMap<Context, RuntimeBodyReads>,
}

impl<R: RuntimeFacts> RuntimeFacts for ObservedRuntime<R> {
    fn compare_indexes(&mut self, context: &Context, query: IndexComparison<SemanticFlowPoint>) -> IndexRelation {
        let reads = self.bodies.entry(context.clone()).or_default();
        if let Some(&relation) = reads.pair.get(&query).or_else(|| reads.pair.get(&IndexComparison {
            at: query.at, left: query.right, right: query.left,
        })) { return relation; }
        let relation = self.runtime.compare_indexes(context, query);
        reads.pair.insert(query, relation);
        reads.rows.push(RuntimeObservation { result: RuntimeEvidence::Indexes { query, relation },
            reads: self.runtime.take_prepared_reads().map(Arc::new) });
        relation
    }

    fn exact_index(&mut self, context: &Context, query: CapturedIndex) -> Option<BigInt> {
        let value = self.runtime.exact_index(context, query);
        let reads = self.runtime.take_prepared_reads().map(Arc::new);
        self.bodies.entry(context.clone()).or_default().rows.push(RuntimeObservation {
            result: RuntimeEvidence::CapturedIndex { query, value: value.clone() }, reads,
        });
        value
    }

    fn observe_edges(&mut self, context: &Context, queries: &[SemanticFlowEdge])
        -> Vec<RuntimeEdgeObservation>
    {
        let answers = self.runtime.observe_edges(context, queries);
        if answers.len() != queries.len() || answers.iter().zip(queries).any(|(answer, query)| answer.query != *query) {
            return Vec::new();
        }
        let rows = &mut self.bodies.entry(context.clone()).or_default().rows;
        rows.extend(answers.iter().map(|answer| RuntimeObservation {
            result: RuntimeEvidence::Edge { query: answer.query, relation: answer.relation },
            reads: answer.reads.clone(),
        }));
        answers
    }
}

/// The canonical Symbolic runtime observation can supply these operations
/// without importing its check engine or the backend into Ownership.
pub(super) fn runtime_observer(
    indexes: impl FnMut(&Context, IndexComparison<SemanticFlowPoint>) -> IndexRelation,
    exact_index: impl FnMut(&Context, CapturedIndex) -> Option<BigInt>,
    edge: impl FnMut(&Context, SemanticFlowEdge) -> EdgeEvidence,
) -> impl RuntimeFacts {
    RuntimeObserver { indexes, exact_index, edge }
}

struct RuntimeObserver<I, L, E> {
    indexes: I,
    exact_index: L,
    edge: E,
}

impl<I, L, E> RuntimeFacts for RuntimeObserver<I, L, E>
where
    I: FnMut(&Context, IndexComparison<SemanticFlowPoint>) -> IndexRelation,
    L: FnMut(&Context, CapturedIndex) -> Option<BigInt>,
    E: FnMut(&Context, SemanticFlowEdge) -> EdgeEvidence,
{
    fn compare_indexes(&mut self, context: &Context, row: IndexComparison<SemanticFlowPoint>) -> IndexRelation {
        (self.indexes)(context, row)
    }

    fn exact_index(&mut self, context: &Context, row: CapturedIndex) -> Option<BigInt> {
        (self.exact_index)(context, row)
    }

    fn edge(&mut self, context: &Context, edge: SemanticFlowEdge) -> EdgeEvidence {
        (self.edge)(context, edge)
    }
}

/// Derive ownership only for the authoritative selected contexts. An
/// unresolved imported target does not make this query manufacture a
/// specialization or scan arbitrary function bodies of the same shape.
pub(super) fn derive(
    prepared: &PreparedScalarProject,
    selected: impl IntoIterator<Item = Context>,
    compare_indexes: impl FnMut(&Context, IndexComparison<SemanticFlowPoint>) -> IndexRelation,
) -> OwnershipDerivation<'_> {
    derive_with_exact_indices(prepared, selected, compare_indexes, |_, _| None)
}

pub(super) fn derive_with_exact_indices(
    prepared: &PreparedScalarProject,
    selected: impl IntoIterator<Item = Context>,
    compare_indexes: impl FnMut(&Context, IndexComparison<SemanticFlowPoint>) -> IndexRelation,
    exact_index: impl FnMut(&Context, CapturedIndex) -> Option<BigInt>,
) -> OwnershipDerivation<'_> {
    derive_with_runtime_facts(prepared, selected, runtime_observer(compare_indexes, exact_index, |_, _| EdgeEvidence::Unresolved))
}

pub(super) fn derive_with_runtime_facts(
    prepared: &PreparedScalarProject,
    selected: impl IntoIterator<Item = Context>,
    runtime: impl RuntimeFacts,
) -> OwnershipDerivation<'_> {
    let mut runtime = ObservedRuntime { runtime, bodies: BTreeMap::new() };
    let mut selected = selected.into_iter().collect::<BTreeSet<_>>();
    let mut pending = selected.clone();
    let mut projected = BTreeMap::<Context, Vec<ProjectedReturnDemand>>::new();
    let mut arguments = BTreeMap::<Context, Vec<ProjectedArgumentDemand>>::new();
    let mut formals = BTreeMap::<Context, Vec<super::ownership_subplaces::ProjectedInput>>::new();
    let mut links = BTreeMap::<Context, BTreeSet<(Context, usize)>>::new();
    let mut sessions = BTreeMap::new();
    let mut resolutions = BTreeMap::<Context, IndexResolutions>::new();
    let mut impossible = BTreeMap::<Context, BTreeSet<usize>>::new();
    let mut lowered = BTreeMap::new();
    while let Some(context) = pending.pop_first() {
        // Expanding the contextual leaf frontier can revisit this same
        // body. Reuse immutable Prepare reads, but keep each concrete
        // context's actual receipt set separate.
        let session = sessions.entry(context.clone()).or_insert_with(|| prepared.semantic_queries());
        let indexes = resolutions.entry(context.clone()).or_default();
        let mut local = ownership_flow::lower_origins_with_demand(
            session, &context.scope, context.instance.as_ref(),
            projected.get(&context).map(Vec::as_slice).unwrap_or_default(),
            arguments.get(&context).map(Vec::as_slice).unwrap_or_default(),
            indexes,
        );
        let mut descriptors = Vec::new();
        if let Ok(local) = &mut local {
            let excluded = impossible.entry(context.clone()).or_insert_with(|| {
                let calls = local.calls.iter().map(|call| call.invocation.execution)
                    .collect::<std::collections::HashSet<_>>();
                let candidates = local.graph.edges.iter().enumerate().filter_map(|(index, row)| {
                    if local.graph.impossible.contains(&index) { return None; }
                    let edge = SemanticFlowEdge { from: local.point_anchors[row.from.0],
                        to: local.point_anchors[row.to.0], guard: local.edge_guards[index] };
                    if edge.guard == SemanticFlowGuard::Next {
                        let SemanticFlowPoint::Execute(node) = edge.from else { return None; };
                        if !calls.contains(&edge.from) || edge.to != SemanticFlowPoint::Leave(node) {
                            return None;
                        }
                        // Only the normal continuation of this exact
                        // invocation is eligible for a nonreturn fact.
                        // Absence of proof keeps the authored edge.
                    }
                    Some((index, edge))
                }).collect::<Vec<_>>();
                let requested = candidates.iter().map(|(_, edge)| *edge).collect::<Vec<_>>();
                candidates.into_iter().zip(runtime.observe_edges(&context, &requested))
                    .filter_map(|((index, edge), answer)|
                        (answer.query == edge && answer.relation == EdgeEvidence::Impossible).then_some(index))
                    .collect()
            });
            if !excluded.is_empty() {
                std::sync::Arc::make_mut(&mut local.graph.impossible).extend(excluded.iter().copied());
            }
            if indexes.refine(local, |query| runtime.exact_index(&context, query)) {
                pending.insert(context.clone());
            }
            // A lexical construction is part of an already-selected
            // execution, including startup and concrete generic bodies.
            // Only that same instantiation is inherited; a foreign
            // generic callable is still selected by the caller/Build.
            for closure in &local.closures {
                if let Ok(child) = Context::validated(&closure.construction.invocation_root, context.instance.as_ref()) {
                    if selected.insert(child.clone()) {
                        pending.insert(child);
                    }
                }
            }
            descriptors = observe_descriptors(local);
            let indexed = descriptors.iter().filter_map(|row| match row.demand {
                DescriptorDemand::Invocation { index } => Some((index, row)),
                _ => None,
            }).collect::<HashMap<_, _>>();
            let inputs = formals.entry(context.clone()).or_default();
            for formal in &local.projected_formal_inputs {
                if !inputs.contains(formal) {
                    inputs.push(formal.clone());
                }
            }
            for (invocation, _) in local.calls.iter().enumerate() {
                let descriptor = indexed.get(&invocation).copied();
                let (targets, _) = ownership_summaries::invocation_targets(
                    local, &context, invocation, descriptor,
                );
                for target in targets.into_iter().filter(|target| selected.contains(target)) {
                    links.entry(target.clone()).or_default().insert((context.clone(), invocation));
                    for port in local.projected_call_outputs.iter().filter(|port| port.invocation == invocation) {
                        let demand = ProjectedReturnDemand { output: port.output, suffix: port.suffix.clone() };
                        let needed = projected.entry(target.clone()).or_default();
                        if !needed.contains(&demand) {
                            needed.push(demand);
                            pending.insert(target.clone());
                        }
                    }
                    for formal in formals.get(&target).into_iter().flatten() {
                        push_argument(&mut arguments, &mut pending, &context, invocation, formal);
                    }
                }
            }
            for (caller, invocation) in links.get(&context).into_iter().flatten() {
                for formal in formals.get(&context).into_iter().flatten() {
                    push_argument(&mut arguments, &mut pending, caller, *invocation, formal);
                }
            }
        }
        lowered.insert(context, (local, descriptors));
    }
    let mut bodies = BTreeMap::new();
    for (context, (local, descriptors)) in lowered {
        let reads = sessions.remove(&context).expect("lowered context has its own Prepare receipt set").finish();
        let result = match local {
            Ok(local) => {
                let observed = ownership_flow::observe_body_with_descriptors(&local, descriptors, |row| {
                    let capture = |operand| {
                        let SemanticNode::Expression(_) = operand else { return None; };
                        let completed = SemanticFlowPoint::Leave(operand);
                        local.points.contains_key(&completed).then_some((completed, operand))
                    };
                    let (Some(&at), Some(left), Some(right)) =
                        (local.point_anchors.get(row.at.0), capture(row.left.1), capture(row.right.1)) else {
                        return IndexRelation::Unknown;
                    };
                    // Runtime Symbolic must compare the value observed
                    // when each expression completed, not the current
                    // storage denoted by the original index expression.
                    runtime.compare_indexes(&context, IndexComparison { at, left, right })
                });
                let regions = ownership_resources::region_demands(&local, &observed);
                let ownership_transfers = ownership_transfers(&local, &observed);
                let environments = ownership_environment::ownership_environments(&local, &observed);
                let borrowed_region_returns = borrowed_region_returns(&local, &observed, &regions, &ownership_transfers);
                let (proof_requests, satisfied_access_authority) = proof_requests(&local, &observed, &regions);
                let direct_assignment_issues = direct_assignment_issues(&local,
                    |request| runtime.compare_indexes(&context, request));
                BodyDerivation::Observed { reads, local, observed, regions, borrowed_region_returns, ownership_transfers,
                    environments, proof_requests, direct_assignment_issues, satisfied_access_authority }
            }
            Err(missing) => BodyDerivation::Open { reads, missing },
        };
        bodies.insert(context, result);
    }
    let available = bodies.iter().filter_map(|(context, result)| match result {
        BodyDerivation::Observed { local, observed, .. } => Some((context.clone(), (local, observed))),
        BodyDerivation::Open { .. } => None,
    }).collect();
    let topology = ownership_summaries::summary_topology(&available);
    let returns = ownership_summaries::summarize_calls(&available, &topology, PortLens::Lifetime);
    let returned_grants = ownership_summaries::summarize_calls(&available, &topology, PortLens::Grant);
    let reached_descriptors = ownership_descriptor_summary::reached_providers(&available);
    let referent_effects = ownership_effects::summarize(&available, &returned_grants, &topology, &reached_descriptors);
    let borrowed_region_calls = bind_borrowed_region_calls(&bodies);
    let runtime_evidence = runtime.bodies.into_iter().map(|(context, body)| (context, body.rows)).collect();
    let mut analysis = OwnershipDerivation { prepared, region_effects: RegionEffectMemo::default(), bodies, returns: returns.scalar, projected_returns: returns.projected,
        reached_descriptors, returned_grants, referent_effects, borrowed_region_calls, runtime_evidence };
    ownership_environment::record_confined_descriptor_passes(&mut analysis);
    analysis
}

/// These demands identify the evaluated actual argument and the callee's
/// formal suffix. An opaque target never introduces one.
fn push_argument(
    arguments: &mut BTreeMap<Context, Vec<ProjectedArgumentDemand>>,
    pending: &mut BTreeSet<Context>,
    caller: &Context,
    invocation: usize,
    formal: &super::ownership_subplaces::ProjectedInput,
) {
    let demand = ProjectedArgumentDemand { invocation, position: formal.position,
        suffix: formal.suffix.clone() };
    let needed = arguments.entry(caller.clone()).or_default();
    if !needed.contains(&demand) {
        needed.push(demand);
        pending.insert(caller.clone());
    }
}
