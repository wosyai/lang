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
use super::ownership_index::{IndexResolutions, LiteralIndexComparison};
use super::ownership_origins::{Candidate, Loan, Origins, WitnessBirth};
use super::ownership_prepare::{IndexComparison, IndexRelation, PlaceRoot, ResourceIntent};
use super::ownership_resources::{self, AllocatorVersion, ArgumentDeparture, LocalReleaseRoute, PendingRoute, Placement, RegionInventory, RegionSubject, ReleaseInputs, ScalarPlacement, Violation};
use super::ownership_specialization::Context;
use super::ownership_summaries::{self, PortLens, SummaryReturns, SummarySource};
use super::{PreparedScalarProject, SemanticCaptureFact, SemanticExecutionAddress, SemanticFlowEdge, SemanticFlowGuard, SemanticFlowPoint, SemanticInvocationTarget, SemanticLocalSlot, SemanticNode, SemanticOperandRole, SemanticProjection, SemanticReads, SemanticStorageFact, SemanticType};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub(super) enum BodyDerivation {
    Observed {
        reads: SemanticReads,
        local: LocalOriginFacts,
        observed: BodyObservations,
        scalar_placements: Vec<ScalarPlacement>,
        regions: RegionInventory,
        borrowed_region_returns: Vec<BorrowedRegionReturn>,
        ownership_transfers: Vec<OwnerTransfer>,
        environments: Vec<LexicalOwnerPlan>,
        proof_requests: Vec<ProofRequest>,
        satisfied_access_authority: Vec<SatisfiedAccessAuthority>,
    },
    Open {
        reads: SemanticReads,
        missing: LoweringError,
    },
}

pub(super) struct OwnershipDerivation<'p> {
    pub(super) prepared: &'p PreparedScalarProject,
    pub(super) bodies: BTreeMap<Context, BodyDerivation>,
    pub(super) returns: BTreeMap<(Context, usize), BTreeSet<SummarySource>>,
    pub(super) reached_descriptors: BTreeMap<DescriptorPort, BTreeSet<Provider>>,
    pub(super) returned_grants: SummaryReturns,
    pub(super) referent_effects: EffectSummaries,
    pub(super) borrowed_region_calls: BTreeMap<Context, Vec<BoundBorrowedRegionReturn>>,
    pub(super) runtime_evidence: BTreeMap<Context, Vec<RuntimeEvidence>>,
    pub(super) projected_returns: BTreeMap<(Context, usize, Vec<super::ownership_subplaces::Segment>), BTreeSet<SummarySource>>,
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
    Formal { position: usize },
    ReturnedBacking { executed: SemanticFlowPoint, output: usize },
    Field { constructed: SemanticFlowPoint, field: SemanticProjection },
    Explicit { executed: SemanticFlowPoint, intent: ResourceIntent },
}

pub(super) struct ResourcePorts {
    pub(super) bindings: Vec<ResourcePort>,
    pub(super) formals: Vec<ResourcePort>,
    pub(super) fields: Vec<ResourcePort>,
    pub(super) explicit: Vec<ResourcePort>,
}

impl ResourcePorts {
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
                for (&output, loans) in &observed.returns {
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

fn bind_borrowed_region_calls(
    bodies: &BTreeMap<Context, BodyDerivation>,
) -> BTreeMap<Context, Vec<BoundBorrowedRegionReturn>> {
    use ownership_resources::{ActualRegionAllocator, ActualRegionArguments};
    let mut result = BTreeMap::new();
    for (caller, body) in bodies {
        let BodyDerivation::Observed { local, observed, .. } = body else { continue; };
        let mut arguments = None;
        let mut bindings = None;
        for &index in &observed.reachable_calls {
            let call = &local.calls[index].invocation;
            let SemanticInvocationTarget::Instance(id) = &call.call.target else { continue; };
            let Ok(callee) = Context::validated(&SemanticExecutionAddress::Callable(id.template.clone()),
                (id.template.generic_arity != 0).then_some(id)) else { continue; };
            let Some(BodyDerivation::Observed { borrowed_region_returns, .. }) = bodies.get(&callee)
                else { continue; };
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

/// Counts of only the authored `free_all` effects proved to use this
/// actual formal. Completion and termination cannot be conflated:
/// caller continuation sees only completion, but final owner obligations
/// also apply to paths that actually terminate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AnchoredBorrowedRegionEffects {
    pub(super) formal: ResourcePort,
    pub(super) operations: Vec<SemanticFlowEdge>,
    pub(super) completion: BTreeSet<ownership_resources::EffectCount>,
    pub(super) termination: BTreeSet<ownership_resources::EffectCount>,
    pub(super) unresolved_releases: Vec<SemanticFlowPoint>,
    pub(super) invocations_to_compose: Vec<SemanticFlowPoint>,
}

impl OwnershipDerivation<'_> {
    pub(super) fn authored_borrowed_region_effects(
        &self,
        context: &Context,
        position: usize,
    ) -> Result<AnchoredBorrowedRegionEffects, OpenReleaseSchedule> {
        use ownership_resources::EffectCount;
        let Some(BodyDerivation::Observed { local, observed, regions, .. }) = self.bodies.get(context)
            else { return Err(OpenReleaseSchedule::MissingAnchor); };
        let formal = local.resource_ports().formals.get(position).ok_or(OpenReleaseSchedule::MissingAnchor)?.clone();
        let topology = ownership_resources::Topology::prepared(&local.graph);
        let mut counted = BTreeMap::<usize, BTreeSet<EffectCount>>::new();
        let mut resolved = BTreeSet::new();
        let mut unresolved_releases = Vec::new();
        for (&operation, &argument) in &regions.borrowed_discharges {
            if argument != position { continue; }
            let mut found_edge = false;
            for continuation in observed.resource_continuations.iter().filter(|row| row.operation == operation) {
                found_edge = true;
                counted.entry(continuation.edge).and_modify(|rows| {
                    *rows = rows.iter().map(|&count| count.then(EffectCount::Once)).collect();
                }).or_insert_with(|| BTreeSet::from([EffectCount::Once]));
            }
            if found_edge { resolved.insert(operation); }
        }
        // A different lexical allocator can still carry the incoming
        // instance through a copied descriptor. Knowing its slot does
        // not make it independent of the selected formal.
        for index in regions.unknown_releases.iter().chain(regions.by_discharge.keys())
            .filter(|index| !resolved.contains(index))
        {
            let operation = local.resource_observations.get(*index).ok_or(OpenReleaseSchedule::MissingAnchor)?;
            unresolved_releases.push(local.point_anchors[operation.point.0]);
        }
        let invoke = observed.reachable_calls.iter().filter_map(|&i| {
            let call = &local.calls[i].invocation;
            (!matches!(call.call.target, SemanticInvocationTarget::Core(_))).then_some(call.execution)
        }).collect();
        let summary = topology.counts_by_exit(&counted,
            &std::iter::once(local.completion).chain(local.terminal).collect::<Vec<_>>());
        let operations = counted.keys().map(|&edge| edge_anchor(local, edge)).collect::<Result<_, _>>()?;
        Ok(AnchoredBorrowedRegionEffects { formal, operations,
            completion: summary.get(&local.completion).cloned().unwrap_or_default(),
            termination: local.terminal.and_then(|point| summary.get(&point)).cloned().unwrap_or_default(),
            unresolved_releases, invocations_to_compose: invoke })
    }
}

/// A statically selected helper that discharges the caller's precise
/// allocator exactly once on every completed path. Applying its effect
/// still needs the caller's backing and outstanding-loan evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BorrowedDischargeBoundary {
    pub(super) callee: Context,
    pub(super) invoked: SemanticFlowPoint,
    pub(super) actual: ResourcePort,
    local_version: Option<AllocatorVersion>,
    pub(super) authored: Vec<(Context, SemanticFlowEdge)>,
}

impl OwnershipDerivation<'_> {
    /// Resolve direct forwarding of the same allocator formal through
    /// ordinary calls, including recursion. The three count classes
    /// form a monotone finite lattice at each concrete port; an empty
    /// callee outcome has no normal continuation until a real returning
    /// path supplies one. Opaque calls never supply a zero-effect proof.
    fn composed_borrowed_discharge(
        &self,
        from: &Context,
        position: usize,
    ) -> Result<Vec<(Context, SemanticFlowEdge)>, OpenReleaseSchedule> {
        use super::ownership_call_effects::{self, CountedBody, ForwardedCall};
        use ownership_resources::{ActualRegionAllocator, ActualRegionArguments, EffectCount, Topology};
        type Port = (Context, Option<usize>);
        let open = || OpenReleaseSchedule::Route(PendingRoute::UnresolvedRelease);
        let root = (from.clone(), Some(position));
        let mut pending = BTreeSet::from([root.clone()]);
        let mut bodies = BTreeMap::<Port, CountedBody<Port>>::new();
        let mut authored = Vec::new();
        while let Some(port) = pending.pop_first() {
            if bodies.contains_key(&port) { continue; }
            let Some(BodyDerivation::Observed { local, observed, regions, .. }) = self.bodies.get(&port.0)
                else { return Err(open()); };
            let topology = Topology::prepared(&local.graph);
            let reachable = topology.reachable_points();
            // The count summarizes this explicit region action only.
            // It cannot authorize unmodeled allocator transitions or
            // a helper handing out new member backing before returning.
            if !regions.borrowed_members.is_empty() || !regions.unknown_members.is_empty()
                || local.resource_observations.iter().any(|row| reachable[row.point.0]
                    && !matches!(row.intent, ResourceIntent::ReleaseAll { .. }))
                || local.places.iter().any(|row| reachable[local.points[&row.point].0]
                    && row.intent == super::ownership_prepare::AccessIntent::ExposeRawAddress)
            {
                return Err(open());
            }
            let mut effects = BTreeMap::<usize, u8>::new();
            if let Some(position) = port.1 {
                let summary = self.authored_borrowed_region_effects(&port.0, position)?;
                if !summary.unresolved_releases.is_empty() { return Err(open()); }
                for row in &observed.resource_continuations {
                    if regions.borrowed_discharges.get(&row.operation) != Some(&position) { continue; }
                    effects.entry(row.edge).and_modify(|mask| *mask = EffectCount::Multiple.bit())
                        .or_insert_with(|| EffectCount::Once.bit());
                }
                authored.extend(summary.operations.into_iter().map(|edge| (port.0.clone(), edge)));
            } else if !regions.by_discharge.is_empty() || !regions.unknown_releases.is_empty() {
                // No argument was matched. That alone does not prove
                // no release through another authority, such as a
                // global or a descriptor stored earlier.
                return Err(open());
            }
            let mut forwarded = Vec::new();
            let resolver = ActualRegionArguments::new(local, observed);
            for &index in &observed.reachable_calls {
                let call = &local.calls[index];
                let target = match &call.invocation.call.target {
                    SemanticInvocationTarget::Core(_) => continue,
                    SemanticInvocationTarget::Instance(target) => target,
                    _ => return Err(open()),
                };
                let context = Context::validated(&SemanticExecutionAddress::Callable(target.template.clone()),
                    (target.template.generic_arity != 0).then_some(target)).map_err(|_| open())?;
                let mut actuals = call.invocation.arguments.iter().filter(|(_, operand)|
                    port.1.is_some_and(|position|
                        resolver.resolve(*operand, call.invocation.execution) == ActualRegionAllocator::BorrowedFormal(position)));
                let formal = actuals.next().map(|&(formal, _)| formal);
                if actuals.next().is_some() { return Err(open()); }
                let target = (context, formal);
                let (explicit_terminal_edges, normal_edges) = topology.outgoing(call.point).iter().copied()
                    .partition(|&edge| Some(local.graph.edges[edge].to) == local.terminal);
                forwarded.push(ForwardedCall { exec: call.point, normal_edges, explicit_terminal_edges,
                    target: target.clone() });
                if !bodies.contains_key(&target) { pending.insert(target); }
            }
            bodies.insert(port, CountedBody { topology, completion: local.completion,
                terminal: local.terminal, effects, forwarded });
        }
        let results = ownership_call_effects::compose(&bodies).ok_or_else(open)?;
        if results.get(&root).is_some_and(|outcome|
            outcome.normal == BTreeSet::from([EffectCount::Once]) && outcome.terminal.is_empty())
        {
            Ok(authored)
        } else {
            Err(open())
        }
    }

    pub(super) fn bind_authored_borrowed_discharge(
        &self,
        caller: &Context,
        selected: SemanticFlowPoint,
        position: usize,
    ) -> Result<BorrowedDischargeBoundary, OpenReleaseSchedule> {
        use ownership_resources::{ActualRegionAllocator, ActualRegionArguments};
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(caller)
            else { return Err(OpenReleaseSchedule::MissingAnchor); };
        let mut invocations = observed.reachable_calls.iter().filter_map(|&index| {
            let call = &local.calls[index].invocation;
            (call.selection == selected).then_some(call)
        });
        let call = invocations.next().ok_or(OpenReleaseSchedule::MissingAnchor)?;
        if invocations.next().is_some() { return Err(OpenReleaseSchedule::NoBranchPartition); }
        let SemanticInvocationTarget::Instance(id) = &call.call.target else {
            return Err(OpenReleaseSchedule::Route(PendingRoute::UnresolvedRelease));
        };
        let callee = Context::validated(&SemanticExecutionAddress::Callable(id.template.clone()),
            (id.template.generic_arity != 0).then_some(id)).map_err(|_| OpenReleaseSchedule::MissingAnchor)?;
        let authored = self.composed_borrowed_discharge(&callee, position)?;
        let &(_, value) = call.arguments.iter().find(|(argument, _)| *argument == position)
            .ok_or(OpenReleaseSchedule::MissingAnchor)?;
        let resolver = ActualRegionArguments::new(local, observed);
        let ports = local.resource_ports();
        let (actual, local_version) = match resolver.resolve(value, call.execution) {
            ActualRegionAllocator::Local(version) => (ports.bindings.get(version.binding), Some(version)),
            ActualRegionAllocator::BorrowedFormal(position) => (ports.formals.get(position), None),
            ActualRegionAllocator::Unresolved => (None, None),
        };
        let actual = actual.ok_or(OpenReleaseSchedule::Route(PendingRoute::UnresolvedRelease))?.clone();
        Ok(BorrowedDischargeBoundary { callee, invoked: call.execution, actual, local_version, authored })
    }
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
        let site = local.calls.iter().find(|site| site.invocation.selection == selected)?;
        let SemanticInvocationTarget::Instance(id) = &site.invocation.call.target else {
            return None;
        };
        if site.invocation.call.signature.inputs.get(position).is_none() {
            return None;
        }
        let callee = Context::validated(&SemanticExecutionAddress::Callable(id.template.clone()),
            (id.template.generic_arity != 0).then_some(id)).ok()?;
        let BodyDerivation::Observed { local: receiving, .. } = self.bodies.get(&callee)? else {
            return None;
        };
        let formal = receiving.resource_ports().formals.get(position)?.clone();
        let possible_handoffs = ownership_transfers.iter().filter(|row| matches!(&row.to,
            TransferPort::Argument { selected: from, callee: SemanticInvocationTarget::Instance(target),
                position: input } if *from == selected && target == id && *input == position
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
    pub(super) receiving_backing: ResourcePort,
    pub(super) owner_handoff: PlannedOwnerHandoff,
    pub(super) receiving_releases: Vec<AnchoredRelease>,
}

impl OwnershipDerivation<'_> {
    pub(super) fn standard_returned_reference_boundary(
        &self,
        caller: &Context,
        selected: SemanticFlowPoint,
        position: usize,
        placement: Placement,
    ) -> Result<ReturnedReferenceBoundary, OpenArgumentHandoff> {
        use OpenArgumentHandoff as Open;
        let Some(BodyDerivation::Observed { local, observed: receives, .. }) = self.bodies.get(caller)
            else { return Err(Open::OpaqueCall); };
        let mut calls = local.calls.iter().enumerate().filter(|(_, row)| row.invocation.selection == selected);
        let (index, invocation) = calls.next().ok_or(Open::OpaqueCall)?;
        if calls.next().is_some() { return Err(Open::OpaqueCall); }
        let SemanticInvocationTarget::Instance(id) = &invocation.invocation.call.target
            else { return Err(Open::OpaqueCall); };
        if !matches!(invocation.invocation.call.signature.outputs.get(position),
            Some(SemanticType::CheckedReference { .. }))
        {
            return Err(Open::OpaqueCall);
        }
        let callee = Context::validated(&SemanticExecutionAddress::Callable(id.template.clone()),
            (id.template.generic_arity != 0).then_some(id)).map_err(|_| Open::OpaqueCall)?;
        let Some(BodyDerivation::Observed { local: producing, observed, .. }) = self.bodies.get(&callee)
            else { return Err(Open::OpaqueCall); };
        let executed = invocation.invocation.execution;
        let SemanticFlowPoint::Execute(SemanticNode::Expression(producer)) = executed
            else { return Err(Open::OpaqueCall); };
        let mut receivers = local.transfers.iter().filter(|row| row.producer == producer && row.projection == position);
        let transfer = receivers.next().ok_or(Open::OpaqueCall)?;
        let TransferTarget::Binding(storage) = &transfer.target else { return Err(Open::OpaqueCall); };
        if receivers.next().is_some() { return Err(Open::OpaqueCall); }
        let receiving = local.bindings.iter().position(|site| site.install == transfer.commit
            && &site.storage == storage).ok_or(Open::OpaqueCall)?;
        let receiving_binding = local.resource_ports().bindings.get(receiving).cloned()
            .ok_or(Open::Caller(OpenReleaseSchedule::MissingAnchor))?;
        let loan = local.call_loans.iter().find(|loan|
            loan.invocation == index && loan.output == position && loan.projection.is_none())
            .ok_or(Open::OpaqueCall)?;
        let reference = local.origin_ports().get(&loan.loan).cloned()
            .ok_or(Open::Caller(OpenReleaseSchedule::MissingAnchor))?;
        let owner_handoff = local_reference_owner_handoff(producing, observed, placement, position)
            .map_err(Open::Callee)?;
        if !owner_handoff.owns_on_all_normal_returns {
            return Err(Open::Callee(OpenReleaseSchedule::NoBranchPartition));
        }
        let mut input = ReleaseInputs::new(local, receives);
        let route = ownership_resources::local_imported_reference_release(&mut input, index, position, receiving)
            .map_err(|error| Open::Caller(OpenReleaseSchedule::Route(error)))?;
        let receiving_backing = ResourcePort::ReturnedBacking { executed, output: position };
        let receiving_releases = anchor_release_schedule(local, local.resource_ports(), &receiving_backing, route)
            .map_err(Open::Caller)?;
        Ok(ReturnedReferenceBoundary { caller: caller.clone(), callee, executed,
            reference, receiving_binding, receiving_backing, owner_handoff, receiving_releases })
    }
}

/// A discarded checked result still carries its already-created backing.
/// It cannot be released as a named caller binding because no such
/// binding was installed, and it never transfers to an arbitrary sibling.
pub(super) struct DiscardedReferenceBoundary {
    pub(super) callee: Context,
    pub(super) executed: SemanticFlowPoint,
    pub(super) output: usize,
    pub(super) owner_handoff: PlannedOwnerHandoff,
    pub(super) caller_releases: Vec<AnchoredRelease>,
}

impl OwnershipDerivation<'_> {
    pub(super) fn standard_discarded_returned_reference(
        &self,
        caller: &Context,
        selected: SemanticFlowPoint,
        output: usize,
        placement: Placement,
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
        let SemanticInvocationTarget::Instance(id) = &call.call.target else { return Err(Open::OpaqueCall); };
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
        let callee = Context::validated(&SemanticExecutionAddress::Callable(id.template.clone()),
            (id.template.generic_arity != 0).then_some(id)).map_err(|_| Open::OpaqueCall)?;
        let Some(BodyDerivation::Observed { local: producing, observed: source, .. }) = self.bodies.get(&callee)
            else { return Err(Open::OpaqueCall); };
        let owner_handoff = local_reference_owner_handoff(producing, source, placement, output)
            .map_err(Open::Callee)?;
        if !owner_handoff.owns_on_all_normal_returns {
            return Err(Open::Callee(OpenReleaseSchedule::NoBranchPartition));
        }
        let mut receives = ReleaseInputs::new(local, observed);
        let route = ownership_resources::local_discarded_reference_release(&mut receives, index, output, use_site.commit)
            .map_err(|why| Open::Caller(OpenReleaseSchedule::Route(why)))?;
        let allocation = ResourcePort::ReturnedBacking { executed: call.execution, output };
        let ports = ResourcePorts { bindings: vec![allocation.clone()], formals: Vec::new(),
            fields: Vec::new(), explicit: Vec::new() };
        let caller_releases = anchor_release_schedule(local, &ports, &allocation, route).map_err(Open::Caller)?;
        Ok(DiscardedReferenceBoundary { callee, executed: call.execution, output, owner_handoff, caller_releases })
    }
}

/// Backend-neutral schedule for one unescaped local allocation. This
/// deliberately does not certify unsupported bodies or decide if any
/// allocation is necessary. The same rows can drive Native64 and WASI.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AnchoredRelease {
    pub(super) edge: SemanticFlowEdge,
    pub(super) order: usize,
    pub(super) predecessor_partition: Option<Vec<SemanticFlowEdge>>,
    pub(super) allocation: ResourcePort,
    pub(super) holder: ResourcePort,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum OpenReleaseSchedule {
    Route(PendingRoute),
    InvalidObligations(Vec<AnchoredViolation>),
    LiveTerminalOwner,
    NoBranchPartition,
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
    selected.into_iter().map(|placement| {
        let plan = ownership_resources::local_release_route_with(&mut inputs, placement)
            .map_err(OpenReleaseSchedule::Route)
            .and_then(|route| {
                let allocation = ports.bindings.get(placement.receiver).ok_or(OpenReleaseSchedule::MissingAnchor)?;
                anchor_release_schedule(local, ports, allocation, route)
            });
        (placement, plan)
    }).collect()
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AnchoredHandoff {
    pub(super) edge: SemanticFlowEdge,
    pub(super) order: usize,
    pub(super) predecessor_partition: Option<Vec<SemanticFlowEdge>>,
    pub(super) allocation: ResourcePort,
    pub(super) output: usize,
}

pub(super) struct PlannedOwnerHandoff {
    /// A receipt must not materialize ownership on a normal return
    /// where the producing body never transferred the backing.
    pub(super) owns_on_all_normal_returns: bool,
    pub(super) local_releases: Vec<AnchoredRelease>,
    pub(super) returned_owner: Vec<AnchoredHandoff>,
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
    anchor_owner_handoff(local, ports, allocation, route)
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
    anchor_owner_handoff(local, ports, allocation, route)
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
    anchor_owner_handoff(local, ports, allocation, route)
}

fn anchor_owner_handoff(
    local: &LocalOriginFacts,
    ports: &ResourcePorts,
    allocation: &ResourcePort,
    route: LocalReleaseRoute,
) -> Result<PlannedOwnerHandoff, OpenReleaseSchedule> {
    let output = route.published;
    let rows = &route.obligations;
    let returned_owner = rows.handoffs.iter().map(|row| {
        let predecessor_partition = if rows.conditional_handoffs.contains(row) {
            let partition = rows.handoff_predecessors.get(row).ok_or(OpenReleaseSchedule::NoBranchPartition)?;
            Some(partition.iter().map(|&index| edge_anchor(local, index)).collect::<Result<Vec<_>, _>>()?)
        } else { None };
        Ok(AnchoredHandoff { edge: edge_anchor(local, row.edge)?, order: row.action,
            predecessor_partition, allocation: allocation.clone(), output: output.ok_or(OpenReleaseSchedule::MissingAnchor)? })
    }).collect::<Result<Vec<_>, _>>()?;
    let owns_on_all_normal_returns = rows.at.get(&local.completion) ==
        Some(&BTreeSet::from([ownership_resources::State::Transferred]));
    let local_releases = anchor_release_schedule(local, ports, allocation, route)?;
    Ok(PlannedOwnerHandoff { owns_on_all_normal_returns, local_releases, returned_owner })
}

fn edge_anchor(local: &LocalOriginFacts, index: usize) -> Result<SemanticFlowEdge, OpenReleaseSchedule> {
    let edge = local.graph.edges.get(index).ok_or(OpenReleaseSchedule::MissingAnchor)?;
    Ok(SemanticFlowEdge { from: local.point_anchors[edge.from.0], to: local.point_anchors[edge.to.0],
        guard: *local.edge_guards.get(index).ok_or(OpenReleaseSchedule::MissingAnchor)? })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AnchoredFieldRelease {
    pub(super) field: ResourcePort,
    pub(super) storage: super::ownership_subplaces::Path,
    pub(super) edge: SemanticFlowEdge,
    pub(super) order: usize,
    pub(super) predecessor_partition: Option<Vec<SemanticFlowEdge>>,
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
            let storage = proof.holders.get(row.holder.0).ok_or(OpenReleaseSchedule::MissingAnchor)?.clone();
            Ok(AnchoredFieldRelease { field: field.clone(), storage,
                edge: edge_anchor(local, row.edge)?, order: row.action, predecessor_partition })
        }).collect::<Result<Vec<_>, _>>()
    }).collect()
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
    for (&output, loans) in &observed.returns {
        let selected = loans.iter().copied().filter(|loan| family.contains(loan)).collect::<BTreeSet<_>>();
        if !selected.is_empty() { returned_checked.insert((output, Vec::new()), selected); }
    }
    for (path, loans) in &observed.call_ports.projected_outputs {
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
        let SemanticInvocationTarget::Instance(id) = &call.call.target else {
            return Err(OpenReleaseSchedule::Route(PendingRoute::Escape));
        };
        let callee = Context::validated(&SemanticExecutionAddress::Callable(id.template.clone()),
            (id.template.generic_arity != 0).then_some(id)).map_err(|_| OpenReleaseSchedule::MissingAnchor)?;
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
        let topology = ownership_resources::Topology::prepared(&local.graph);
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
        let Some(BodyDerivation::Observed { local, observed, regions, scalar_placements, .. }) =
            self.bodies.get(caller) else { return Err(OpenReleaseSchedule::MissingAnchor); };
        let plan = ownership_resources::local_region_lifetime(
            local, observed, handoff.receiver_version, regions, ownership_resources::LocalRegionPlacements {
                acquisitions: &handoff.receiver_edges, members: caller_members,
                fields: caller_fields, value_only: scalar_placements,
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
    let rows = &route.obligations;
    require_no_violations(local, rows)?;
    if route.terminal_states.iter().any(|state|
        matches!(state, ownership_resources::State::Owned(_) | ownership_resources::State::Rebound { .. }))
    {
        return Err(OpenReleaseSchedule::LiveTerminalOwner);
    }
    rows.release.iter().map(|row| {
        let holder = ports.holder(row.holder.0).ok_or(OpenReleaseSchedule::MissingAnchor)?;
        let predecessor_partition = if rows.conditional_release.contains(row) {
            let required = rows.release_predecessors.get(row).ok_or(OpenReleaseSchedule::NoBranchPartition)?;
            Some(required.iter().map(|&edge| edge_anchor(local, edge)).collect::<Result<Vec<_>, _>>()?)
        } else { None };
        Ok(AnchoredRelease { edge: edge_anchor(local, row.edge)?, order: row.action, predecessor_partition,
            allocation: allocation.clone(), holder: holder.clone() })
    }).collect()
}

impl LocalOriginFacts {
    pub(super) fn resource_ports(&self) -> &ResourcePorts {
        self.resource_anchors.get_or_init(|| ResourcePorts {
            bindings: self.bindings.iter().map(|site| ResourcePort::Binding {
                installed: self.point_anchors[site.install.0], receiver: site.position, storage: site.storage.clone(),
            }).collect(),
            formals: match &self.root {
                SemanticExecutionAddress::Callable(row) => match &row.signature {
                    SemanticType::Callable { parameters, .. } => (0..parameters.len())
                        .map(|position| ResourcePort::Formal { position }).collect(),
                    _ => Vec::new(),
                },
                _ => Vec::new(),
            },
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
    compare_literal: impl FnMut(&Context, LiteralIndexComparison<'_>) -> IndexRelation,
) -> Result<OwnershipFromRoots<'_>, SelectionError> {
    derive_from_roots_with_runtime_facts(prepared, roots, IndexFacts { indexes: compare_indexes, literal: compare_literal })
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

/// Independent Build-local observations over the same typed program.
/// No method accepts, runs, or consumes a wosy check verdict.
pub(super) trait RuntimeFacts {
    fn compare_indexes(&mut self, context: &Context, row: IndexComparison<SemanticFlowPoint>) -> IndexRelation;
    fn compare_literal(&mut self, context: &Context, row: LiteralIndexComparison<'_>) -> IndexRelation;

    fn edge(&mut self, _context: &Context, _edge: SemanticFlowEdge) -> EdgeEvidence {
        EdgeEvidence::Unresolved
    }
}

/// Observed evidence, including unresolved replies. This records what
/// Ownership read, not independent validation of the producer's proof.
/// Persistence must bind the real producer receipts and stable anchors.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum RuntimeEvidence {
    Indexes { query: IndexComparison<SemanticFlowPoint>, relation: IndexRelation },
    Literal { at: SemanticFlowPoint, captured: (SemanticFlowPoint, SemanticNode),
        value: BigInt, relation: IndexRelation },
    Edge { query: SemanticFlowEdge, relation: EdgeEvidence },
}

#[derive(Default)]
struct RuntimeBodyReads {
    rows: Vec<RuntimeEvidence>,
    pair: HashMap<IndexComparison<SemanticFlowPoint>, IndexRelation>,
    literal: HashMap<(SemanticFlowPoint, (SemanticFlowPoint, SemanticNode), BigInt), IndexRelation>,
}

struct ObservedRuntime<R> {
    runtime: R,
    bodies: BTreeMap<Context, RuntimeBodyReads>,
}

impl<R: RuntimeFacts> RuntimeFacts for ObservedRuntime<R> {
    fn compare_indexes(&mut self, context: &Context, query: IndexComparison<SemanticFlowPoint>) -> IndexRelation {
        let reads = self.bodies.entry(context.clone()).or_default();
        if let Some(&relation) = reads.pair.get(&query) { return relation; }
        let relation = self.runtime.compare_indexes(context, query);
        reads.pair.insert(query, relation);
        reads.rows.push(RuntimeEvidence::Indexes { query, relation });
        relation
    }

    fn compare_literal(&mut self, context: &Context, query: LiteralIndexComparison<'_>) -> IndexRelation {
        let reads = self.bodies.entry(context.clone()).or_default();
        let key = (query.at, query.captured, query.literal.clone());
        if let Some(&relation) = reads.literal.get(&key) { return relation; }
        let relation = self.runtime.compare_literal(context, query);
        let (at, captured, value) = key.clone();
        reads.literal.insert(key, relation);
        reads.rows.push(RuntimeEvidence::Literal { at, captured, value, relation });
        relation
    }

    fn edge(&mut self, context: &Context, query: SemanticFlowEdge) -> EdgeEvidence {
        let relation = self.runtime.edge(context, query);
        self.bodies.entry(context.clone()).or_default().rows.push(RuntimeEvidence::Edge { query, relation });
        relation
    }
}

struct IndexFacts<I, L> {
    indexes: I,
    literal: L,
}

impl<I, L> RuntimeFacts for IndexFacts<I, L>
where
    I: FnMut(&Context, IndexComparison<SemanticFlowPoint>) -> IndexRelation,
    L: FnMut(&Context, LiteralIndexComparison<'_>) -> IndexRelation,
{
    fn compare_indexes(&mut self, context: &Context, row: IndexComparison<SemanticFlowPoint>) -> IndexRelation {
        (self.indexes)(context, row)
    }

    fn compare_literal(&mut self, context: &Context, row: LiteralIndexComparison<'_>) -> IndexRelation {
        (self.literal)(context, row)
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
    derive_with_index_literals(prepared, selected, compare_indexes, |_, _| IndexRelation::Unknown)
}

pub(super) fn derive_with_index_literals(
    prepared: &PreparedScalarProject,
    selected: impl IntoIterator<Item = Context>,
    compare_indexes: impl FnMut(&Context, IndexComparison<SemanticFlowPoint>) -> IndexRelation,
    compare_literal: impl FnMut(&Context, LiteralIndexComparison<'_>) -> IndexRelation,
) -> OwnershipDerivation<'_> {
    derive_with_runtime_facts(prepared, selected, IndexFacts { indexes: compare_indexes, literal: compare_literal })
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
        if let Ok(local) = &mut local {
            let excluded = impossible.entry(context.clone()).or_insert_with(|| {
                local.graph.edges.iter().enumerate().filter_map(|(index, row)| {
                    let guard = local.edge_guards[index];
                    if guard == SemanticFlowGuard::Next || local.graph.impossible.contains(&index) {
                        return None;
                    }
                    let edge = SemanticFlowEdge { from: local.point_anchors[row.from.0],
                        to: local.point_anchors[row.to.0], guard };
                    (runtime.edge(&context, edge) == EdgeEvidence::Impossible).then_some(index)
                }).collect()
            });
            if !excluded.is_empty() {
                std::sync::Arc::make_mut(&mut local.graph.impossible).extend(excluded.iter().copied());
            }
            if indexes.refine(local, |query| runtime.compare_literal(&context, query)) {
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
            let descriptors = observe_descriptors(local);
            let inputs = formals.entry(context.clone()).or_default();
            for formal in &local.projected_formal_inputs {
                if !inputs.contains(formal) {
                    inputs.push(formal.clone());
                }
            }
            for (invocation, _) in local.calls.iter().enumerate() {
                let descriptor = descriptors.iter().find(|row| matches!(row.demand,
                    DescriptorDemand::Invocation { index } if index == invocation));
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
        lowered.insert(context, local);
    }
    let mut bodies = BTreeMap::new();
    for (context, local) in lowered {
        let reads = sessions.remove(&context).expect("lowered context has its own Prepare receipt set").finish();
        let result = match local {
            Ok(local) => {
                let observed = ownership_flow::observe_body_anchored(&local, |row| {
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
                let scalar_placements = ownership_resources::scalar_placements(&local, &observed);
                let regions = ownership_resources::region_demands(&local, &observed);
                let ownership_transfers = ownership_transfers(&local, &observed);
                let environments = ownership_environment::ownership_environments(&local, &observed);
                let borrowed_region_returns = borrowed_region_returns(&local, &observed, &regions, &ownership_transfers);
                let (proof_requests, satisfied_access_authority) = proof_requests(&local, &observed, &regions);
                BodyDerivation::Observed { reads, local, observed, scalar_placements, regions, borrowed_region_returns, ownership_transfers, environments, proof_requests, satisfied_access_authority }
            }
            Err(missing) => BodyDerivation::Open { reads, missing },
        };
        bodies.insert(context, result);
    }
    let available = bodies.iter().filter_map(|(context, result)| match result {
        BodyDerivation::Observed { local, observed, .. } => Some((context.clone(), (local, observed))),
        BodyDerivation::Open { .. } => None,
    }).collect();
    let returns = ownership_summaries::summarize_calls(&available, PortLens::Lifetime);
    let returned_grants = ownership_summaries::summarize_calls(&available, PortLens::Grant);
    let reached_descriptors = ownership_descriptor_summary::reached_providers(&available);
    let referent_effects = ownership_effects::summarize(&available, &returned_grants, &reached_descriptors);
    let borrowed_region_calls = bind_borrowed_region_calls(&bodies);
    let runtime_evidence = runtime.bodies.into_iter().map(|(context, body)| (context, body.rows)).collect();
    OwnershipDerivation { prepared, bodies, returns: returns.scalar, projected_returns: returns.projected,
        reached_descriptors, returned_grants, referent_effects, borrowed_region_calls, runtime_evidence }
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
