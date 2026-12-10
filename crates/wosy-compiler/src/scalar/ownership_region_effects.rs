//! Authored region release effects across selected invocations. This is
//! distinct from physical placement, lifetime of the caller's backing,
//! and the (non-generating) record of an authored free_all.

use super::ownership_analysis::{edge_anchor, BodyDerivation, OpenReleaseSchedule, OwnershipDerivation, ResourcePort};
use super::ownership_prepare::ResourceIntent;
use super::ownership_resources::{self, AllocatorVersion, PendingRoute};
use super::ownership_specialization::Context;
use super::{SemanticExecutionAddress, SemanticFlowEdge, SemanticFlowPoint, SemanticInvocationTarget};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, OnceLock};

type AuthoredDischarges = Arc<[(Context, SemanticFlowEdge)]>;
type PerContext = Arc<OnceLock<Result<AuthoredDischarges, OpenReleaseSchedule>>>;

/// In-process sharing only. The owner holds the one Prepare snapshot
/// from which this memo was built. Durable reuse belongs to real query
/// receipts from its callable contexts, not this address.
#[derive(Default)]
pub(super) struct RegionEffectMemo {
    queries: Mutex<BTreeMap<(Context, usize), PerContext>>,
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
    pub(super) local_version: Option<AllocatorVersion>,
    pub(super) authored: AuthoredDischarges,
}

impl OwnershipDerivation<'_> {
    fn composed_borrowed_discharge(
        &self,
        from: &Context,
        position: usize,
    ) -> Result<AuthoredDischarges, OpenReleaseSchedule> {
        let query = {
            let mut queries = self.region_effects.queries.lock()
                .map_err(|_| OpenReleaseSchedule::Route(PendingRoute::UnresolvedRelease))?;
            Arc::clone(queries.entry((from.clone(), position)).or_default())
        };
        query.get_or_init(|| self.derive_borrowed_discharge(from, position)).clone()
    }

    /// Resolve direct forwarding of the same allocator formal through
    /// ordinary calls, including recursion. The three count classes
    /// form a monotone finite lattice at each concrete port; an empty
    /// callee outcome has no normal continuation until a real returning
    /// path supplies one. Opaque calls never supply a zero-effect proof.
    fn derive_borrowed_discharge(
        &self,
        from: &Context,
        position: usize,
    ) -> Result<AuthoredDischarges, OpenReleaseSchedule> {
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
            Ok(authored.into())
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

