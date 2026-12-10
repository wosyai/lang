//! Typed projection of validated local allocation obligations for the
//! emitter. No AST inspection, source-span lookup, analyzer fallback,
//! or authored release replay belongs here.
use super::ownership_analysis::{self, AnchoredFieldRelease, AnchoredRegionProof, AnchoredRelease, BodyDerivation, DiscardedReferenceBoundary,
    OpenArgumentHandoff, OpenReleaseSchedule, OwnershipDerivation, PlannedArgumentHandoff, ResourcePort, ReturnedReferenceBoundary};
use super::ownership_closures::CellPlacement;
use super::ownership_environment::{refine_cell_placement, EnvironmentBoundary, EnvironmentPlacementProof};
use super::ownership_flow::LocalOriginFacts;
use super::ownership_prepare::AllocatorSelection;
use super::ownership_resources::{AllocatorVersion, FieldPlacement, PendingRoute, Placement};
use super::ownership_specialization::Context;
use super::{PreparedScalarProject, SemanticCaptureFact, SemanticFlowEdge, SemanticFlowGuard, SemanticFlowPoint, SemanticNode, SemanticProjection, SemanticType};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

fn select_field_form(
    local: &LocalOriginFacts, allocation: &LocalStoragePlan,
) -> Result<(FieldPlacement, AllocatorReceipt), OpenReleaseSchedule> {
    use OpenReleaseSchedule::MissingAnchor;
    let (LocalPlacement::Owned(edge), ResourcePort::Field { constructed, .. }) =
        (allocation.placement, &allocation.receiver) else { return Err(MissingAnchor); };
    if &edge.from != constructed { return Err(MissingAnchor); }
    let mut fields = local.resource_ports().fields.iter().enumerate().filter_map(|(index, port)|
        (port == &allocation.receiver).then_some(index));
    let qualification = fields.next().ok_or(MissingAnchor)?;
    if fields.next().is_some() { return Err(MissingAnchor); }
    let materialization = local.find_emission_edge(edge)?;
    let field = local.qualified_fields.get(qualification).ok_or(MissingAnchor)?;
    let allocator = local.capture_allocator(&field.allocator, edge, materialization)?;
    Ok((FieldPlacement { qualification, materialization }, allocator))
}

impl LocalOriginFacts {
    fn find_emission_edge(&self, edge: SemanticFlowEdge) -> Result<usize, OpenReleaseSchedule> {
        let from = *self.points.get(&edge.from).ok_or(OpenReleaseSchedule::MissingAnchor)?;
        let to = *self.points.get(&edge.to).ok_or(OpenReleaseSchedule::MissingAnchor)?;
        let mut matches = self.topology().outgoing(from).iter().copied()
            .filter(|&index| self.graph.edges[index].to == to && self.edge_guards[index] == edge.guard);
        let index = matches.next().ok_or(OpenReleaseSchedule::MissingAnchor)?;
        if matches.next().is_some() { return Err(OpenReleaseSchedule::NoBranchPartition); }
        Ok(index)
    }
    pub(super) fn capture_allocator(
        &self, selection: &AllocatorSelection, acquired: SemanticFlowEdge, materialization: usize,
    ) -> Result<AllocatorReceipt, OpenReleaseSchedule> {
        use OpenReleaseSchedule::MissingAnchor;
        let sampled_at = SemanticFlowPoint::Leave(selection.operand);
        let &sample = self.points.get(&sampled_at).ok_or(MissingAnchor)?;
        let birth = self.graph.edges[materialization].from;
        let topology = self.topology();
        if !topology.reachable_points()[sample.0]
            || topology.reachable_avoiding(self.graph.entry, birth, &[sample])
        {
            return Err(OpenReleaseSchedule::NoBranchPartition);
        }
        let callback = selection.protocol.free.clone().ok_or(
            OpenReleaseSchedule::Route(PendingRoute::UnresolvedRelease))?;
        Ok(AllocatorReceipt { sampled_at, acquired, callback })
    }

}

/// An authoritative physical placement proposed for a typed receiver.
/// Selectors address the prepared graph, not a lexical variable spelling.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum LocalPlacement {
    Value,
    FrameSlot,
    Owned(SemanticFlowEdge),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct LocalStoragePlan {
    pub(super) receiver: ResourcePort,
    pub(super) placement: LocalPlacement,
}

/// Known choices for a receiver that does not need an allocator-owned
/// identity. The second case needs an independent placement decision.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum NonAllocatingPlacement {
    Prepared(LocalStoragePlan),
    NeedsOwnerDecision(ResourcePort),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CallResultPlacement {
    pub(super) selected: SemanticFlowPoint,
    pub(super) output: usize,
    pub(super) allocation_in_callee: LocalStoragePlan,
}

/// Stage ABI requirements on the producing specialization, not on
/// whichever caller happened to consume or discard its result first.
pub(super) struct OwnerResultPlacement {
    pub(super) output: usize,
    pub(super) allocation: LocalStoragePlan,
}

pub(super) struct OwnerResultAbi<'p> {
    prepared: &'p PreparedScalarProject,
    callee: Context,
    outputs: BTreeMap<usize, std::sync::Arc<ownership_analysis::PlannedOwnerHandoff>>,
    fields: BTreeMap<usize, (QualifiedElementEmissionPlan<'p>, OwnerResultSlot)>,
}

/// The backend's selected producer, already bound to the live Prepare
/// context. Its binding address is structural; a matching name or type
/// is not enough to capture the materialization.
#[derive(Clone, Copy)]
pub(crate) struct ProjectedOwnerSite<'a> {
    prepared: &'a PreparedScalarProject,
    callee: &'a Context,
    pub(crate) output: usize,
    installed: SemanticFlowPoint,
    receiver: usize,
    pub(crate) captured_allocator: bool,
    pub(crate) presence: OwnerResultPresence,
}

impl ProjectedOwnerSite<'_> {
    pub(crate) fn producer_install(
        &self, prepared: &PreparedScalarProject, scope: &super::SemanticExecutionAddress,
        instance: Option<&super::SemanticInstanceId>,
    ) -> Option<(SemanticFlowPoint, usize)> {
        (std::ptr::eq(self.prepared, prepared) && &self.callee.scope == scope
            && self.callee.instance.as_ref() == instance).then_some((self.installed, self.receiver))
    }

    pub(crate) fn matches(
        &self, prepared: &PreparedScalarProject, scope: &super::SemanticExecutionAddress,
        instance: Option<&super::SemanticInstanceId>, installed: SemanticFlowPoint, receiver: usize,
    ) -> bool {
        self.producer_install(prepared, scope, instance) == Some((installed, receiver))
    }
}

pub(crate) struct OwnerResultTransport<'a> {
    pub(crate) lanes: Vec<(usize, OwnerResultSlot)>,
    pub(crate) projected_sites: Vec<ProjectedOwnerSite<'a>>,
    pub(crate) projected_fields: Vec<ProjectedFieldElementSite<'a>>,
}

pub(super) use super::OwnerResultSlot;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum OwnerResultPresence {
    OnEveryNormalReturn,
    SelectedByReceipt,
}

#[cfg(test)]
pub(crate) struct ProjectedBodyFixture<'p> {
    pub(crate) scope: super::SemanticExecutionAddress,
    context: Context,
    abi: OwnerResultAbi<'p>,
}

#[cfg(test)]
impl<'p> ProjectedBodyFixture<'p> {
    /// Use the real graph and placement result when validating the
    /// producer codec, not synthetic LLVM arguments or an address cast.
    pub(crate) fn derive(
        prepared: &'p PreparedScalarProject, module: usize, item: usize,
    ) -> Result<Self, String> {
        Self::derive_projected(prepared, module, item).map_err(|failure| format!("{failure:?}"))
    }

    fn derive_projected(
        prepared: &'p PreparedScalarProject, module: usize, item: usize,
    ) -> Result<Self, OpenReleaseSchedule> {
        let template = prepared.bind_emission_template(module, item, None)
            .ok_or(OpenReleaseSchedule::MissingAnchor)?;
        let scope = super::SemanticExecutionAddress::Callable(template);
        let context = Context::validated(&scope, None).map_err(|_| OpenReleaseSchedule::MissingAnchor)?;
        let analysis = ownership_analysis::derive(prepared, [context.clone()], |_, _|
            super::ownership_prepare::IndexRelation::Unknown);
        let Some(BodyDerivation::Observed { local, .. }) = analysis.bodies.get(&context)
            else { return Err(OpenReleaseSchedule::MissingAnchor); };
        let abi = analysis.owner_result_abi_for_direct_local_returns(&context, local.checked_returns.iter().map(|row| row.0))?;
        Ok(Self { scope, context, abi })
    }

    pub(crate) fn resolved(&self, prepared: &PreparedScalarProject) -> Result<OwnerResultTransport<'_>, String> {
        self.abi.transport(prepared, &self.context).map_err(|failure| format!("{failure:?}"))
    }
}


#[cfg(test)]
pub(crate) struct ProjectedDiscardFixture<'p> {
    pub(crate) body: ProjectedBodyFixture<'p>,
    discard: InvocationEmission<'p, ProjectedInvocationResult<DiscardedReferenceBoundary>>,
}

#[cfg(test)]
impl<'p> ProjectedDiscardFixture<'p> {
    pub(crate) fn derive(
        prepared: &'p PreparedScalarProject, producer: (usize, usize), caller: (usize, usize), output: usize,
    ) -> Result<Self, String> {
        let (body, analysis, caller_context, selected) = projected_call_fixture(
            prepared, producer, caller, output,
        )?;
        let ProjectedInvocationUse::Discard(discard) = analysis.projected_invocation_use(
            &caller_context, selected, output, &body.abi,
        ).map_err(|why| format!("{why:?}"))? else { return Err("fixture expected a discarded owning group".into()); };
        Ok(Self { body, discard })
    }

    pub(crate) fn specialized_caller(
        prepared: &'p PreparedScalarProject, producer: (usize, usize), caller: &super::SemanticInstanceId, output: usize,
    ) -> Result<Self, String> {
        let root = super::SemanticExecutionAddress::Callable(caller.template.clone());
        let (body, analysis, context, selected) = projected_call_fixture_in(prepared, Some(producer), root, Some(caller), output)?;
        let ProjectedInvocationUse::Discard(discard) = analysis.projected_invocation_use(&context, selected, output, &body.abi)
            .map_err(|why| format!("{why:?}"))? else { return Err("expected discarded result in selected caller".into()); };
        Ok(Self { body, discard })
    }

    pub(crate) fn startup(
        prepared: &'p PreparedScalarProject, producer: (usize, usize), module: usize, output: usize,
    ) -> Result<Self, String> {
        let source = &prepared.project().modules.get(module).ok_or("missing prepared startup module")?.source;
        let scope = super::SemanticExecutionAddress::ModuleInitialization(source.into());
        let (body, analysis, caller, selected) = projected_call_fixture_in(prepared, Some(producer), scope, None, output)?;
        let ProjectedInvocationUse::Discard(discard) = analysis.projected_invocation_use(
            &caller, selected, output, &body.abi,
        ).map_err(|why| format!("{why:?}"))? else { return Err("fixture expected a discarded startup group".into()); };
        Ok(Self { body, discard })
    }

    pub(crate) fn authorization(&self) -> Result<ProjectedDiscardEdge<'_>, String> {
        self.discard.single_release_edge().map_err(|why| format!("{why:?}"))
    }
}

#[cfg(test)]
pub(crate) struct ProjectedRetainedFixture<'p> {
    pub(crate) body: ProjectedBodyFixture<'p>,
    retained: InvocationEmission<'p, ProjectedInvocationResult<ReturnedReferenceBoundary>>,
}

#[cfg(test)]
impl<'p> ProjectedRetainedFixture<'p> {
    pub(crate) fn derive(
        prepared: &'p PreparedScalarProject, producer: (usize, usize), caller: (usize, usize), output: usize,
    ) -> Result<Self, String> {
        let (body, analysis, caller_context, selected) = projected_call_fixture(prepared, producer, caller, output)?;
        let ProjectedInvocationUse::Retain(retained) = analysis.projected_invocation_use(
            &caller_context, selected, output, &body.abi,
        ).map_err(|why| format!("{why:?}"))? else { return Err("fixture expected a retained owning group".into()); };
        Ok(Self { body, retained })
    }

    pub(crate) fn in_overload(
        prepared: &'p PreparedScalarProject, producer: (usize, usize), caller: (usize, usize), arm: usize, output: usize,
    ) -> Result<Self, String> {
        let caller = prepared.bind_emission_template(caller.0, caller.1, Some(arm))
            .ok_or("missing exact prepared receiving overload")?;
        let root = super::SemanticExecutionAddress::Callable(caller);
        let (body, analysis, caller, selected) = projected_call_fixture_in(prepared, Some(producer), root, None, output)?;
        let ProjectedInvocationUse::Retain(retained) = analysis.projected_invocation_use(
            &caller, selected, output, &body.abi,
        ).map_err(|why| format!("{why:?}"))? else { return Err("the receiving overload must retain the original backing".into()); };
        Ok(Self { body, retained })
    }

    pub(crate) fn qualified_field(
        prepared: &'p PreparedScalarProject, producer: (usize, usize), caller: (usize, usize),
        output: usize, shape: OwnerResultSlot,
    ) -> Result<Self, String> {
        let caller_context = fixture_context(prepared, caller)?;
        let expected = fixture_context(prepared, producer)?;
        let roots = ownership_analysis::derive_from_roots(prepared, [caller_context.clone()],
            |_, _| super::ownership_prepare::IndexRelation::Unknown, |_, _| None)
            .map_err(|why| format!("{why:?}"))?;
        let analysis = roots.analysis;
        let Some(BodyDerivation::Observed { local: destination, .. }) = analysis.bodies.get(&caller_context)
            else { return Err("missing prepared caller".into()); };
        let mut candidates = destination.calls.iter().enumerate().filter(|(index, _)|
            analysis.unique_observed_callee(&caller_context, *index).is_ok_and(|context| context == expected));
        let (_, call) = candidates.next().ok_or("expected one prepared producer call")?;
        if candidates.next().is_some() { return Err("field producer call is ambiguous in this fixture".into()); }
        let context = expected;
        let Some(BodyDerivation::Observed { local, .. }) = analysis.bodies.get(&context)
            else { return Err("missing field producer".into()); };
        let [site] = local.qualified_fields.as_slice() else { return Err("expected one qualified field".into()); };
        let [port] = local.resource_ports().fields.as_slice() else { return Err("expected one qualified field port".into()); };
        let [edge] = local.topology().outgoing(site.at) else { return Err("expected one field materialization continuation".into()); };
        let selected = LocalStoragePlan { receiver: port.clone(),
            placement: LocalPlacement::Owned(ownership_analysis::edge_anchor(local, *edge).map_err(|why| format!("{why:?}"))?) };
        let abi = analysis.owner_result_abi_for_qualified_element(&context, &selected, output, shape)
            .map_err(|why| format!("{why:?}"))?;
        let ProjectedInvocationUse::Retain(retained) = analysis.projected_invocation_use(
            &caller_context, call.invocation.selection, output, &abi,
        ).map_err(|why| format!("{why:?}"))? else { return Err("the chosen caller must retain the field backing".into()); };
        Ok(Self { body: ProjectedBodyFixture { scope: context.scope.clone(), context, abi }, retained })
    }

    pub(crate) fn lexical(
        prepared: &'p PreparedScalarProject, caller: super::SemanticExecutionAddress, output: usize,
    ) -> Result<Self, String> {
        let (body, analysis, caller, selected) = projected_call_fixture_in(prepared, None, caller, None, output)?;
        let ProjectedInvocationUse::Retain(retained) = analysis.projected_invocation_use(
            &caller, selected, output, &body.abi,
        ).map_err(|why| format!("{why:?}"))? else { return Err("expected the lexical owner to be retained".into()); };
        Ok(Self { body, retained })
    }

    pub(crate) fn authorization(&self) -> ProjectedRetainedReceivers<'_> {
        self.retained.retained_receivers()
    }
}

#[cfg(test)]
pub(crate) struct ProjectedRelayFixture<'p> {
    pub(crate) body: ProjectedBodyFixture<'p>,
    relay: InvocationEmission<'p, ProjectedRelay>,
}

#[cfg(test)]
impl<'p> ProjectedRelayFixture<'p> {
    pub(crate) fn derive(
        prepared: &'p PreparedScalarProject, producer: (usize, usize), caller: (usize, usize), output: usize,
    ) -> Result<Self, String> {
        let (body, analysis, caller_context, selected) = projected_call_fixture(prepared, producer, caller, output)?;
        let ProjectedInvocationUse::Relay(relay) = analysis.projected_invocation_use(
            &caller_context, selected, output, &body.abi,
        ).map_err(|why| format!("{why:?}"))? else { return Err("fixture expected a returned owning group".into()); };
        Ok(Self { body, relay })
    }

    pub(crate) fn authorization(&self) -> ProjectedRelaySite<'_> {
        self.relay.relay_site()
    }
}

fn selected_inventory<'p, 'a>(
    prepared: &'p PreparedScalarProject, producer: (usize, usize),
    callers: impl IntoIterator<Item = &'a (usize, usize)>,
) -> Result<(Context, Vec<Context>, ProjectedTransportInventory<'p>), String> {
    let callers = callers.into_iter().copied().map(|body| fixture_context(prepared, body))
        .collect::<Result<Vec<_>, _>>()?;
    selected_context_inventory(prepared, producer, callers)
}

fn fixture_context(prepared: &PreparedScalarProject, (module, item): (usize, usize)) -> Result<Context, String> {
    let template = prepared.bind_emission_template(module, item, None).ok_or("missing prepared callable")?;
    Context::validated(&super::SemanticExecutionAddress::Callable(template), None)
        .map_err(|why| format!("{why:?}"))
}

fn selected_context_inventory<'p>(
    prepared: &'p PreparedScalarProject, producer: (usize, usize), callers: Vec<Context>,
) -> Result<(Context, Vec<Context>, ProjectedTransportInventory<'p>), String> {
    let producer = fixture_context(prepared, producer)?;
    let roots = ownership_analysis::derive_from_roots(prepared, callers.iter().cloned(),
        |_, _| super::ownership_prepare::IndexRelation::Unknown, |_, _| None).map_err(|why| format!("{why:?}"))?;
    let inventory = roots.analysis.projected_transport_inventory();
    if !inventory.opaque_providers.is_empty() || inventory.producers.len() != 1 || inventory.invocations.len() != 2 {
        return Err("fixture expected two exact calls to one producer".into());
    }
    Ok((producer, callers, inventory))
}

#[cfg(test)]
pub(crate) struct ProjectedRepeatedCallFixture<'p> {
    prepared: &'p PreparedScalarProject,
    producer: Context,
    caller: Context,
    inventory: ProjectedTransportInventory<'p>,
}

#[cfg(test)]
impl<'p> ProjectedRepeatedCallFixture<'p> {
    pub(crate) fn derive(
        prepared: &'p PreparedScalarProject, producer: (usize, usize), caller: (usize, usize),
    ) -> Result<Self, String> {
        let (producer, callers, inventory) = selected_inventory(prepared, producer, &[caller])?;
        let [caller] = <[_; 1]>::try_from(callers).map_err(|_| "missing prepared caller roots")?;
        Ok(Self { prepared, producer, caller, inventory })
    }

    pub(crate) fn startup(
        prepared: &'p PreparedScalarProject, producer: (usize, usize), module: usize,
    ) -> Result<Self, String> {
        let source = &prepared.project().modules.get(module).ok_or("no prepared initializer module")?.source;
        let caller = Context::validated(&super::SemanticExecutionAddress::ModuleInitialization(source.into()), None)
            .map_err(|why| format!("{why:?}"))?;
        let (producer, callers, inventory) = selected_context_inventory(prepared, producer, vec![caller])?;
        let [caller] = <[_; 1]>::try_from(callers).map_err(|_| "missing prepared startup root")?;
        Ok(Self { prepared, producer, caller, inventory })
    }

    pub(crate) fn scope(&self) -> &super::SemanticExecutionAddress { &self.producer.scope }

    pub(crate) fn layout(&self) -> Result<OwnerResultTransport<'_>, String> {
        let producer = self.inventory.producers.get(&self.producer).ok_or("missing prepared repeated producer")?
            .as_ref().map_err(|why| format!("{why:?}"))?;
        producer.transport(self.prepared, &self.producer).map_err(|why| format!("{why:?}"))
    }

    pub(crate) fn discards(&self) -> Result<Vec<ProjectedDiscardEdge<'_>>, String> {
        self.inventory.invocations.iter().map(|((context, _, _), event)| {
            let Ok(ProjectedInvocationUse::Discard(call)) = event else { return Err("expected a discarded return".into()); };
            if context != &self.caller { return Err("discard is not in the selected prepared caller".into()); }
            call.single_release_edge().map_err(|why| format!("{why:?}"))
        }).collect()
    }

    pub(crate) fn relayed(&self) -> Result<Vec<ProjectedRelaySite<'_>>, String> {
        self.inventory.invocations.iter().map(|((context, _, _), event)| {
            let Ok(ProjectedInvocationUse::Relay(call)) = event else { return Err("expected a forwarded result".into()); };
            if context != &self.caller { return Err("relay is not in the selected prepared caller".into()); }
            Ok(call.relay_site())
        }).collect()
    }

    pub(crate) fn retained(&self) -> Result<Vec<ProjectedRetainedReceivers<'_>>, String> {
        self.inventory.invocations.iter().map(|((context, _, _), event)| {
            let Ok(ProjectedInvocationUse::Retain(call)) = event else { return Err("expected a retained result".into()); };
            if context != &self.caller { return Err("retention is not in the selected prepared caller".into()); }
            Ok(call.retained_receivers())
        }).collect()
    }
}

#[cfg(test)]
pub(crate) struct ProjectedIndependentProducersFixture<'p> {
    prepared: &'p PreparedScalarProject,
    producers: [Context; 2],
    caller: Context,
    inventory: ProjectedTransportInventory<'p>,
}

#[cfg(test)]
impl<'p> ProjectedIndependentProducersFixture<'p> {
    pub(crate) fn derive(
        prepared: &'p PreparedScalarProject, producers: [(usize, usize); 2], caller: (usize, usize),
    ) -> Result<Self, String> {
        let [first, second] = producers;
        let producers = [fixture_context(prepared, first)?, fixture_context(prepared, second)?];
        let caller = fixture_context(prepared, caller)?;
        let roots = ownership_analysis::derive_from_roots(prepared, [caller.clone()],
            |_, _| super::ownership_prepare::IndexRelation::Unknown, |_, _| None)
            .map_err(|why| format!("{why:?}"))?;
        let inventory = roots.analysis.projected_transport_inventory();
        if !inventory.opaque_providers.is_empty() || inventory.producers.len() != 2 || inventory.invocations.len() != 2 {
            return Err("expected two distinct resolved providers in one prepared body".into());
        }
        Ok(Self { prepared, producers, caller, inventory })
    }

    pub(crate) fn scope(&self, position: usize) -> &super::SemanticExecutionAddress {
        &self.producers[position].scope
    }

    pub(crate) fn layout(&self, position: usize) -> Result<OwnerResultTransport<'_>, String> {
        let context = &self.producers[position];
        let producer = self.inventory.producers.get(context).ok_or("missing prepared producer")?
            .as_ref().map_err(|why| format!("{why:?}"))?;
        producer.transport(self.prepared, context).map_err(|why| format!("{why:?}"))
    }

    pub(crate) fn discard(&self, position: usize) -> Result<ProjectedDiscardEdge<'_>, String> {
        for ((context, _, _), event) in &self.inventory.invocations {
            let Ok(ProjectedInvocationUse::Discard(row)) = event else { continue; };
            if *context == self.caller && row.effects.effects.callee == self.producers[position] {
                return row.single_release_edge().map_err(|why| format!("{why:?}"));
            }
        }
        Err("prepared producer did not own this discard".into())
    }
}

#[cfg(test)]
pub(crate) struct ProjectedSharedProducerFixture<'p> {
    prepared: &'p PreparedScalarProject,
    producer: Context,
    discard: Context,
    retain: Context,
    inventory: ProjectedTransportInventory<'p>,
}

#[cfg(test)]
impl<'p> ProjectedSharedProducerFixture<'p> {
    pub(crate) fn derive(
        prepared: &'p PreparedScalarProject, producer: (usize, usize),
        discard: (usize, usize), retain: (usize, usize),
    ) -> Result<Self, String> {
        let (producer, callers, inventory) = selected_inventory(prepared, producer, &[discard, retain])?;
        let [discard, retain] = <[_; 2]>::try_from(callers).map_err(|_| "missing prepared caller roots")?;
        Ok(Self { prepared, producer, discard, retain, inventory })
    }

    pub(crate) fn same_call(
        prepared: &'p PreparedScalarProject, producer: (usize, usize), caller: (usize, usize),
    ) -> Result<Self, String> {
        let (producer, callers, inventory) = selected_inventory(prepared, producer, &[caller])?;
        let [caller] = <[_; 1]>::try_from(callers).map_err(|_| "missing prepared caller root")?;
        let mut routes = inventory.invocations.keys();
        let (Some(first), Some(second), None) = (routes.next(), routes.next(), routes.next()) else {
            return Err("expected two owner groups".into());
        };
        if first.0 != caller || second.0 != caller || first.1 != second.1 || first.2 == second.2 {
            return Err("the two owner groups do not belong to the same source call".into());
        }
        Ok(Self { prepared, producer, discard: caller.clone(), retain: caller, inventory })
    }

    pub(crate) fn separate_fields_in_same_call(
        prepared: &'p PreparedScalarProject, producer: (usize, usize), caller: (usize, usize),
    ) -> Result<Self, String> {
        let producer = fixture_context(prepared, producer)?;
        let caller = fixture_context(prepared, caller)?;
        let derivation = ownership_analysis::derive_from_roots(prepared, [caller.clone()],
            |_, _| super::ownership_prepare::IndexRelation::Unknown, |_, _| None)
            .map_err(|why| format!("{why:?}"))?.analysis;
        let Some(BodyDerivation::Observed { local, .. }) = derivation.bodies.get(&producer) else {
            return Err("missing prepared field producer".into());
        };
        let [first, second] = local.qualified_fields.as_slice() else {
            return Err("fixture needs two independent qualified field constructions".into());
        };
        let [first_field, second_field] = local.resource_ports().fields.as_slice() else {
            return Err("fixture needs two actual prepared field slots".into());
        };
        let placement = |point, field: &ResourcePort| -> Result<LocalStoragePlan, String> {
            let [edge] = local.topology().outgoing(point) else { return Err("ambiguous field materialization".into()); };
            Ok(LocalStoragePlan { receiver: field.clone(), placement: LocalPlacement::Owned(
                ownership_analysis::edge_anchor(local, *edge).map_err(|why| format!("{why:?}"))?) })
        };
        let first = placement(first.at, first_field)?;
        let second = placement(second.at, second_field)?;
        let abi = derivation.owner_result_abi_for_qualified_elements(&producer, [
            (&first, 0, OwnerResultSlot::Projected), (&second, 1, OwnerResultSlot::Projected),
        ]).map_err(|why| format!("{why:?}"))?;
        let Some(BodyDerivation::Observed { local, .. }) = derivation.bodies.get(&caller) else {
            return Err("missing prepared receiving body".into());
        };
        let mut calls = local.calls.iter().enumerate().filter(|(index, _)|
            derivation.unique_observed_callee(&caller, *index).is_ok_and(|body| body == producer));
        let (_, invocation) = calls.next().ok_or("missing exact field producer call")?;
        if calls.next().is_some() { return Err("fixture needs one actual call".into()); }
        let point = invocation.invocation.selection;
        let mut invocations = HashMap::new();
        for output in [0, 1] {
            let disposition = derivation.projected_invocation_use(&caller, point, output, &abi);
            invocations.insert((caller.clone(), point, output), disposition);
        }
        let inventory = ProjectedTransportInventory {
            producers: BTreeMap::from([(producer.clone(), Ok(abi))]), invocations, opaque_providers: HashSet::new(),
        };
        Ok(Self { prepared, producer, discard: caller.clone(), retain: caller, inventory })
    }

    pub(crate) fn scope(&self) -> &super::SemanticExecutionAddress { &self.producer.scope }

    pub(crate) fn layout(&self) -> Result<OwnerResultTransport<'_>, String> {
        let producer = self.inventory.producers.get(&self.producer).ok_or("missing prepared producer")?
            .as_ref().map_err(|why| format!("{why:?}"))?;
        producer.transport(self.prepared, &self.producer).map_err(|why| format!("{why:?}"))
    }

    pub(crate) fn discard(&self) -> Result<ProjectedDiscardEdge<'_>, String> {
        for ((context, _, _), entry) in &self.inventory.invocations {
            let Ok(ProjectedInvocationUse::Discard(call)) = entry else { continue; };
            if context == &self.discard { return call.single_release_edge().map_err(|why| format!("{why:?}")); }
        }
        Err("no exact discard in this caller".into())
    }

    pub(crate) fn retain(&self) -> Result<ProjectedRetainedReceivers<'_>, String> {
        for ((context, _, _), entry) in &self.inventory.invocations {
            let Ok(ProjectedInvocationUse::Retain(call)) = entry else { continue; };
            if context == &self.retain { return Ok(call.retained_receivers()); }
        }
        Err("no exact retention in this caller".into())
    }
}

#[cfg(test)]
fn projected_call_fixture<'p>(
    prepared: &'p PreparedScalarProject, producer: (usize, usize), caller: (usize, usize), output: usize,
) -> Result<(ProjectedBodyFixture<'p>, OwnershipDerivation<'p>, Context, SemanticFlowPoint), String> {
    use super::SemanticExecutionAddress::Callable;
    let caller_template = prepared.bind_emission_template(caller.0, caller.1, None)
        .ok_or("missing prepared caller template")?;
    projected_call_fixture_in(prepared, Some(producer), Callable(caller_template), None, output)
}

#[cfg(test)]
fn projected_call_fixture_in<'p>(
    prepared: &'p PreparedScalarProject, producer: Option<(usize, usize)>, caller: super::SemanticExecutionAddress,
    instance: Option<&super::SemanticInstanceId>, output: usize,
) -> Result<(ProjectedBodyFixture<'p>, OwnershipDerivation<'p>, Context, SemanticFlowPoint), String> {
    use super::SemanticExecutionAddress::{Callable, Closure};
    let caller_context = Context::validated(&caller, instance).map_err(|why| format!("{why:?}"))?;
    let closed = ownership_analysis::derive_from_roots(prepared, [caller_context.clone()], |_, _|
        super::ownership_prepare::IndexRelation::Unknown, |_, _| None).map_err(|why| format!("{why:?}"))?;
    let analysis = closed.analysis;
    let Some(BodyDerivation::Observed { local, .. }) = analysis.bodies.get(&caller_context)
        else { return Err("missing observed caller".into()); };
    let mut seen = local.calls.iter().enumerate().filter_map(|(index, call)| {
        let context = analysis.unique_observed_callee(&caller_context, index).ok()?;
        let matches = match (producer, &context.scope) {
            (Some((module, item)), Callable(template)) => prepared.emission_definition_slot(template)
                .is_some_and(|(actual_module, actual_item, _)| (actual_module, actual_item) == (module, item)),
            (None, Closure { .. }) => true,
            _ => false,
        };
        matches.then_some((context, call))
    });
    let (context, call) = seen.next().ok_or("no exact authored invocation to the chosen producer")?;
    if seen.next().is_some() { return Err("more than one invocation chose the requested producer".into()); }
    let scope = context.scope.clone();
    let abi = analysis.owner_result_abi_for_direct_local_return(&context, output).map_err(|why| format!("{why:?}"))?;
    let selected = call.invocation.selection;
    Ok((ProjectedBodyFixture { scope, context, abi }, analysis, caller_context, selected))
}

impl OwnerResultAbi<'_> {
    pub(super) fn bind(
        &self, prepared: &PreparedScalarProject, callee: &Context,
    ) -> Result<&BTreeMap<usize, std::sync::Arc<ownership_analysis::PlannedOwnerHandoff>>, OpenReleaseSchedule> {
        if std::ptr::eq(self.prepared, prepared) && &self.callee == callee {
            Ok(&self.outputs)
        } else {
            Err(OpenReleaseSchedule::MissingAnchor)
        }
    }

    pub(super) fn result_presence(
        &self, prepared: &PreparedScalarProject, callee: &Context, output: usize,
    ) -> Result<OwnerResultPresence, OpenReleaseSchedule> {
        let lane = self.bind(prepared, callee)?.get(&output).ok_or(OpenReleaseSchedule::MissingAnchor)?;
        if lane.owns_on_all_normal_returns {
            Ok(OwnerResultPresence::OnEveryNormalReturn)
        } else {
            Ok(OwnerResultPresence::SelectedByReceipt)
        }
    }

    pub(super) fn projected_owner_site(
        &self, prepared: &PreparedScalarProject, callee: &Context, output: usize,
    ) -> Result<ProjectedOwnerSite<'_>, OpenReleaseSchedule> {
        let lane = self.bind(prepared, callee)?.get(&output).ok_or(OpenReleaseSchedule::MissingAnchor)?;
        if lane.returned_alias_outputs.len() != 1 {
            return Err(OpenReleaseSchedule::SharedReturnedBacking {
                outputs: lane.returned_alias_outputs.clone(),
            });
        }
        self.projected_site_from_lane(output, lane)
    }

    pub(super) fn grouped_projected_owner_site(
        &self, prepared: &PreparedScalarProject, callee: &Context, output: usize,
    ) -> Result<ProjectedOwnerSite<'_>, OpenReleaseSchedule> {
        if self.grouped_output_slot(prepared, callee, output)? != OwnerResultSlot::Projected {
            return Err(OpenReleaseSchedule::MissingAnchor);
        }
        let lane = self.bind(prepared, callee)?.get(&output).ok_or(OpenReleaseSchedule::MissingAnchor)?;
        self.projected_site_from_lane(output, lane)
    }

    fn projected_site_from_lane(
        &self, output: usize, lane: &ownership_analysis::PlannedOwnerHandoff,
    ) -> Result<ProjectedOwnerSite<'_>, OpenReleaseSchedule> {
        let Some(backing) = &lane.original_backing else { return Err(OpenReleaseSchedule::MissingAnchor); };
        let ResourcePort::Binding { installed, receiver, .. } = &backing.resource
            else { return Err(OpenReleaseSchedule::MissingAnchor); };
        Ok(ProjectedOwnerSite {
            prepared: self.prepared, callee: &self.callee,
            output, installed: *installed, receiver: *receiver,
            captured_allocator: lane.returned_allocator.is_some(),
            presence: if lane.owns_on_all_normal_returns { OwnerResultPresence::OnEveryNormalReturn }
                else { OwnerResultPresence::SelectedByReceipt },
        })
    }

    /// The producer has one hidden obligation per backing, not per
    /// exported reference. Caller paths must still bind the joint
    /// lifetime before consuming this grouped layout.
    pub(super) fn transport(
        &self, prepared: &PreparedScalarProject, callee: &Context,
    ) -> Result<OwnerResultTransport<'_>, OpenReleaseSchedule> {
        let outputs = self.bind(prepared, callee)?;
        let mut lanes = Vec::with_capacity(outputs.len());
        let mut projected_sites = Vec::new();
        let mut projected_fields = Vec::new();
        for (&output, handoff) in outputs {
            let shape = self.grouped_output_slot(prepared, callee, output)?;
            if let Some((field, _)) = self.fields.get(&output) {
                projected_fields.push(field.projected_site().ok_or(OpenReleaseSchedule::MissingAnchor)?);
            } else if shape == OwnerResultSlot::Projected {
                projected_sites.push(self.projected_site_from_lane(output, handoff)?);
            }
            lanes.push((output, shape));
        }
        Ok(OwnerResultTransport { lanes, projected_sites, projected_fields })
    }

    pub(super) fn grouped_output_slot(
        &self, prepared: &PreparedScalarProject, callee: &Context, output: usize,
    ) -> Result<OwnerResultSlot, OpenReleaseSchedule> {
        let lane = self.bind(prepared, callee)?.get(&output).ok_or(OpenReleaseSchedule::MissingAnchor)?;
        if lane.returned_alias_outputs.len() == 1 {
            return self.output_slot(prepared, callee, output);
        }
        let owner_output = *lane.returned_alias_outputs.first().ok_or(OpenReleaseSchedule::MissingAnchor)?;
        if output != owner_output {
            return Ok(OwnerResultSlot::SharedAlias { owner_output });
        }
        if lane.requires_original_base() {
            if lane.original_backing.is_none() { return Err(OpenReleaseSchedule::MissingAnchor); }
            Ok(OwnerResultSlot::Projected)
        } else {
            Ok(OwnerResultSlot::Whole)
        }
    }

    pub(super) fn output_slot(
        &self, prepared: &PreparedScalarProject, callee: &Context, output: usize,
    ) -> Result<OwnerResultSlot, OpenReleaseSchedule> {
        let lane = self.bind(prepared, callee)?.get(&output).ok_or(OpenReleaseSchedule::MissingAnchor)?;
        if lane.returned_alias_outputs.len() != 1 {
            return Err(OpenReleaseSchedule::SharedReturnedBacking {
                outputs: lane.returned_alias_outputs.clone(),
            });
        }
        if let Some((_, shape)) = self.fields.get(&output) {
            return Ok(*shape);
        }
        if lane.requires_original_base() {
            if lane.original_backing.is_none() {
                return Err(OpenReleaseSchedule::MissingAnchor);
            }
            Ok(OwnerResultSlot::Projected)
        } else if lane.returned_allocator.is_some() || !lane.owns_on_all_normal_returns {
            Ok(OwnerResultSlot::Whole)
        } else {
            Ok(OwnerResultSlot::ExistingResult)
        }
    }
}

/// An ownership boundary is valid only in its selected caller and the
/// immutable Prepare whose edge/operand facts produced it. This is not
/// a cross-revision identity for persistence.
pub(super) struct InvocationEmission<'p, Effects> {
    prepared: &'p PreparedScalarProject,
    caller: Context,
    effects: Effects,
}

impl<Effects> InvocationEmission<'_, Effects> {
    pub(super) fn bind(&self, prepared: &PreparedScalarProject, caller: &Context) -> Option<&Effects> {
        (std::ptr::eq(self.prepared, prepared) && &self.caller == caller).then_some(&self.effects)
    }
}

/// A projected receiving group carries a single physical obligation even
/// when several authored result lanes are retained. No caller may reduce
/// it to a public reference plus a Boolean.
pub(super) struct ProjectedInvocationResult<Effects> {
    pub(super) owner_lane: usize,
    pub(super) presence: OwnerResultPresence,
    pub(super) effects: Effects,
}

impl OwnerResultAbi<'_> {
    fn bind_projected_call(
        &self, prepared: &PreparedScalarProject, callee: &Context, lane: usize,
    ) -> Result<(usize, OwnerResultPresence), OpenReleaseSchedule> {
        let output = match self.grouped_output_slot(prepared, callee, lane)? {
            OwnerResultSlot::Projected | OwnerResultSlot::ProjectedArray => lane,
            OwnerResultSlot::SharedAlias { owner_output }
                if matches!(self.grouped_output_slot(prepared, callee, owner_output)?,
                    OwnerResultSlot::Projected | OwnerResultSlot::ProjectedArray) => owner_output,
            _ => return Err(OpenReleaseSchedule::MissingAnchor),
        };
        Ok((output, self.result_presence(prepared, callee, output)?))
    }
}

/// A physical retirement authorized by one exact prepared caller edge.
/// This receipt is ephemeral and contains no LLVM addresses.
pub(crate) struct ProjectedDiscardEdge<'p> {
    prepared: &'p PreparedScalarProject,
    caller: &'p Context,
    callee: &'p Context,
    executed: SemanticFlowPoint,
    edge: SemanticFlowEdge,
    single_commit_successor: bool,
    owner_lane: usize,
    presence: OwnerResultPresence,
}

impl ProjectedDiscardEdge<'_> {
    pub(crate) fn initial_presence(&self) -> OwnerResultPresence { self.presence }

    pub(crate) fn owner_lane(&self) -> usize { self.owner_lane }

    pub(crate) fn caller_instance(&self) -> Option<&super::SemanticInstanceId> { self.caller.instance.as_ref() }

    pub(crate) fn caller(&self) -> &super::SemanticExecutionAddress { &self.caller.scope }

    pub(crate) fn ordinary_binding(
        &self, prepared: &PreparedScalarProject, producer: &super::SemanticExecutionAddress,
    ) -> Option<(SemanticFlowPoint, SemanticFlowEdge)> {
        self.exact_binding(prepared, producer, None, None)
    }

    pub(crate) fn exact_binding(
        &self, prepared: &PreparedScalarProject, producer: &super::SemanticExecutionAddress,
        caller_instance: Option<&super::SemanticInstanceId>, producer_instance: Option<&super::SemanticInstanceId>,
    ) -> Option<(SemanticFlowPoint, SemanticFlowEdge)> {
        if !self.single_commit_successor || !std::ptr::eq(self.prepared, prepared) || &self.callee.scope != producer ||
            self.caller.instance.as_ref() != caller_instance || self.callee.instance.as_ref() != producer_instance
            || !matches!(self.edge.from, SemanticFlowPoint::Install { .. })
            || self.edge.guard != SemanticFlowGuard::Next
        {
            return None;
        }
        Some((self.executed, self.edge))
    }

    pub(crate) fn bind(
        &self, prepared: &PreparedScalarProject, scope: &super::SemanticExecutionAddress,
        instance: Option<&super::SemanticInstanceId>, executed: SemanticFlowPoint, edge: SemanticFlowEdge,
    ) -> Option<(usize, OwnerResultPresence)> {
        (std::ptr::eq(self.prepared, prepared)
            && &self.caller.scope == scope && self.caller.instance.as_ref() == instance
            && self.executed == executed && self.edge == edge).then_some((self.owner_lane, self.presence))
    }
}

impl InvocationEmission<'_, ProjectedInvocationResult<DiscardedReferenceBoundary>> {
    pub(super) fn single_release_edge(&self) -> Result<ProjectedDiscardEdge<'_>, OpenReleaseSchedule> {
        let ProjectedInvocationResult { owner_lane, presence, effects } = &self.effects;
        let [release] = effects.caller_releases.as_slice() else { return Err(OpenReleaseSchedule::NoBranchPartition); };
        let executed = effects.executed;
        let backing = ResourcePort::ReturnedBacking { executed, output: *owner_lane };
        if release.allocation != backing || release.holder != backing {
            return Err(OpenReleaseSchedule::MissingAnchor);
        }
        let guard = match presence {
            OwnerResultPresence::OnEveryNormalReturn => ownership_analysis::ReleaseGuard::ProvenLive,
            OwnerResultPresence::SelectedByReceipt => ownership_analysis::ReleaseGuard::ReturnedOwner {
                executed, output: *owner_lane,
            },
        };
        if release.guard != guard { return Err(OpenReleaseSchedule::NoBranchPartition); }
        Ok(ProjectedDiscardEdge { prepared: self.prepared, caller: &self.caller,
            callee: &effects.callee, executed, edge: release.edge, single_commit_successor: effects.single_commit_successor, owner_lane: *owner_lane, presence: *presence })
    }
}

/// This ties one projected owning receipt to the authored receiver
/// group, without treating any of the checked references as the owner.
pub(crate) struct ProjectedRetainedReceivers<'p> {
    prepared: &'p PreparedScalarProject,
    caller: &'p Context,
    use_site: &'p ProjectedInvocationResult<ReturnedReferenceBoundary>,
}

impl ProjectedRetainedReceivers<'_> {
    pub(crate) fn initial_presence(&self) -> OwnerResultPresence { self.use_site.presence }

    pub(crate) fn clears_receipt_at_entry(&self) -> bool { self.use_site.effects.clears_receipt_at_entry }

    fn lexical_only(&self) -> Option<&AnchoredRelease> {
        let read = &self.use_site.effects;
        let mut rows = read.receiving_releases.iter().filter(|row| !read.authored_edges.contains(&row.edge));
        let first = rows.next()?;
        rows.next().is_none().then_some(first)
    }

    pub(crate) fn owner_lane(&self) -> usize { self.use_site.owner_lane }

    pub(crate) fn bind_receiver(
        &self, prepared: &PreparedScalarProject, scope: &super::SemanticExecutionAddress,
        instance: Option<&super::SemanticInstanceId>, executed: SemanticFlowPoint,
        installed: SemanticFlowPoint, receiver: usize,
    ) -> Option<(usize, usize, OwnerResultPresence)> {
        if !std::ptr::eq(self.prepared, prepared)
            || &self.caller.scope != scope || self.caller.instance.as_ref() != instance
            || self.use_site.effects.executed != executed
        {
            return None;
        }
        let mut matched = self.use_site.effects.retained_aliases.iter().filter_map(|(lane, target)| {
            let (expected, position) = match target {
                ResourcePort::Binding { installed, receiver, .. } => (*installed, *receiver),
                ResourcePort::Replacement { installed, .. } => (*installed, 0),
                _ => return None,
            };
            (expected == installed && position == receiver).then_some(*lane)
        });
        let exported_lane = matched.next()?;
        matched.next().is_none().then_some((exported_lane, self.use_site.owner_lane, self.use_site.presence))
    }

    /// Ordinary lexical cleanup can consume the parked receipt only
    /// when the one scheduled move is on that exact scope's normal edge.
    pub(crate) fn caller_instance(&self) -> Option<&super::SemanticInstanceId> { self.caller.instance.as_ref() }

    pub(crate) fn caller(&self) -> &super::SemanticExecutionAddress { &self.caller.scope }

    pub(crate) fn ordinary_binding(
        &self, prepared: &PreparedScalarProject, producer: &super::SemanticExecutionAddress,
    ) -> Option<(SemanticFlowPoint, SemanticFlowPoint, SemanticFlowPoint)> {
        self.exact_binding(prepared, producer, None, None)
    }

    pub(crate) fn exact_binding(
        &self, prepared: &PreparedScalarProject, producer: &super::SemanticExecutionAddress,
        caller_instance: Option<&super::SemanticInstanceId>, producer_instance: Option<&super::SemanticInstanceId>,
    ) -> Option<(SemanticFlowPoint, SemanticFlowPoint, SemanticFlowPoint)> {
        let read = &self.use_site.effects;
        if !std::ptr::eq(self.prepared, prepared) || &read.callee.scope != producer ||
            self.caller.instance.as_ref() != caller_instance || read.callee.instance.as_ref() != producer_instance
            || !read.single_normal_scope_ingress
        {
            return None;
        }
        let mut install = None;
        for (_, receiver) in &read.retained_aliases {
            let installed = match receiver {
                ResourcePort::Binding { installed, .. } | ResourcePort::Replacement { installed, .. } => installed,
                _ => return None,
            };
            if install.replace(*installed).is_some_and(|prior| prior != *installed) { return None; }
        }
        let retirement = self.lexical_only()?;
        self.normal_scope_retirement(prepared, self.caller(), caller_instance,
            read.executed, retirement.edge.to, self.use_site.owner_lane)?;
        Some((read.executed, install?, retirement.edge.to))
    }

    /// Only transient block bindings can settle on an initializer
    /// Leave(Block). A module-owned binding requires a shutdown plan.
    pub(crate) fn startup_block_retirement(
        &self, prepared: &PreparedScalarProject, producer: &super::SemanticExecutionAddress,
        producer_instance: Option<&super::SemanticInstanceId>,
    ) -> bool {
        matches!(self.caller.scope, super::SemanticExecutionAddress::ModuleInitialization(_))
            && self.use_site.effects.authored_edges.is_empty()
            && self.use_site.effects.retained_aliases.iter().all(|(_, port)|
                matches!(port, ResourcePort::Binding { storage: super::SemanticStorageFact::Local(_), .. }
                    | ResourcePort::Replacement { storage: super::SemanticStorageFact::Local(_), .. }))
            && self.exact_binding(prepared, producer, None, producer_instance).is_some_and(|(_, _, leave)|
                matches!(leave, SemanticFlowPoint::Leave(SemanticNode::Block(_))))
    }

    /// An authored checked free takes the original owner exactly once;
    /// this route must never masquerade as a lexical cleanup endpoint.
    pub(crate) fn explicit_binding(
        &self, prepared: &PreparedScalarProject, producer: &super::SemanticExecutionAddress,
        caller_instance: Option<&super::SemanticInstanceId>, producer_instance: Option<&super::SemanticInstanceId>,
    ) -> Option<(SemanticFlowPoint, SemanticFlowPoint, &[super::SemanticFlowEdge])> {
        let read = &self.use_site.effects;
        if !std::ptr::eq(self.prepared, prepared) || &read.callee.scope != producer
            || self.caller.instance.as_ref() != caller_instance
            || read.callee.instance.as_ref() != producer_instance
            || self.use_site.presence != OwnerResultPresence::OnEveryNormalReturn
        { return None; }
        if read.authored_edges.is_empty() || read.receiving_releases.len() > read.authored_edges.len() + 1
            || read.authored_edges.iter().any(|edge| {
                !read.receiving_releases.iter().any(|retirement|
                    &retirement.edge == edge && retirement.allocation == read.receiving_backing
                    && retirement.guard == ownership_analysis::ReleaseGuard::ProvenLive
                    && read.retained_aliases.iter().any(|(_, holder)| holder == &retirement.holder))
                    || edge.guard != SemanticFlowGuard::Next
                    || !matches!((edge.from, edge.to),
                        (SemanticFlowPoint::Execute(SemanticNode::Expression(a)),
                         SemanticFlowPoint::Leave(SemanticNode::Expression(b))) if a == b)
            })
        { return None; }
        let mut install = None;
        for (_, target) in &read.retained_aliases {
            let ResourcePort::Binding { installed, .. } = target else { return None; };
            if install.replace(*installed).is_some_and(|old| old != *installed) { return None; }
        }
        let install = install?;
        if read.receiving_releases.len() != read.authored_edges.len()
            && self.exact_binding(prepared, producer, caller_instance, producer_instance) !=
                Some((read.executed, install, self.lexical_only()?.edge.to))
        { return None; }
        Some((read.executed, install, &read.authored_edges))
    }

    pub(crate) fn normal_scope_retirement(
        &self, prepared: &PreparedScalarProject, scope: &super::SemanticExecutionAddress,
        instance: Option<&super::SemanticInstanceId>, executed: SemanticFlowPoint,
        leave: SemanticFlowPoint, owner_lane: usize,
    ) -> Option<OwnerResultPresence> {
        if !std::ptr::eq(self.prepared, prepared) || &self.caller.scope != scope
            || self.caller.instance.as_ref() != instance || self.use_site.owner_lane != owner_lane
            || self.use_site.effects.executed != executed
            || !matches!(leave, SemanticFlowPoint::Leave(SemanticNode::Block(_)))
        {
            return None;
        }
        if !self.use_site.effects.single_normal_scope_ingress { return None; }
        let retirement = self.lexical_only()?;
        let bound_owner = &self.use_site.effects.receiving_backing;
        if retirement.edge.to != leave || retirement.edge.guard != SemanticFlowGuard::Next
            || &retirement.allocation != bound_owner
            || !self.use_site.effects.retained_aliases.iter().any(|(_, holder)| holder == &retirement.holder)
        { return None; }
        match retirement.guard {
            ownership_analysis::ReleaseGuard::ProvenLive => Some(OwnerResultPresence::OnEveryNormalReturn),
            ownership_analysis::ReleaseGuard::ReturnedOwner { executed: actual, output }
                if actual == executed && output == owner_lane &&
                    (self.use_site.presence == OwnerResultPresence::SelectedByReceipt
                        || self.clears_receipt_at_entry() || !self.use_site.effects.authored_edges.is_empty())
                    => Some(OwnerResultPresence::SelectedByReceipt),
            _ => None,
        }
    }

    pub(crate) fn installed_receiver_count(&self) -> usize {
        self.use_site.effects.retained_aliases.len()
    }
}

impl InvocationEmission<'_, ProjectedInvocationResult<ReturnedReferenceBoundary>> {
    pub(super) fn retained_receivers(&self) -> ProjectedRetainedReceivers<'_> {
        ProjectedRetainedReceivers { prepared: self.prepared, caller: &self.caller, use_site: &self.effects }
    }
}

/// Snapshot-local result layout by actual producer, and separate use
/// proofs per selected caller. The same layout never depends on whether
/// some particular caller kept, discarded, or relayed a result lane.
#[derive(Default)]
pub(super) struct ProjectedTransportInventory<'p> {
    pub(super) producers: BTreeMap<Context, Result<OwnerResultAbi<'p>, OpenReleaseSchedule>>,
    pub(super) invocations: HashMap<(Context, SemanticFlowPoint, usize), Result<ProjectedInvocationUse<'p>, OpenArgumentHandoff>>,
    pub(super) opaque_providers: HashSet<(Context, SemanticFlowPoint)>,
}

/// Distinguish no observable backing from an address confined to
/// non-allocating frame storage.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PreparedLocalBacking {
    ValueOnly,
    FrameSlot,
}

/// Owns the resolved observations; the backend borrows rows only from
/// this live Prepare. A missing provider is never a legacy ABI choice.
pub(crate) struct PreparedProjectedTransport<'p> {
    prepared: &'p PreparedScalarProject,
    inventory: ProjectedTransportInventory<'p>,
    open_bodies: Vec<(Context, super::ownership_flow::LoweringError)>,
    structural_diagnostics: Vec<crate::Diagnostic>,
    inventory_reads: super::SemanticReads,
    selection_reads: super::SemanticReads,
    body_reads: BTreeMap<Context, super::SemanticReads>,
    local_fixed_bindings: BTreeMap<Context, Vec<(SemanticFlowPoint, PreparedLocalBacking)>>,
    named_retirements: BTreeMap<Context, Vec<NamedRetirement>>,
    observations: BTreeMap<Context, Vec<ownership_analysis::RuntimeObservation>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PreparedProducerPosition {
    Callable(usize, usize),
    StartupLexical(usize),
}

pub(crate) struct PreparedTransportProducer<'a> {
    pub(crate) scope: &'a super::SemanticExecutionAddress,
    pub(crate) instance: Option<&'a super::SemanticInstanceId>,
    pub(crate) definition: PreparedProducerPosition,
    pub(crate) layout: OwnerResultTransport<'a>,
    pub(crate) calls: Vec<(PreparedTransportCaller, PreparedTransportUse<'a>)>,
}

pub(crate) enum PreparedTransportCaller {
    Ordinary(usize, usize),
    Specialized(usize, usize),
    Overload(usize, usize, usize),
    Lexical(usize, usize, Option<usize>),
    Startup(usize),
    StartupLexical(usize),
}

pub(crate) enum PreparedTransportUse<'a> {
    Discard(ProjectedDiscardEdge<'a>),
    Retain(ProjectedRetainedReceivers<'a>),
    Relay(ProjectedRelaySite<'a>),
}

/// A pending ownership projection is not a program violation by itself.
/// Keep the exact subject for Build to attach a real occurrence instead
/// of letting LLVM interpret a missing result as an empty transport.
#[derive(Debug)]
pub(crate) struct PreparedTransportIssue<'a> {
    cause: TransportIssue<'a>,
}

#[derive(Debug)]
enum TransportIssue<'a> {
    OpenBody(&'a Context, super::ownership_flow::LoweringError),
    Provider(&'a Context, SemanticFlowPoint),
    Receiver(&'a Context, usize, usize, &'a OpenArgumentHandoff),
    Producer(&'a Context, &'a OpenReleaseSchedule),
    Layout(&'a Context, OpenReleaseSchedule),
    MissingAnchor(&'static str),
}

impl From<&'static str> for PreparedTransportIssue<'_> {
    fn from(message: &'static str) -> Self { Self { cause: TransportIssue::MissingAnchor(message) } }
}

impl std::fmt::Display for PreparedTransportIssue<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.cause {
            TransportIssue::OpenBody(context, cause) => write!(f, "prepared ownership body remains open: {:?}: {cause:?}", context.scope),
            TransportIssue::Provider(context, at) => write!(f, "an ownership-bearing invocation has no exact producer at {:?} {at:?}", context.scope),
            TransportIssue::Receiver(context, occurrence, lane, cause) =>
                write!(f, "ownership receiver at {:?}, call {occurrence}, output {lane}: {cause:?}", context.scope),
            TransportIssue::Producer(context, cause) => write!(f, "ownership producer at {:?}: {cause:?}", context.scope),
            TransportIssue::Layout(context, cause) => write!(f, "ownership layout at {:?}: {cause:?}", context.scope),
            TransportIssue::MissingAnchor(message) => f.write_str(message),
        }
    }
}

/// Narrow compatibility input for the legacy layout/validation adapter.
/// Only an exact prepared transport can mint it. The locations are translated
/// into legacy lookup keys inside this immutable Prepare, never durable IDs.
pub(crate) struct PreparedLegacyLexicalOrigins<'p> {
    snapshot: &'p PreparedScalarProject,
    keys: HashSet<(wosy_syntax::SourceIdentity, wosy_syntax::ByteSpan, usize)>,
}

impl PreparedLegacyLexicalOrigins<'_> {
    pub(super) fn exact_keys(&self, prepared: &PreparedScalarProject)
        -> Option<&HashSet<(wosy_syntax::SourceIdentity, wosy_syntax::ByteSpan, usize)>>
    {
        std::ptr::eq(self.snapshot, prepared).then_some(&self.keys)
    }
}

/// The old Build validator may consume an owned lexical-output fact
/// only when this same artifact lowering will install its exact backing
/// transport. Source location is a local adapter for the legacy CFG key.
fn prepared_lexical_origin_keys(
    prepared: &PreparedScalarProject,
    rows: &[PreparedTransportProducer<'_>],
    selected: &BTreeMap<Context, super::SemanticReads>,
) -> Result<HashSet<(wosy_syntax::SourceIdentity, wosy_syntax::ByteSpan, usize)>, String> {
    use crate::{SemanticExecutionAddress as Scope, SemanticLexicalRoot::Callable, SemanticLookup::Found};
    let mut keys = HashSet::new();
    // The temporary layout adapter speaks in authored lexical origins,
    // while Ownership authorizes only exact contexts. A template-wide
    // origin is valid only when *every* selected specialization of this
    // lexical body proves the same slot/field/publication for that lane.
    // Definitions and receipts still go to LLVM per exact instance.
    let mut selected_instances = BTreeMap::<_, BTreeSet<_>>::new();
    for context in selected.keys() {
        if matches!(context.scope, Scope::Closure { root: Callable(_), .. }) {
            selected_instances.entry(&context.scope).or_default().insert(context.instance.as_ref());
        }
    }
    let mut by_lane = BTreeMap::<_, Vec<_>>::new();
    for row in rows {
        if !matches!(row.scope, Scope::Closure { root: Callable(_), .. }) { continue; }
        for site in &row.layout.projected_fields {
            by_lane.entry((row.scope, site.output())).or_default().push((row.instance, site));
        }
    }
    let mut by_scope = BTreeMap::<_, Vec<_>>::new();
    for ((scope, output), claims) in by_lane {
        let Some(expected) = selected_instances.get(scope) else {
            return Err("lexical owner release has no selected Prepare body".into());
        };
        let supplied = claims.iter().map(|(instance, _)| *instance).collect::<BTreeSet<_>>();
        if supplied.len() != claims.len() {
            return Err("duplicate field output on one exact lexical provider".into());
        }
        if &supplied != expected { continue; }
        let first = claims[0].1;
        if !claims.iter().all(|(_, site)| site.installation == first.installation
            && site.receiver == first.receiver && site.field_path == first.field_path
            && site.publications == first.publications) { continue; }
        by_scope.entry(scope).or_default().push(output);
    }
    for (scope, outputs) in by_scope {
        let Scope::Closure { root: Callable(template), path } = scope else { unreachable!() };
        let Some((&first, children)) = path.split_first() else {
            return Err("lexical backing transport does not identify its authored construction".into());
        };
        let Found(templates) = prepared.semantic_templates(&template.function).result else {
            return Err("missing exact prepared template for lexical output transport".into());
        };
        let body = templates.into_iter().find(|candidate| &candidate.id == template)
            .ok_or("missing selected template for lexical output transport")?.body;
        let Found(mut closure) = body.closure(first) else {
            return Err("missing exact prepared lexical output provider".into());
        };
        for &child in children {
            let Found(next) = closure.closure(child) else {
                return Err("missing prepared descendant for lexical output transport".into());
            };
            closure = next;
        }
        for output in outputs {
            if !keys.insert((body.provenance().clone(), closure.provenance, output)) {
                return Err("ambiguous authored lexical output in the layout adapter".into());
            }
        }
    }
    Ok(keys)
}

impl<'p> PreparedProjectedTransport<'p> {
    pub(crate) fn artifact_rows(&self)
        -> Result<(Vec<PreparedTransportProducer<'_>>, PreparedLegacyLexicalOrigins<'p>), String>
    {
        if let Some(finding) = self.structural_diagnostics().first() {
            let located = finding.labels.iter().find(|label| label.kind == crate::DiagnosticLabelKind::Primary);
            return Err(match located {
                Some(label) => format!("{}: {} ({}:{}–{})", finding.code, finding.message,
                    label.span.source.path, label.span.range.start, label.span.range.end),
                None => format!("{}: {}", finding.code, finding.message),
            });
        }
        let rows = self.rows().map_err(|issue| issue.to_string())?;
        let keys = prepared_lexical_origin_keys(self.prepared, &rows, &self.body_reads)?;
        Ok((rows, PreparedLegacyLexicalOrigins { snapshot: self.prepared, keys }))
    }

    pub(super) fn from_ownership(
        prepared: &'p PreparedScalarProject, roots: impl IntoIterator<Item = Context>,
        runtime: impl ownership_analysis::RuntimeFacts,
    ) -> Result<Self, String> {
        let plan = ownership_analysis::derive_for_emission(prepared, roots, runtime)
            .map_err(|why| format!("ownership selection: {why:?}"))?;
        // Keep the reads authenticating a pending body as well as a
        // closed one. Reuse may later notice that the precise unavailable
        // fact changed; emitting a transport from this result is forbidden.
        let open_bodies = plan.from_roots.analysis.open_bodies()
            .map(|(context, cause, _)| (context.clone(), cause)).collect::<Vec<_>>();
        let mut structural_diagnostics = Vec::new();
        let mut labeled = HashSet::new();
        for (context, finding) in plan.from_roots.analysis.structural_findings() {
            use crate::{Diagnostic, DiagnosticLabel, DiagnosticLabelKind, DiagnosticSeverity};
            use ownership_analysis::StructuralOwnershipProblem as Problem;
            let (message, related) = match finding.kind {
                Problem::OverlappingLiveLoan => (
                    "access conflicts with a live loan", "loan originated here"),
                Problem::UseOfMovedPlace => (
                    "place may already have been moved on this path", "move occurred here"),
                Problem::UnresolvedDisjointness => (
                    "could not prove that these places are disjoint", "related place originated here"),
                Problem::AssignmentDestinationsOverlap => (
                    "assignment destinations overlap", "related assignment destination"),
                Problem::UnresolvedAssignmentDisjointness => (
                    "could not prove that the frozen assignment destinations are disjoint", "related assignment destination"),
            };
            let mut labels = Vec::new();
            if let Some(span) = finding.primary {
                if !labeled.insert((message, span.clone(), finding.related.clone())) { continue; }
                labels.push(DiagnosticLabel {
                    kind: DiagnosticLabelKind::Primary, span, message: message.into(),
                });
            }
            if let Some(span) = finding.related {
                labels.push(DiagnosticLabel {
                    kind: DiagnosticLabelKind::Secondary, span, message: related.into(),
                });
            }
            // A missing source label must never turn an open obligation
            // into a successful validation or point into a different body.
            let notes = if labels.iter().any(|row| row.kind == DiagnosticLabelKind::Primary) {
                Vec::new()
            } else {
                vec![format!("prepared ownership occurrence: {:?} at {:?}", context.scope, finding.issue)]
            };
            structural_diagnostics.push(Diagnostic {
                code: "B0003".into(), severity: DiagnosticSeverity::Error, message: message.into(), labels, notes,
            });
        }
        let inventory = if open_bodies.is_empty() {
            plan.from_roots.analysis.projected_transport_inventory()
        } else { ProjectedTransportInventory::default() };
        let mut local_fixed_bindings = BTreeMap::new();
        let mut named_retirements = BTreeMap::new();
        let body_reads = plan.from_roots.analysis.bodies.into_iter().map(|(context, row)| {
            let reads = match row {
                BodyDerivation::Observed { local, observed, reads, .. } => {
                    let mut bindings = Vec::new();
                    let mut materialized = Vec::new();
                    for (index, site) in local.bindings.iter().enumerate() {
                        use super::ownership_resources::frame::{self, NonAllocatingBacking as Choice};
                        if site.position != 0 || !site.initializes_value || site.lexical_exit.is_none() { continue; }
                        if site.allocator.is_none() && site.success_edge.is_none() { continue; }
                        if super::ownership_prepare::fixed_scalar_array(&site.ty) && site.success_edge.is_none() {
                            // A live but entirely local checked address still needs
                            // a real slot. Do not treat it as an unobserved value.
                            if let Some(choice) = frame::preferred(&local, &observed, index) {
                                let backing = match choice {
                                    Choice::ValueOnly => PreparedLocalBacking::ValueOnly,
                                    Choice::FrameSlot => PreparedLocalBacking::FrameSlot,
                                };
                                bindings.push((local.point_anchors[site.install.0], backing));
                                continue;
                            }
                        }
                        if !matches!(site.ty, SemanticType::Struct { .. } | SemanticType::Array { .. }) { continue; }
                        // A reduction only authorizes the same materialization
                        // selected by the existing typed layout. Array descriptors,
                        // external values and free_all-only regions are separate.
                        let birth = match (site.success_edge, local.topology().outgoing(site.install)) {
                            (Some(edge), _) => edge,
                            (None, [edge]) => *edge,
                            _ => continue,
                        };
                        materialized.push(Placement { receiver: index, materialization: birth });
                    }
                    let mut retirements = Vec::new();
                    for (placement, schedule) in ownership_analysis::local_release_schedules(&local, &observed, materialized) {
                        let Ok(actions) = schedule else { continue; };
                        let port = &local.resource_ports().bindings[placement.receiver];
                        if let Some(NamedDisposition::Retire(row)) = named_scope_disposition(&local, port, &actions) {
                            retirements.push(row);
                        }
                    }
                    if !retirements.is_empty() { named_retirements.insert(context.clone(), retirements); }
                    if !bindings.is_empty() {
                        local_fixed_bindings.insert(context.clone(), bindings);
                    }
                    reads
                }
                BodyDerivation::Open { reads, .. } => reads,
            };
            (context, reads)
        }).collect();
        Ok(Self {
            prepared, inventory, open_bodies, structural_diagnostics, inventory_reads: plan.inventory_reads,
            selection_reads: plan.from_roots.selection_reads, body_reads, local_fixed_bindings, named_retirements,
            observations: plan.from_roots.analysis.runtime_evidence,
        })
    }

    /// Body identity belongs to Prepare and its resolved instance. The
    /// reads are live evidence, not a promise that dense analysis state
    /// can be reloaded as a stable plan in a later Prepare.
    pub(crate) fn body_read_sets(&self) -> impl Iterator<
        Item = (&super::SemanticExecutionAddress, Option<&super::SemanticInstanceId>, &super::SemanticReads),
    > {
        self.body_reads.iter().map(|(context, reads)| (&context.scope, context.instance.as_ref(), reads))
    }

    pub(crate) fn read_sets(&self) -> impl Iterator<Item = &super::SemanticReads> {
        // A certified batch carries its same immutable snapshot on each
        // answered edge. Preserve the edge evidence in observations, but
        // read the receipt once if callers request the consumed inputs.
        // This pointer is local deduplication, not a persistent identity.
        let mut seen = HashSet::new();
        let runtime_reads = self.observations.values().flatten().filter_map(|row| row.reads.as_deref())
            .filter(move |reads| seen.insert(std::ptr::from_ref(*reads)));
        std::iter::once(&self.inventory_reads).chain(std::iter::once(&self.selection_reads))
            .chain(self.body_read_sets().map(|(_, _, reads)| reads))
            .chain(runtime_reads)
            .chain(self.inventory.producers.values().filter_map(|producer| producer.as_ref().ok())
                .flat_map(|producer| producer.fields.values().map(|(plan, _)| &plan.reads)))
    }

    pub(crate) fn local_fixed_bindings(&self) -> impl Iterator<
        Item = (&super::SemanticExecutionAddress, Option<&super::SemanticInstanceId>, SemanticFlowPoint, PreparedLocalBacking),
    > {
        self.local_fixed_bindings.iter().flat_map(|(context, points)| points.iter().copied()
            .map(move |(point, backing)| (&context.scope, context.instance.as_ref(), point, backing)))
    }

    pub(crate) fn named_scope_retirements(&self) -> impl Iterator<
        Item = (&super::SemanticExecutionAddress, Option<&super::SemanticInstanceId>, NamedRetirement),
    > {
        self.named_retirements.iter().flat_map(|(context, rows)| rows.iter().copied()
            .map(move |row| (&context.scope, context.instance.as_ref(), row)))
    }

    /// Lowering may use only exclusions for the exact selected body.
    /// A mock result without its Prepare reads is not a codegen input.
    pub(crate) fn runtime_unreachable_edges(&self) -> impl Iterator<
        Item = (&super::SemanticExecutionAddress, Option<&super::SemanticInstanceId>, SemanticFlowEdge, &super::SemanticReads),
    > {
        self.observations.iter().flat_map(|(context, observations)| observations.iter().filter_map(move |row| {
            let ownership_analysis::RuntimeEvidence::Edge { query, relation: ownership_analysis::EdgeEvidence::Impossible } =
                row.result else { return None; };
            let reads = row.reads.as_deref()?;
            let has_flow = reads.reads().any(|(query, _)| matches!(query,
                super::SemanticQuery::Flow(scope) if scope == &context.scope));
            has_flow.then_some((&context.scope, context.instance.as_ref(), query, reads))
        }))
    }

    pub(crate) fn derive_for_validation(prepared: &'p PreparedScalarProject) -> Result<Self, String> {
        use super::ownership_prepare::IndexRelation;
        Self::from_ownership(prepared, [], ownership_analysis::runtime_observer(
            |_, _| IndexRelation::Unknown, |_, _| None, |_, _| ownership_analysis::EdgeEvidence::Unresolved,
        ))
    }

    pub(crate) fn prepared(&self) -> &'p PreparedScalarProject { self.prepared }

    /// Only the structural obligations coming from this ownership
    /// derivation. Empty is not full validation: unavailable bodies,
    /// storage lifetimes and emitted cleanup plans are separate.
    pub(crate) fn structural_diagnostics(&self) -> &[crate::Diagnostic] {
        &self.structural_diagnostics
    }


    pub(crate) fn rows(&self) -> Result<Vec<PreparedTransportProducer<'_>>, PreparedTransportIssue<'_>> {
        use super::{SemanticExecutionAddress as Scope, SemanticLexicalRoot};
        if let Some((context, cause)) = self.open_bodies.first() {
            return Err(PreparedTransportIssue { cause: TransportIssue::OpenBody(context, *cause) });
        }
        if let Some((context, at)) = self.inventory.opaque_providers.iter().min_by_key(|(context, at)| {
            let occurrence = if let SemanticFlowPoint::SelectInvocation { occurrence } = *at { occurrence } else { usize::MAX };
            (context, occurrence)
        }) {
            return Err(PreparedTransportIssue { cause: TransportIssue::Provider(context, *at) });
        }
        let mut calls = BTreeMap::<_, Vec<_>>::new();
        let mut invocations = self.inventory.invocations.iter().map(|((caller, point, lane), route)| {
            let SemanticFlowPoint::SelectInvocation { occurrence } = *point else {
                return Err("projected transport has no exact invocation anchor");
            };
            Ok(((caller, occurrence, *lane), route))
        }).collect::<Result<Vec<_>, _>>()?;
        // This stabilizes presentation only. Runtime settlement remains
        // attached to the exact prepared edges of each route.
        invocations.sort_unstable_by_key(|(anchor, _)| *anchor);
        for ((caller, occurrence, lane), route) in invocations {
            let route = route.as_ref().map_err(|why| PreparedTransportIssue {
                cause: TransportIssue::Receiver(caller, occurrence, lane, why),
            })?;
            let (callee, use_site) = match route {
                ProjectedInvocationUse::Discard(row) => (&row.effects.effects.callee, PreparedTransportUse::Discard(
                    row.single_release_edge().map_err(|why| PreparedTransportIssue {
                        cause: TransportIssue::Layout(caller, why),
                    })?)),
                ProjectedInvocationUse::Retain(row) => (&row.effects.effects.callee,
                    PreparedTransportUse::Retain(row.retained_receivers())),
                ProjectedInvocationUse::Relay(row) => (&row.effects.callee, PreparedTransportUse::Relay(row.relay_site())),
            };
            let caller = match &caller.scope {
                Scope::Callable(id) => {
                    let (module, item, arm) = self.prepared.emission_definition_slot(id)
                        .ok_or("ownership caller has no exact emitted body")?;
                    match (arm, caller.instance.is_some()) {
                        (Some(arm), _) => PreparedTransportCaller::Overload(module, item, arm),
                        (None, true) => PreparedTransportCaller::Specialized(module, item),
                        (None, false) => PreparedTransportCaller::Ordinary(module, item),
                    }
                }
                Scope::ModuleInitialization(id) => {
                    let module = self.prepared.project().modules.iter().position(|module|
                        &super::SemanticModuleId::from(&module.source) == id).ok_or("missing exact startup module")?;
                    PreparedTransportCaller::Startup(module)
                }
                Scope::Closure { root: SemanticLexicalRoot::Callable(parent), path }
                    if !path.is_empty() => {
                    let (module, item, arm) = self.prepared.emission_definition_slot(parent)
                        .ok_or("lexical caller has no exact emitted parent")?;
                    PreparedTransportCaller::Lexical(module, item, arm)
                }
                Scope::Closure { root: SemanticLexicalRoot::ModuleInitialization(id), path }
                    if !path.is_empty() && caller.instance.is_none() => {
                    let module = self.prepared.project().modules.iter().position(|module|
                        &super::SemanticModuleId::from(&module.source) == id).ok_or("missing exact startup lexical module")?;
                    PreparedTransportCaller::StartupLexical(module)
                }
                Scope::Closure { .. } => return Err("ownership transport in a nested caller has no emitted binding".into()),
            };
            calls.entry(callee).or_default().push((caller, use_site));
        }
        let mut rows = Vec::new();
        for (context, layout) in &self.inventory.producers {
            let layout = layout.as_ref().map_err(|why| PreparedTransportIssue {
                cause: TransportIssue::Producer(context, why),
            })?.transport(self.prepared, context).map_err(|why| PreparedTransportIssue {
                cause: TransportIssue::Layout(context, why),
            })?;
            if layout.projected_sites.is_empty() && layout.projected_fields.is_empty() { continue; }
            let nominal = |template| self.prepared.emission_definition_slot(template)
                .map(|(module, item, _)| PreparedProducerPosition::Callable(module, item))
                .ok_or("ownership producer has no exact emitted body");
            let definition = match &context.scope {
                Scope::Callable(id) => nominal(id)?,
                Scope::Closure { root: SemanticLexicalRoot::Callable(id), path } if !path.is_empty() => nominal(id)?,
                Scope::Closure { root: SemanticLexicalRoot::ModuleInitialization(id), path }
                    if !path.is_empty() && context.instance.is_none() => {
                        let module = self.prepared.project().modules.iter().position(|module|
                            &super::SemanticModuleId::from(&module.source) == id)
                            .ok_or("ownership producer has no exact startup module")?;
                        PreparedProducerPosition::StartupLexical(module)
                    }
                _ => return Err("ownership producer has no exact emitted body".into()),
            };
            let calls = calls.remove(context).unwrap_or_default();
            if calls.is_empty() {
                return Err("projected definition has no resolved ownership receiver".into());
            }
            rows.push(PreparedTransportProducer { scope: &context.scope,
                instance: context.instance.as_ref(), definition, layout, calls });
        }
        if !calls.is_empty() { return Err("orphan ownership receiver has no prepared producer".into()); }
        Ok(rows)
    }
}

pub(super) enum ProjectedInvocationUse<'p> {
    Discard(InvocationEmission<'p, ProjectedInvocationResult<DiscardedReferenceBoundary>>),
    Retain(InvocationEmission<'p, ProjectedInvocationResult<ReturnedReferenceBoundary>>),
    Relay(InvocationEmission<'p, ProjectedRelay>),
}

/// Exact checked outputs forwarded as a unit from an already materialized
/// result. Neither the relay nor its caller reconstructs an allocation.
pub(super) struct ProjectedRelay {
    pub(super) executed: SemanticFlowPoint,
    pub(super) exit: SemanticFlowPoint,
    pub(super) callee: Context,
    pub(super) from_owner_lane: usize,
    pub(super) to_owner_lane: usize,
    pub(super) presence: OwnerResultPresence,
    owner_shape: OwnerResultSlot,
    pub(super) lanes: Vec<(usize, usize)>,
    local_install: Option<(SemanticFlowPoint, BTreeSet<usize>)>,
}

pub(crate) struct ProjectedRelaySite<'p> {
    prepared: &'p PreparedScalarProject,
    caller: &'p Context,
    relay: &'p ProjectedRelay,
}

impl ProjectedRelaySite<'_> {
    pub(crate) fn initial_presence(&self) -> OwnerResultPresence { self.relay.presence }

    pub(crate) fn owner_lane(&self) -> usize { self.relay.from_owner_lane }

    pub(crate) fn caller_instance(&self) -> Option<&super::SemanticInstanceId> { self.caller.instance.as_ref() }

    pub(crate) fn caller(&self) -> &super::SemanticExecutionAddress { &self.caller.scope }

    pub(crate) fn ordinary_return(
        &self, prepared: &PreparedScalarProject, producer: &super::SemanticExecutionAddress,
    ) -> Option<(SemanticFlowPoint, SemanticFlowPoint)> {
        self.exact_return(prepared, producer, None, None)
    }

    pub(crate) fn exact_return(
        &self, prepared: &PreparedScalarProject, producer: &super::SemanticExecutionAddress,
        caller_instance: Option<&super::SemanticInstanceId>, producer_instance: Option<&super::SemanticInstanceId>,
    ) -> Option<(SemanticFlowPoint, SemanticFlowPoint)> {
        (std::ptr::eq(self.prepared, prepared) && &self.relay.callee.scope == producer
            && self.caller.instance.as_ref() == caller_instance && self.relay.callee.instance.as_ref() == producer_instance)
            .then_some((self.relay.executed, self.relay.exit))
    }

    pub(crate) fn local_install(&self) -> Option<SemanticFlowPoint> {
        self.relay.local_install.as_ref().map(|(point, _)| *point)
    }

    pub(crate) fn binds_local_receiver(&self, installed: SemanticFlowPoint, receiver: usize) -> bool {
        self.relay.local_install.as_ref().is_some_and(|(point, receivers)| *point == installed && receivers.contains(&receiver))
    }

    pub(crate) fn publishes(&self, output: usize) -> bool {
        self.relay.lanes.iter().any(|&(_, lane)| lane == output)
    }

    pub(crate) fn bind(
        &self, prepared: &PreparedScalarProject, scope: &super::SemanticExecutionAddress,
        instance: Option<&super::SemanticInstanceId>, executed: SemanticFlowPoint, leave: SemanticFlowPoint,
    ) -> Option<(usize, usize, OwnerResultPresence)> {
        (std::ptr::eq(self.prepared, prepared) && &self.caller.scope == scope
            && self.caller.instance.as_ref() == instance && self.relay.executed == executed
            && self.relay.exit == leave).then_some((
                self.relay.from_owner_lane, self.relay.to_owner_lane, self.relay.presence,
            ))
    }

    pub(crate) fn output_layout(&self) -> Vec<(usize, OwnerResultSlot)> {
        let mut lanes = self.relay.lanes.iter().map(|&(_, output)| {
            (output, if output == self.relay.to_owner_lane { self.relay.owner_shape }
                else { OwnerResultSlot::SharedAlias { owner_output: self.relay.to_owner_lane } })
        }).collect::<Vec<_>>();
        lanes.sort_unstable_by_key(|row| row.0);
        lanes
    }
}

impl InvocationEmission<'_, ProjectedRelay> {
    pub(super) fn relay_site(&self) -> ProjectedRelaySite<'_> {
        ProjectedRelaySite { prepared: self.prepared, caller: &self.caller, relay: &self.effects }
    }
}

pub(super) struct OwnedArgumentPlacement {
    pub(super) selected: SemanticFlowPoint,
    pub(super) formal: usize,
    pub(super) caller_allocation: LocalStoragePlan,
    pub(super) returned_owner: Option<usize>,
}

/// The saved backing and physical placement must both originate in this
/// Prepare snapshot. The new slot value is deliberately not an input.
pub(super) struct PreviousEmissionPlan<'p> {
    prepared: &'p PreparedScalarProject,
    context: Context,
    allocator: Option<AllocatorReceipt>,
    rows: Vec<AnchoredRelease>,
}

pub(super) struct BoundPreviousEmission<'a> {
    pub(super) allocator: Option<&'a AllocatorReceipt>,
    pub(super) releases: &'a [AnchoredRelease],
}

impl PreviousEmissionPlan<'_> {
    pub(super) fn bind(&self, prepared: &PreparedScalarProject, context: &Context)
        -> Result<BoundPreviousEmission<'_>, OpenReleaseSchedule>
    {
        if std::ptr::eq(self.prepared, prepared) && &self.context == context {
            Ok(BoundPreviousEmission { allocator: self.allocator.as_ref(), releases: &self.rows })
        } else {
            Err(OpenReleaseSchedule::MissingAnchor)
        }
    }
}

/// An allocator-qualified field carries its own resource receipt. A
/// saved previous field and the installed successor never use the same
/// receiver even if both were written to the same typed path.
pub(super) struct QualifiedFieldEmissionPlan<'p> {
    prepared: &'p PreparedScalarProject,
    context: Context,
    allocator: AllocatorReceipt,
    rows: Vec<AnchoredFieldRelease>,
}

pub(super) struct QualifiedElementEmissionPlan<'p> {
    prepared: &'p PreparedScalarProject,
    context: Context,
    pub(super) allocator: AllocatorReceipt,
    pub(super) publication: ownership_analysis::AnchoredFieldPublication,
    array_type: SemanticType,
    needs_extent: bool,
    output: usize,
    pub(super) reads: super::SemanticReads,
}

/// Exact backend binding for a descriptor installed under a prepared
/// local, with each ordinary inline field identified nominally.
#[derive(Clone, Copy)]
pub(crate) struct ProjectedFieldElementSite<'p> {
    prepared: &'p PreparedScalarProject,
    scope: &'p super::SemanticExecutionAddress,
    instance: Option<&'p super::SemanticInstanceId>,
    installation: SemanticFlowPoint,
    receiver: usize,
    output: usize,
    field_path: &'p [super::ownership_subplaces::Segment],
    publications: &'p [ownership_analysis::AnchoredHandoff],
}

impl ProjectedFieldElementSite<'_> {
    pub(crate) fn installation(
        &self, prepared: &PreparedScalarProject, scope: &super::SemanticExecutionAddress,
        instance: Option<&super::SemanticInstanceId>,
    ) -> Option<(SemanticFlowPoint, usize)> {
        (std::ptr::eq(self.prepared, prepared) && self.scope == scope && self.instance == instance)
            .then_some((self.installation, self.receiver))
    }

    pub(crate) fn installed_fields(
        &self, prepared: &PreparedScalarProject, scope: &super::SemanticExecutionAddress,
        instance: Option<&super::SemanticInstanceId>, installation: SemanticFlowPoint, receiver: usize,
    ) -> Option<impl Iterator<Item = (&super::SemanticNominalId, &str)> + '_> {
        use super::ownership_subplaces::Segment;
        if self.installation(prepared, scope, instance) != Some((installation, receiver)) {
            return None;
        }
        Some(self.field_path.iter().map(|segment| match segment {
            Segment::Field { owner, name } => (owner, name.as_str()),
            Segment::Index(_) => unreachable!("field-only path was sealed by the owner plan"),
        }))
    }

    pub(crate) fn same_installed_descriptor(&self, other: &Self) -> bool {
        std::ptr::eq(self.prepared, other.prepared) && self.scope == other.scope
            && self.instance == other.instance && self.installation == other.installation
            && self.receiver == other.receiver && self.field_path == other.field_path
    }

    pub(crate) fn output(&self) -> usize { self.output }

    pub(crate) fn publication_edge(&self) -> Option<SemanticFlowEdge> {
        let [publication] = self.publications else { return None; };
        (matches!(publication.edge.to, SemanticFlowPoint::Leave(SemanticNode::Block(_)))
            && publication.edge.guard == SemanticFlowGuard::Next).then_some(publication.edge)
    }

    pub(crate) fn publishes_on(&self, edge: SemanticFlowEdge) -> bool {
        self.publications.iter().any(|row| row.edge == edge)
    }
}

impl QualifiedElementEmissionPlan<'_> {
    pub(super) fn projected_site(&self) -> Option<ProjectedFieldElementSite<'_>> {
        use super::{SemanticLocalSlot, SemanticStorageFact};
        use super::ownership_subplaces::Segment;
        let SemanticStorageFact::Local(SemanticLocalSlot::Item { block, item, slot }) =
            self.publication.descriptor.storage_root()? else { return None; };
        let field_path = self.publication.descriptor.suffix();
        let Segment::Field { owner, name } = field_path.last()? else { return None; };
        if field_path.iter().any(|part| !matches!(part, Segment::Field { .. })) { return None; }
        let ResourcePort::Field { field: SemanticProjection::Field {
            owner: prepared_owner, name: prepared_name, bits: None, raw_receiver: false,
        }, .. } = &self.publication.field else { return None; };
        if owner != prepared_owner || name != prepared_name { return None; }
        Some(ProjectedFieldElementSite {
            prepared: self.prepared, scope: &self.context.scope, instance: self.context.instance.as_ref(),
            installation: SemanticFlowPoint::Install { block: *block, item: *item }, receiver: *slot,
            output: self.output, field_path, publications: &self.publication.handoffs,
        })
    }

    pub(super) fn bind(
        &self, prepared: &PreparedScalarProject, context: &Context,
    ) -> Option<(&AllocatorReceipt, &ownership_analysis::AnchoredFieldPublication)> {
        (std::ptr::eq(self.prepared, prepared) && &self.context == context)
            .then_some((&self.allocator, &self.publication))
    }
}

/// The storage placement captures this actual selected callback. The
/// release can never fetch a replacement allocator from the same slot.
#[derive(Clone)]
pub(super) struct AllocatorReceipt {
    pub(super) sampled_at: SemanticFlowPoint,
    pub(super) acquired: SemanticFlowEdge,
    pub(super) callback: SemanticProjection,
}

pub(super) struct BoundQualifiedFieldEmission<'a> {
    pub(super) allocator: &'a AllocatorReceipt,
    pub(super) releases: &'a [AnchoredFieldRelease],
}

impl QualifiedFieldEmissionPlan<'_> {
    pub(super) fn bind(&self, prepared: &PreparedScalarProject, context: &Context)
        -> Result<BoundQualifiedFieldEmission<'_>, OpenReleaseSchedule>
    {
        if std::ptr::eq(self.prepared, prepared) && &self.context == context {
            Ok(BoundQualifiedFieldEmission { allocator: &self.allocator, releases: &self.rows })
        } else {
            Err(OpenReleaseSchedule::MissingAnchor)
        }
    }
}

/// A Build consumer passes the layouts it actually chose. Region
/// effects only validate authored release; they cannot emit an extra
/// free_all or release a member through an individual heap callback.
pub(super) struct LocalRegionRequest<'a> {
    pub(super) owner: &'a ResourcePort,
    pub(super) acquired: &'a [SemanticFlowEdge],
    pub(super) materialized_members: &'a [LocalStoragePlan],
}

pub(super) struct LocalRegionEmission<'p> {
    prepared: &'p PreparedScalarProject,
    context: Context,
    proof: AnchoredRegionProof,
}

impl LocalRegionEmission<'_> {
    pub(super) fn bind(&self, prepared: &PreparedScalarProject, context: &Context)
        -> Result<&AnchoredRegionProof, OpenReleaseSchedule>
    {
        if std::ptr::eq(self.prepared, prepared) && &self.context == context {
            Ok(&self.proof)
        } else {
            Err(OpenReleaseSchedule::MissingAnchor)
        }
    }
}

fn unique_port(ports: &[ResourcePort], requested: &ResourcePort) -> Result<usize, OpenReleaseSchedule> {
    let mut selected = ports.iter().enumerate().filter(|(_, row)| *row == requested);
    let (index, _) = selected.next().ok_or(OpenReleaseSchedule::MissingAnchor)?;
    if selected.next().is_some() { return Err(OpenReleaseSchedule::NoBranchPartition); }
    Ok(index)
}

fn placement_for_binding(
    local: &LocalOriginFacts, plan: &LocalStoragePlan,
) -> Result<Placement, OpenReleaseSchedule> {
    let LocalPlacement::Owned(edge) = plan.placement else { return Err(OpenReleaseSchedule::MissingAnchor); };
    let receiver = local.resource_ports().binding_index(&plan.receiver)?;
    let materialization = local.find_emission_edge(edge)?;
    Ok(Placement { receiver, materialization })
}

pub(super) struct BoundEnvironmentCell {
    pub(super) placement: EnvironmentPlacementProof,
    pub(super) logical_owner: Option<ResourcePort>,
    pub(super) escape_boundaries: Vec<EnvironmentBoundary>,
}

pub(super) struct EnvironmentEmission<'p> {
    prepared: &'p PreparedScalarProject,
    context: Context,
    cells: Vec<BoundEnvironmentCell>,
}

impl EnvironmentEmission<'_> {
    pub(super) fn bind(&self, prepared: &PreparedScalarProject, context: &Context)
        -> Result<&[BoundEnvironmentCell], OpenReleaseSchedule>
    {
        if std::ptr::eq(self.prepared, prepared) && &self.context == context {
            Ok(&self.cells)
        } else {
            Err(OpenReleaseSchedule::MissingAnchor)
        }
    }
}

/// Keep each proven schedule and its precise control partition. Order
/// between independent resources is not re-derived by this projection.
pub(super) struct LocalEmissionPlan<'p> {
    prepared: &'p PreparedScalarProject,
    context: Context,
    storage: Vec<LocalStoragePlan>,
    allocators: Vec<(ResourcePort, AllocatorReceipt)>,
    selected_named: HashMap<(SemanticFlowPoint, usize), NamedSlot>,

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

/// The ordinary named-object bridge can retire a locally installed
/// backing without a second owner lookup or invented branch condition.
/// A source transfer or a conditional proof requires the full plan, not
/// treatment as another ordinary scope release.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct NamedRetirement {
    pub(crate) installed: SemanticFlowPoint,
    pub(crate) receiver: usize,
    pub(crate) endpoint: SemanticFlowEdge,
    pub(crate) guard: NamedRetirementGuard,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum NamedRetirementGuard {
    ProvenLive,
    /// The allocator success bit already stored by this declaration,
    /// not a new null/access test or a lexical guess about the owner.
    ExistingMaterialized { birth: SemanticFlowEdge },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum NamedDisposition {
    ValueOnly,
    FrameSlot,
    NoImplicitRetirement,
    Retire(NamedRetirement),
}

struct NamedSlot {
    index: usize,
    disposition: Option<NamedDisposition>,
}

fn named_scope_disposition(
    local: &LocalOriginFacts, resource: &ResourcePort, releases: &[AnchoredRelease],
) -> Option<NamedDisposition> {
    let ResourcePort::Binding { installed, receiver, .. } = resource else { return None; };
    let action = match releases {
        [] => return Some(NamedDisposition::NoImplicitRetirement),
        [action] => action,
        _ => return None,
    };
    let edge = action.edge;
    if &action.holder != resource || edge.guard != SemanticFlowGuard::Next
        || !matches!(edge.to, SemanticFlowPoint::Leave(SemanticNode::Block(_)))
    {
        return None;
    }
    let &target = local.points.get(&edge.to)?;
    let incoming = local.topology().only_reachable_incoming(target)?;
    if local.find_emission_edge(edge).ok() != Some(incoming) { return None; }
    let guard = match &action.guard {
        ownership_analysis::ReleaseGuard::ProvenLive => NamedRetirementGuard::ProvenLive,
        ownership_analysis::ReleaseGuard::MaterializedAt(birth) =>
            NamedRetirementGuard::ExistingMaterialized { birth: *birth },
        ownership_analysis::ReleaseGuard::Predecessors(_)
        | ownership_analysis::ReleaseGuard::ReturnedOwner { .. } => return None,
    };
    Some(NamedDisposition::Retire(NamedRetirement {
        installed: *installed, receiver: *receiver, endpoint: edge, guard,
    }))
}

impl BoundLocalEmission<'_, '_> {
    pub(super) fn storage(&self) -> &[LocalStoragePlan] {
        &self.plan.storage
    }

    pub(super) fn named_retirement(&self, resource: &ResourcePort)
        -> Result<NamedDisposition, OpenReleaseSchedule>
    {
        use OpenReleaseSchedule::{MissingAnchor, NoBranchPartition};
        let ResourcePort::Binding { installed, receiver, .. } = resource else { return Err(MissingAnchor); };
        let slot = self.plan.selected_named.get(&(*installed, *receiver)).ok_or(MissingAnchor)?;
        if self.plan.storage.get(slot.index).is_none_or(|plan| &plan.receiver != resource) {
            return Err(MissingAnchor);
        }
        slot.disposition.ok_or(NoBranchPartition)
    }

    pub(super) fn captured_allocators(&self) -> &[(ResourcePort, AllocatorReceipt)] {
        &self.plan.allocators
    }

    pub(super) fn releases_on(&self, edge: SemanticFlowEdge) -> impl Iterator<Item = &AnchoredRelease> {
        self.plan.releases.get(&(edge.from, edge.to)).into_iter().flatten()
            .filter(move |row| row.edge == edge)
    }
}

/// A checked formal or an ordinary module cell can publish its
/// existing observation alongside an owned local result. Do not
/// make a fresh owner for storage outside this activation.
fn published_borrowed_loans<'a>(
    observed: &'a super::ownership_flow::BodyObservations, output: usize,
    borrowed: &HashSet<super::ownership_origins::Loan>,
) -> Option<&'a [super::ownership_origins::Loan]> {
    let loans = observed.call_ports.outputs.get(&output)?;
    (!loans.is_empty() && loans.iter().all(|loan| borrowed.contains(loan))).then_some(loans)
}

fn nonowning_return(
    local: &LocalOriginFacts, observed: &super::ownership_flow::BodyObservations, output: usize,
    loans: &[super::ownership_origins::Loan], solver: &super::ownership_origins::Origins<'_>,
) -> bool {
    let mut returned = local.checked_returns.iter().filter(|row| row.0 == output);
    let Some(&(_, at, origin)) = returned.next() else { return false; };
    if at != local.completion || returned.next().is_some() { return false; }
    // Effectful reference calls are handled by their separate
    // ownership-boundary rules; a mere occurrence is not authority.
    if !observed.reachable_calls.is_empty() || !observed.resources.is_empty() {
        return false;
    }
    solver.always_resolved_by(at, origin, &loans.iter().copied().collect(), Some(&local.authored_null_values))
}

fn direct_local_return_placement(
    local: &LocalOriginFacts, observed: &super::ownership_flow::BodyObservations,
    output: usize,
) -> Result<Placement, OpenReleaseSchedule> {
    use super::ownership_prepare::PlaceRoot;
    let loans = observed.call_ports.outputs.get(&output).ok_or(OpenReleaseSchedule::MissingAnchor)?;
    let mut root = None;
    let mut count = 0;
    let one = (loans.len() == 1).then(|| loans[0]);
    let many = one.is_none().then(|| loans.iter().copied().collect::<HashSet<_>>());
    for site in local.sites.iter().filter(|site| one == Some(site.loan)
        || many.as_ref().is_some_and(|members| members.contains(&site.loan)))
    {
        let PlaceRoot::Storage(storage) = &site.place.root else {
            return Err(OpenReleaseSchedule::MissingAnchor);
        };
        if root.replace(storage).is_some_and(|old| old != storage) {
            return Err(OpenReleaseSchedule::NoBranchPartition);
        }
        count += 1;
    }
    if count != loans.len() {
        return Err(OpenReleaseSchedule::MissingAnchor);
    }
    let root = root.ok_or(OpenReleaseSchedule::MissingAnchor)?;
    let mut installed = local.bindings.iter().enumerate().filter(|(_, binding)| &binding.storage == root);
    let (receiver, site) = installed.next().ok_or(OpenReleaseSchedule::MissingAnchor)?;
    if !site.initializes_value {
        return Err(OpenReleaseSchedule::MissingAnchor);
    }
    if installed.next().is_some() {
        return Err(OpenReleaseSchedule::NoBranchPartition);
    }
    let materialization = if let Some(success) = site.success_edge {
        success
    } else {
        let [next] = local.topology().outgoing(site.install) else {
            return Err(OpenReleaseSchedule::NoBranchPartition);
        };
        *next
    };
    Ok(Placement { receiver, materialization })
}

fn add_producer_family(
    local: &LocalOriginFacts, observed: &super::ownership_flow::BodyObservations, placement: Placement, output: usize,
    outputs: &mut BTreeMap<usize, std::sync::Arc<ownership_analysis::PlannedOwnerHandoff>>,
) -> Result<(), OpenReleaseSchedule> {
    let derived = std::sync::Arc::new(
        ownership_analysis::local_reference_owner_handoff(local, observed, placement, output)?
    );
    for &alias in &derived.returned_alias_outputs {
        if outputs.insert(alias, derived.clone()).is_some() {
            return Err(OpenReleaseSchedule::NoBranchPartition);
        }
    }
    Ok(())
}

fn element_has_inline_array_owner(
    session: &mut super::SemanticQuerySession<'_>, ty: &SemanticType,
    known: &mut HashMap<super::SemanticNominalId, Option<bool>>,
) -> Result<bool, OpenReleaseSchedule> {
    use super::{SemanticDefinition, SemanticFact, SemanticNominalId, SemanticNominalKind, SemanticQuery};
    use OpenReleaseSchedule::{MissingAnchor, Route};
    let (module, name, kind) = match ty {
        SemanticType::RuntimeArray { .. } => return Ok(true),
        SemanticType::Array { element, length } => {
            return if *length == 0 { Ok(false) } else { element_has_inline_array_owner(session, element, known) };
        }
        SemanticType::Struct { module, name } => (module, name, SemanticNominalKind::Struct),
        SemanticType::Enum { module, name } => (module, name, SemanticNominalKind::Enum),
        SemanticType::TypeParameter(_) => return Err(Route(PendingRoute::UnresolvedTransport)),
        // No walk behind references, raw pointers or callable descriptors.
        _ => return Ok(false),
    };
    let id = SemanticNominalId { module: module.clone(), name: name.clone(), kind };
    if let Some(answer) = known.get(&id) { return answer.ok_or(MissingAnchor); }
    known.insert(id.clone(), None);
    let SemanticFact::Definition(definition) = super::ownership_prepare::read(session, SemanticQuery::NominalDefinition(id.clone()))
        .map_err(|_| MissingAnchor)? else { return Err(MissingAnchor); };
    fn any_inline<'a>(
        session: &mut super::SemanticQuerySession<'_>,
        known: &mut HashMap<super::SemanticNominalId, Option<bool>>,
        fields: impl IntoIterator<Item = &'a SemanticType>,
    ) -> Result<bool, OpenReleaseSchedule> {
        for field in fields {
            if element_has_inline_array_owner(session, field, known)? { return Ok(true); }
        }
        Ok(false)
    }
    let owned = match &definition {
        SemanticDefinition::Struct { fields, .. } => any_inline(session, known, fields.iter().map(|row| &row.ty))?,
        SemanticDefinition::Enum { variants, .. } => any_inline(session, known, variants.iter().flat_map(|row| &row.payload))?,
    };
    known.insert(id, Some(owned));
    Ok(owned)
}

fn append_qualified_publication<'p>(
    field: QualifiedElementEmissionPlan<'p>, shape: OwnerResultSlot,
    outputs: &mut BTreeMap<usize, std::sync::Arc<ownership_analysis::PlannedOwnerHandoff>>,
    fields: &mut BTreeMap<usize, (QualifiedElementEmissionPlan<'p>, OwnerResultSlot)>,
) -> Result<(), OpenReleaseSchedule> {
    let output = field.output;
    if outputs.contains_key(&output) || fields.contains_key(&output) {
        return Err(OpenReleaseSchedule::NoBranchPartition);
    }
    let publication = &field.publication;
    if fields.values().any(|(prior, _)| prior.publication.descriptor == publication.descriptor) {
        // An alias of an already transported descriptor is not a
        // second independent backing. It needs one shared group.
        return Err(OpenReleaseSchedule::NoBranchPartition);
    }
    let plan = ownership_analysis::PlannedOwnerHandoff {
        owns_on_all_normal_returns: true, local_releases: Vec::new(),
        returned_owner: publication.handoffs.clone(),
        returned_addresses: vec![publication.address.clone()],
        returned_alias_outputs: vec![output],
        original_backing: Some(ownership_analysis::OriginalBacking {
            resource: publication.field.clone(), acquired: field.allocator.acquired, ty: field.array_type.clone(),
        }),
        returned_allocator: Some(ownership_analysis::TransportedAllocator {
            owner: publication.allocator.clone(), captured_callback: field.allocator.clone(),
        }),
    };
    outputs.insert(output, std::sync::Arc::new(plan));
    fields.insert(output, (field, shape));
    Ok(())
}

fn direct_qualified_element_placement(
    local: &LocalOriginFacts, observed: &super::ownership_flow::BodyObservations,
    output: usize,
) -> Result<Option<LocalStoragePlan>, OpenReleaseSchedule> {
    use super::ownership_subplaces::{place_path, FieldDestination, Segment};
    if local.qualified_fields.is_empty() { return Ok(None); }
    let Some(loans) = observed.call_ports.outputs.get(&output) else { return Ok(None); };
    let mut selected = None;
    for loan in loans {
        let Some(path) = local.sites.get(loan.0).filter(|site| site.loan == *loan)
            .and_then(|site| place_path(&site.place)) else { continue; };
        let Some(root) = path.storage_root() else { continue; };
        for qualifier in &local.qualified_field_routes {
            for destination in &qualifier.destinations {
                let FieldDestination::Installed(descriptor) = &destination.destination else { continue; };
                if descriptor.storage_root() == Some(root)
                    && matches!(path.suffix().strip_prefix(descriptor.suffix()), Some([Segment::Index(_)]))
                {
                    // A conditional or merged descriptor is not the
                    // same as the unique backed field handled here.
                    if loans.len() != 1 || qualifier.open || selected.replace(qualifier.qualification).is_some() {
                        return Err(OpenReleaseSchedule::NoBranchPartition);
                    }
                }
            }
        }
    }
    let Some(index) = selected else { return Ok(None); };
    let site = local.qualified_fields.get(index).ok_or(OpenReleaseSchedule::MissingAnchor)?;
    let receiver = local.resource_ports().fields.get(index).ok_or(OpenReleaseSchedule::MissingAnchor)?.clone();
    let [edge] = local.topology().outgoing(site.at) else { return Err(OpenReleaseSchedule::NoBranchPartition); };
    Ok(Some(LocalStoragePlan { receiver,
        placement: LocalPlacement::Owned(ownership_analysis::edge_anchor(local, *edge)?) }))
}

impl<'p> OwnershipDerivation<'p> {
    /// Resolve a materialization from the actual local storage root of
    /// all reaching returned loans. This is a placement candidate, not
    /// escape authorization: the exact owner route below still must close.
    /// This placement and the backing representation are selected by
    /// emission, then joined to the same caller/producer obligation
    /// engine used for other projected references.
    pub(super) fn owner_result_abi_for_qualified_element(
        &self, callee: &Context, placement: &LocalStoragePlan, output: usize, shape: OwnerResultSlot,
    ) -> Result<OwnerResultAbi<'p>, OpenReleaseSchedule> {
        self.owner_result_abi_for_qualified_elements(callee, [(placement, output, shape)])
    }

    pub(super) fn owner_result_abi_for_qualified_elements<'a>(
        &self, callee: &Context,
        selected: impl IntoIterator<Item = (&'a LocalStoragePlan, usize, OwnerResultSlot)>,
    ) -> Result<OwnerResultAbi<'p>, OpenReleaseSchedule> {
        let mut fields = BTreeMap::<usize, (QualifiedElementEmissionPlan<'p>, OwnerResultSlot)>::new();
        let mut outputs = BTreeMap::new();
        for (placement, output, shape) in selected {
            if !matches!(shape, OwnerResultSlot::Projected | OwnerResultSlot::ProjectedArray)
                || fields.contains_key(&output)
            { return Err(OpenReleaseSchedule::MissingAnchor); }
            let field = self.qualified_element_emission_plan(callee, placement, output)?;
            append_qualified_publication(field, shape, &mut outputs, &mut fields)?;
        }
        if fields.is_empty() { return Err(OpenReleaseSchedule::MissingAnchor); }
        Ok(OwnerResultAbi { prepared: self.prepared, callee: callee.clone(), outputs, fields })
    }

    pub(super) fn owner_result_abi_for_direct_local_return(
        &self, callee: &Context, output: usize,
    ) -> Result<OwnerResultAbi<'p>, OpenReleaseSchedule> {
        self.owner_result_abi_for_direct_local_returns(callee, [output])
    }

    /// Names, receiver order and caller retention choices cannot pick an
    /// ABI layout. Distinct backings and shared alias lanes are assembled
    /// once for all requested outputs in this exact prepared producer.
    pub(super) fn owner_result_abi_for_direct_local_returns(
        &self, callee: &Context, requested: impl IntoIterator<Item = usize>,
    ) -> Result<OwnerResultAbi<'p>, OpenReleaseSchedule> {
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(callee)
            else { return Err(OpenReleaseSchedule::MissingAnchor); };
        let requested = requested.into_iter().collect::<BTreeSet<_>>();
        let mut outputs = BTreeMap::new();
        let mut fields = BTreeMap::new();
        let mut formal_solver = None;
        use super::ownership_flow::IncomingSource;
        let mut borrowed = local.incoming_loans.iter().filter_map(|input| {
            matches!(input.source, IncomingSource::Parameter { ty: SemanticType::CheckedReference { .. }, .. })
                .then_some(input.loan)
        }).collect::<HashSet<_>>();
        let mut module_cells = HashMap::new();
        for site in &local.sites {
            use super::{SemanticExecutionAddress, SemanticStorageFact};
            use super::ownership_prepare::PlaceRoot;
            let PlaceRoot::Storage(storage @ SemanticStorageFact::Module(symbol)) = &site.place.root else { continue };
            if !site.place.steps.is_empty() || !matches!(&site.place.ty, SemanticType::Primitive(_)) { continue; }
            let ordinary = module_cells.entry(storage).or_insert_with(|| {
                let module = Context { scope: SemanticExecutionAddress::ModuleInitialization(symbol.module.clone()), instance: None };
                let Some(BodyDerivation::Observed { local: body, .. }) = self.bodies.get(&module) else { return false; };
                let mut bindings = body.bindings.iter().filter(|binding| &binding.storage == storage);
                let Some(cell) = bindings.next() else { return false; };
                bindings.next().is_none() && cell.ty == site.place.ty && cell.initializes_value
                    && cell.allocator.is_none() && cell.success_edge.is_none() && cell.failure_edge.is_none()
            });
            if *ordinary { borrowed.insert(site.loan); }
        }
        for output in requested {
            if outputs.contains_key(&output) { continue; }
            if let Some(loans) = published_borrowed_loans(observed, output, &borrowed) {
                let solver = formal_solver.get_or_insert_with(|| super::ownership_origins::Origins::new(&local.graph));
                if !nonowning_return(local, observed, output, loans, solver) {
                    return Err(OpenReleaseSchedule::NoBranchPartition);
                }
                continue;
            }
            if let Some(placement) = direct_qualified_element_placement(local, observed, output)? {
                let field = self.qualified_element_emission_plan(callee, &placement, output)?;
                let shape = if field.needs_extent { OwnerResultSlot::ProjectedArray } else { OwnerResultSlot::Projected };
                append_qualified_publication(field, shape, &mut outputs, &mut fields)?;
                continue;
            }
            if !local.authored_null_values.is_empty()
                && observed.call_ports.outputs.get(&output).is_none_or(Vec::is_empty)
            {
                let mut returned = local.checked_returns.iter().filter(|row| row.0 == output);
                if let Some(&(_, at, origin)) = returned.next() {
                    if at == local.completion && returned.next().is_none() {
                        let solver = formal_solver.get_or_insert_with(|| super::ownership_origins::Origins::new(&local.graph));
                        if solver.always_resolved_by(at, origin, &HashSet::new(), Some(&local.authored_null_values)) {
                            continue;
                        }
                    }
                }
            }
            let placement = direct_local_return_placement(local, observed, output)?;
            add_producer_family(local, observed, placement, output, &mut outputs)?;
        }
        Ok(OwnerResultAbi { prepared: self.prepared, callee: callee.clone(), outputs, fields })
    }

    pub(super) fn owner_result_abi(
        &self, callee: &Context, selected: &[OwnerResultPlacement],
    ) -> Result<OwnerResultAbi<'p>, OpenReleaseSchedule> {
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(callee)
            else { return Err(OpenReleaseSchedule::MissingAnchor); };
        let mut outputs = BTreeMap::new();
        for row in selected {
            if outputs.contains_key(&row.output) {
                return Err(OpenReleaseSchedule::NoBranchPartition);
            }
            let request = placement_for_binding(local, &row.allocation)?;
            add_producer_family(local, observed, request, row.output, &mut outputs)?;
        }
        Ok(OwnerResultAbi { prepared: self.prepared, callee: callee.clone(), outputs, fields: BTreeMap::new() })
    }

    fn callee_birth(
        &self,
        caller: &Context,
        request: &CallResultPlacement,
    ) -> Result<Placement, OpenArgumentHandoff> {
        use OpenArgumentHandoff as Open;
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(caller)
            else { return Err(Open::OpaqueCall); };
        let mut selected = observed.reachable_calls.iter().filter_map(|&index| {
            let call = &local.calls[index].invocation;
            (call.selection == request.selected).then_some(index)
        });
        let invocation = selected.next().ok_or(Open::OpaqueCall)?;
        if selected.next().is_some() { return Err(Open::OpaqueCall); }
        let callee = self.unique_observed_callee(caller, invocation)?;
        let Some(BodyDerivation::Observed { local: body, .. }) = self.bodies.get(&callee)
            else { return Err(Open::OpaqueCall); };
        placement_for_binding(body, &request.allocation_in_callee).map_err(Open::Callee)
    }

    pub(super) fn discard_emission_plan(
        &self, caller: &Context, request: &CallResultPlacement,
    ) -> Result<InvocationEmission<'p, DiscardedReferenceBoundary>, OpenArgumentHandoff> {
        let placement = self.callee_birth(caller, request)?;
        let effects = self.standard_discarded_returned_reference(caller, request.selected, request.output, placement)?;
        if effects.owner_handoff.requires_original_base() {
            // Passing the checked result itself does not supply the
            // allocation base. No address reconstruction or fallback.
            return Err(OpenArgumentHandoff::Caller(OpenReleaseSchedule::MissingOriginalBackingReceipt {
                executed: effects.executed, output: request.output,
            }));
        }
        if effects.owner_handoff.returned_allocator.is_some() {
            return Err(OpenArgumentHandoff::Caller(OpenReleaseSchedule::MissingCapturedAllocatorReceipt {
                executed: effects.executed, output: request.output,
            }));
        }
        Ok(InvocationEmission { prepared: self.prepared, caller: caller.clone(), effects })
    }

    pub(super) fn returned_reference_emission_plan(
        &self, caller: &Context, request: &CallResultPlacement,
    ) -> Result<InvocationEmission<'p, ReturnedReferenceBoundary>, OpenArgumentHandoff> {
        let placement = self.callee_birth(caller, request)?;
        let effects = self.standard_returned_reference_boundary(caller, request.selected, request.output, placement)?;
        if effects.owner_handoff.requires_original_base() {
            // Passing the checked result itself does not supply the
            // allocation base. No address reconstruction or fallback.
            return Err(OpenArgumentHandoff::Caller(OpenReleaseSchedule::MissingOriginalBackingReceipt {
                executed: effects.executed, output: request.output,
            }));
        }
        if effects.owner_handoff.returned_allocator.is_some() {
            return Err(OpenArgumentHandoff::Caller(OpenReleaseSchedule::MissingCapturedAllocatorReceipt {
                executed: effects.executed, output: request.output,
            }));
        }
        Ok(InvocationEmission { prepared: self.prepared, caller: caller.clone(), effects })
    }

    /// Classify the real checked-output consumers once for the entire
    /// physical group. An open or mixed route is not a different kind of
    /// successful transfer and is not tried against a legacy convention.
    pub(super) fn projected_transport_inventory(&self) -> ProjectedTransportInventory<'p> {
        let mut producers = BTreeMap::new();
        let mut invocations = HashMap::new();
        let mut opaque_providers = HashSet::new();
        for (caller, body) in &self.bodies {
            let BodyDerivation::Observed { local, observed, .. } = body else { continue; };
            for &index in &observed.reachable_calls {
                let call = &local.calls[index].invocation;
                if call.call.signature.outputs.iter().all(|ty| matches!(ty,
                    SemanticType::Primitive(_) | SemanticType::RawPointer(_)))
                {
                    // These outputs do not carry a checked owner's ABI
                    // receipt. Their resource/alias effects are still
                    // validated by the independent body observations.
                    continue;
                }
                let Ok(callee) = self.unique_observed_callee(caller, index) else {
                    opaque_providers.insert((caller.clone(), call.selection));
                    continue;
                };
                let producer = producers.entry(callee.clone()).or_insert_with(|| {
                    let Some(BodyDerivation::Observed { local, .. }) = self.bodies.get(&callee)
                        else { return Err(OpenReleaseSchedule::MissingAnchor); };
                    self.owner_result_abi_for_direct_local_returns(&callee,
                        local.checked_returns.iter().map(|&(lane, _, _)| lane))
                });
                let Ok(abi) = producer else { continue; };
                let Ok(known) = abi.bind(self.prepared, &callee) else { continue; };
                for &lane in known.keys() {
                    if !matches!(abi.grouped_output_slot(self.prepared, &callee, lane),
                        Ok(OwnerResultSlot::Projected | OwnerResultSlot::ProjectedArray)) {
                        continue;
                    }
                    let subject = (caller.clone(), call.selection, lane);
                    let result = self.projected_invocation_use(caller, call.selection, lane, abi);
                    invocations.entry(subject)
                        .and_modify(|event| *event = Err(OpenArgumentHandoff::Caller(OpenReleaseSchedule::NoBranchPartition)))
                        .or_insert(result);
                }
            }
        }
        ProjectedTransportInventory { producers, invocations, opaque_providers }
    }

    pub(super) fn projected_invocation_use(
        &self, caller: &Context, selection: SemanticFlowPoint, output: usize, abi: &OwnerResultAbi<'_>,
    ) -> Result<ProjectedInvocationUse<'p>, OpenArgumentHandoff> {
        use super::ownership_transport::TransferTarget;
        use OpenArgumentHandoff as Open;
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(caller)
            else { return Err(Open::OpaqueCall); };
        let mut selected = observed.reachable_calls.iter().filter_map(|&index| {
            let call = &local.calls[index].invocation;
            (call.selection == selection).then_some((index, call))
        });
        let (index, call) = selected.next().ok_or(Open::OpaqueCall)?;
        if selected.next().is_some() { return Err(Open::OpaqueCall); }
        let callee = self.unique_observed_callee(caller, index)?;
        let (owner, _) = abi.bind_projected_call(self.prepared, &callee, output).map_err(Open::Callee)?;
        let body = abi.bind(self.prepared, &callee).map_err(Open::Callee)?;
        let group = &body.get(&owner).ok_or(Open::OpaqueCall)?.returned_alias_outputs;
        let SemanticFlowPoint::Execute(SemanticNode::Expression(producer)) = call.execution
            else { return Err(Open::OpaqueCall); };
        let mut retained: Option<usize> = None;
        let mut returned = 0;
        let mut consumed = BTreeSet::new();
        for use_site in local.transfers.iter().filter(|row|
            row.producer == producer && group.binary_search(&row.projection).is_ok())
        {
            if !consumed.insert(use_site.projection) {
                return Err(Open::Caller(OpenReleaseSchedule::NoBranchPartition));
            }
            match use_site.target {
                TransferTarget::DiscardedOutput { .. } => {}
                TransferTarget::Binding(_) | TransferTarget::Assignment { .. } =>
                    retained = Some(retained.map_or(use_site.projection, |prior| prior.min(use_site.projection))),
                TransferTarget::Published { .. } => returned += 1,
                _ => return Err(Open::Caller(OpenReleaseSchedule::Route(PendingRoute::UnresolvedTransport))),
            }
        }
        if consumed.len() != group.len() {
            return Err(Open::OpaqueCall);
        }
        let bound_loan_is_published = retained.is_some() && local.call_loans.iter().any(|row|
            row.invocation == index && row.projection.is_none() && group.binary_search(&row.output).is_ok()
            && observed.call_ports.outputs.values().any(|loans| loans.contains(&row.loan)));
        if returned == group.len() || bound_loan_is_published {
            self.projected_direct_relay(caller, selection, owner, abi).map(ProjectedInvocationUse::Relay)
        } else if returned != 0 {
            Err(Open::Caller(OpenReleaseSchedule::NoBranchPartition))
        } else if let Some(retained) = retained {
            self.projected_retained_emission_plan(caller, selection, retained, abi).map(ProjectedInvocationUse::Retain)
        } else {
            self.projected_discard_emission_plan(caller, selection, owner, abi).map(ProjectedInvocationUse::Discard)
        }
    }

    pub(super) fn projected_discard_emission_plan(
        &self, caller: &Context, selection: SemanticFlowPoint, lane: usize, abi: &OwnerResultAbi<'_>,
    ) -> Result<InvocationEmission<'p, ProjectedInvocationResult<DiscardedReferenceBoundary>>, OpenArgumentHandoff> {
        let effects = self.discarded_reference_from_abi(caller, selection, lane, abi)?;
        let (owner_lane, presence) = abi.bind_projected_call(self.prepared, &effects.callee, lane)
            .map_err(OpenArgumentHandoff::Callee)?;
        if effects.output != owner_lane {
            return Err(OpenArgumentHandoff::Caller(OpenReleaseSchedule::MissingAnchor));
        }
        Ok(InvocationEmission { prepared: self.prepared, caller: caller.clone(),
            effects: ProjectedInvocationResult { owner_lane, presence, effects } })
    }

    pub(super) fn projected_retained_emission_plan(
        &self, caller: &Context, selection: SemanticFlowPoint, lane: usize, abi: &OwnerResultAbi<'_>,
    ) -> Result<InvocationEmission<'p, ProjectedInvocationResult<ReturnedReferenceBoundary>>, OpenArgumentHandoff> {
        let effects = self.returned_reference_from_abi(caller, selection, lane, abi)?;
        let (owner_lane, presence) = abi.bind_projected_call(self.prepared, &effects.callee, lane)
            .map_err(OpenArgumentHandoff::Callee)?;
        if effects.receiving_backing != (ResourcePort::ReturnedBacking { executed: effects.executed, output: owner_lane }) {
            return Err(OpenArgumentHandoff::Caller(OpenReleaseSchedule::MissingAnchor));
        }
        Ok(InvocationEmission { prepared: self.prepared, caller: caller.clone(),
            effects: ProjectedInvocationResult { owner_lane, presence, effects } })
    }

    pub(super) fn projected_direct_relay(
        &self, caller: &Context, selected: SemanticFlowPoint, source_lane: usize, abi: &OwnerResultAbi<'_>,
    ) -> Result<InvocationEmission<'p, ProjectedRelay>, OpenArgumentHandoff> {
        use super::ownership_transport::TransferTarget;
        use OpenArgumentHandoff as Open;
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(caller)
            else { return Err(Open::OpaqueCall); };
        let mut selected = observed.reachable_calls.iter().filter_map(|&index| {
            let call = &local.calls[index];
            (call.invocation.selection == selected).then_some((index, call))
        });
        let (call_index, call) = selected.next().ok_or(Open::OpaqueCall)?;
        if selected.next().is_some() { return Err(Open::OpaqueCall); }
        let solver = super::ownership_origins::Origins::new(&local.graph);
        if solver.can_reissue(call.point) {
            return Err(Open::Caller(OpenReleaseSchedule::NoBranchPartition));
        }
        let topology = local.topology();
        // An action before the selected invocation cannot consume a
        // receipt that does not exist yet. After it, do not cross an
        // unrelated call or authored resource operation without a
        // proof of the reached effects on the imported owner.
        let mut reached = None;
        let mut after_call = |point: super::ownership_origins::Point|
            reached.get_or_insert_with(|| topology.reachable_from(call.point))[point.0];
        if observed.reachable_calls.iter().any(|&index| index != call_index && after_call(local.calls[index].point))
            || observed.resources.iter().any(|(event, _)| after_call(event.point))
        { return Err(Open::OpaqueCall); }
        let callee = self.unique_observed_callee(caller, call_index)?;
        let (from_owner_lane, presence) = abi.bind_projected_call(self.prepared, &callee, source_lane)
            .map_err(Open::Callee)?;
        let SemanticFlowPoint::Execute(SemanticNode::Expression(producer)) = call.invocation.execution
            else { return Err(Open::OpaqueCall); };
        let maps = abi.bind(self.prepared, &callee).map_err(Open::Callee)?;
        let group = &maps.get(&from_owner_lane).ok_or(Open::OpaqueCall)?.returned_alias_outputs;
        let mut targets = BTreeSet::new();
        let mut lanes = Vec::with_capacity(group.len());
        let mut local_install = None::<(SemanticFlowPoint, BTreeSet<usize>)>;
        let mut relay_loans = Vec::with_capacity(group.len());
        let mut direct = false;
        for &lane in group {
            let mut uses = local.transfers.iter().filter(|row| row.producer == producer && row.projection == lane);
            let Some(publication) = uses.next() else { return Err(Open::OpaqueCall); };
            if uses.next().is_some() { return Err(Open::Caller(OpenReleaseSchedule::NoBranchPartition)); }
            let template_loan = local.call_loans.iter().find(|row|
                row.invocation == call_index && row.output == lane && row.projection.is_none()).ok_or(Open::OpaqueCall)?;
            relay_loans.push(template_loan.loan);
            let allowed = HashSet::from([template_loan.loan]);
            let mut exits = local.checked_returns.iter().filter(|&&(_, point, origin)|
                point == local.completion && solver.always_carried_by(point, origin, &allowed));
            let &(output, _, _) = exits.next().ok_or(Open::OpaqueCall)?;
            if exits.next().is_some() || !targets.insert(output) {
                return Err(Open::Caller(OpenReleaseSchedule::NoBranchPartition));
            }
            match &publication.target {
                TransferTarget::Published { output: selected, .. }
                    if *selected == output && publication.commit == local.completion && local_install.is_none() =>
                    { direct = true; }
                TransferTarget::Binding(storage) if !direct => {
                    use super::ownership_prepare::{AccessIntent, PlaceRoot};
                    let binding = local.bindings.iter().find(|site| site.install == publication.commit && &site.storage == storage)
                        .ok_or(Open::OpaqueCall)?;
                    if binding.allocator.is_some() || binding.success_edge.is_some()
                        || !matches!(binding.ty, SemanticType::CheckedReference { .. })
                        || !matches!(storage, super::SemanticStorageFact::Local(_))
                        || topology.reachable_avoiding(local.graph.entry, local.completion, &[binding.install])
                        || observed.environment_cells.iter().any(|cell| cell.cell.owner == local.root && &cell.cell.storage == storage)
                        || local.places.iter().any(|row| matches!(&row.place.root, PlaceRoot::Storage(root) if root == storage)
                            && matches!(row.intent, AccessIntent::Write | AccessIntent::ExposeRawAddress | AccessIntent::Borrow(_))
                            && after_call(local.points[&row.point]))
                    {
                        return Err(Open::Caller(OpenReleaseSchedule::Route(PendingRoute::Escape)));
                    }
                    let installed = local.point_anchors[binding.install.0];
                    let (expected, receivers) = local_install.get_or_insert_with(|| (installed, BTreeSet::new()));
                    if *expected != installed || !receivers.insert(binding.position) {
                        return Err(Open::Caller(OpenReleaseSchedule::NoBranchPartition));
                    }
                }
                _ => return Err(Open::Caller(OpenReleaseSchedule::NoBranchPartition)),
            }
            lanes.push((lane, output));
        }
        let family = super::ownership_resources::region_loan_family(relay_loans, &observed.reborrow_grants);
        let may_escape_through_place = local_install.is_some() && local.places.iter().any(|row|
            matches!(row.intent, super::ownership_prepare::AccessIntent::Write |
                super::ownership_prepare::AccessIntent::ExposeRawAddress)
            && after_call(local.points[&row.point]));
        if may_escape_through_place
            || observed.referent_uses.iter().any(|row|
                row.mode == super::ownership_flow::ReferentIntent::RawAddress && after_call(row.at))
            || observed.escaping_captures().flat_map(|row| &row.possible_loans).any(|loan| family.contains(loan))
            || observed.call_ports.projected_outputs(local).flat_map(|(_, loans)| loans).any(|loan| family.contains(loan))
        {
            return Err(Open::Caller(OpenReleaseSchedule::Route(PendingRoute::Escape)));
        }
        let to_owner_lane = *targets.first().ok_or(Open::OpaqueCall)?;
        let exit = local.point_anchors[local.completion.0];
        if !matches!(exit, SemanticFlowPoint::Leave(SemanticNode::Block(_))) {
            return Err(Open::Caller(OpenReleaseSchedule::MissingAnchor));
        }
        let owner_shape = abi.grouped_output_slot(self.prepared, &callee, from_owner_lane).map_err(Open::Callee)?;
        Ok(InvocationEmission { prepared: self.prepared, caller: caller.clone(), effects: ProjectedRelay {
            executed: call.invocation.execution, exit, callee, from_owner_lane, to_owner_lane, presence, owner_shape, lanes, local_install,
        } })
    }

    pub(super) fn standard_argument_emission_plan(
        &self, caller: &Context, request: &OwnedArgumentPlacement,
    ) -> Result<InvocationEmission<'p, PlannedArgumentHandoff>, OpenArgumentHandoff> {
        let Some(BodyDerivation::Observed { local, .. }) = self.bodies.get(caller)
            else { return Err(OpenArgumentHandoff::OpaqueCall); };
        let placement = placement_for_binding(local, &request.caller_allocation).map_err(OpenArgumentHandoff::Caller)?;
        let effects = self.standard_call_handoff(caller, request.selected, request.formal, placement, request.returned_owner)?;
        Ok(InvocationEmission { prepared: self.prepared, caller: caller.clone(), effects })
    }

    pub(super) fn previous_emission_plan(
        &self,
        context: &Context,
        allocation: &LocalStoragePlan,
        saved: &ResourcePort,
    ) -> Result<PreviousEmissionPlan<'p>, OpenReleaseSchedule> {
        use OpenReleaseSchedule::MissingAnchor;
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(context)
            else { return Err(MissingAnchor); };
        let (LocalPlacement::Owned(edge), ResourcePort::PreviousBacking { snapshot, storage }) =
            (allocation.placement, saved) else { return Err(MissingAnchor); };
        let ports = local.resource_ports();
        let receiver = ports.binding_index(&allocation.receiver)?;
        if &local.bindings[receiver].storage != storage {
            return Err(MissingAnchor);
        }
        let materialization = local.find_emission_edge(edge)?;
        let mut discards = local.old_value_discards.iter().filter(|discard|
            local.point_anchors.get(discard.previous.0) == Some(snapshot)
            && discard.source == super::ownership_subplaces::Path::stored(storage));
        let discard = discards.next().ok_or(MissingAnchor)?;
        if discards.next().is_some() { return Err(MissingAnchor); }
        let rows = ownership_analysis::discarded_previous_owner_schedule(local, observed,
            Placement { receiver, materialization }, discard)?;
        let allocator = local.bindings[receiver].allocator.as_ref()
            .map(|selection| local.capture_allocator(selection, edge, materialization)).transpose()?;
        Ok(PreviousEmissionPlan { prepared: self.prepared, context: context.clone(), allocator, rows })
    }

    pub(super) fn qualified_field_emission_plan(
        &self,
        context: &Context,
        allocation: &LocalStoragePlan,
    ) -> Result<QualifiedFieldEmissionPlan<'p>, OpenReleaseSchedule> {
        use OpenReleaseSchedule::MissingAnchor;
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(context)
            else { return Err(MissingAnchor); };
        let (placement, allocator) = select_field_form(local, allocation)?;
        let rows = ownership_analysis::local_qualified_field_schedule(local, observed,
            &[placement]).pop().ok_or(MissingAnchor)??;
        Ok(QualifiedFieldEmissionPlan { prepared: self.prepared, context: context.clone(), allocator, rows })
    }

    /// Prepare supplies the actual nominal field and return signature.
    /// An address of the descriptor would also require the containing
    /// object; an indexed element may take the separate backing alone.
    pub(super) fn qualified_element_emission_plan(
        &self, context: &Context, allocation: &LocalStoragePlan, output: usize,
    ) -> Result<QualifiedElementEmissionPlan<'p>, OpenReleaseSchedule> {
        use super::{SemanticDefinition, SemanticFact, SemanticQuery};
        use OpenReleaseSchedule::{MissingAnchor, Route};
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(context)
            else { return Err(MissingAnchor); };
        let (placement, allocator) = select_field_form(local, allocation)?;
        let site = local.qualified_fields.get(placement.qualification).ok_or(MissingAnchor)?;
        let SemanticProjection::Field { owner, name, bits: None, raw_receiver: false } = &site.field else {
            return Err(MissingAnchor);
        };
        let mut session = self.prepared.semantic_queries();
        let read = |session: &mut super::SemanticQuerySession<'_>, query|
            super::ownership_prepare::read(session, query).map_err(|_| MissingAnchor);
        let SemanticFact::Definition(SemanticDefinition::Struct { fields, .. }) =
            read(&mut session, SemanticQuery::NominalDefinition(owner.clone()))? else { return Err(MissingAnchor); };
        let mut selected = fields.iter().filter(|field| field.name == *name);
        let field = selected.next().ok_or(MissingAnchor)?;
        if selected.next().is_some() { return Err(MissingAnchor); }
        let SemanticFact::ExecutionSignature(signature) =
            read(&mut session, SemanticQuery::ExecutionSignature(context.scope.clone()))? else { return Err(MissingAnchor); };
        let SemanticType::RuntimeArray { ref element } = field.ty else {
            return Err(Route(PendingRoute::IndependentFieldPublication { output }));
        };
        if !matches!(signature.outputs.get(output), Some(SemanticType::CheckedReference { inner, .. }) if inner == element) {
            return Err(Route(PendingRoute::IndependentFieldPublication { output }));
        }
        let needs_extent = element_has_inline_array_owner(&mut session, element, &mut HashMap::new())?;
        let confined_reads = self.confined_readonly_cells(context);
        let publication = ownership_analysis::qualified_element_schedule(local, observed, placement, output, &confined_reads)?;
        Ok(QualifiedElementEmissionPlan { prepared: self.prepared, context: context.clone(), allocator,
            publication, array_type: field.ty.clone(), needs_extent, output, reads: session.finish() })
    }

    /// Bind the logical cell independently of the descriptor that
    /// reaches it. A local checked owner that can outlive the frame
    /// needs a separate backing plan, never implicit promotion.
    pub(super) fn environment_emission_plan(
        &self, context: &Context, requested: &[SemanticCaptureFact],
    ) -> Result<EnvironmentEmission<'p>, OpenReleaseSchedule> {
        use OpenReleaseSchedule::{MissingAnchor, Route};
        let Some(BodyDerivation::Observed { environments, observed, .. }) = self.bodies.get(context)
            else { return Err(MissingAnchor); };
        let mut by_cell = HashMap::with_capacity(environments.len());
        for row in environments {
            let key = (&row.cell.owner, &row.cell.storage);
            if by_cell.insert(key, row).is_some() { return Err(MissingAnchor); }
        }
        let mut cells = Vec::with_capacity(requested.len());
        let mut seen = HashSet::with_capacity(requested.len());
        for cell in requested {
            let key = (&cell.owner, &cell.storage);
            if !seen.insert(key) { return Err(MissingAnchor); }
            let source = *by_cell.get(&key).ok_or(MissingAnchor)?;
            if source.cell != *cell { return Err(MissingAnchor); }
            let placement = refine_cell_placement(source, observed);
            let escape_boundaries = match placement.placement {
                CellPlacement::NeedsEscapeProof => return Err(Route(PendingRoute::Escape)),
                CellPlacement::Local | CellPlacement::Inherited => Vec::new(),
                CellPlacement::Promote => {
                    if !matches!(cell.ty, SemanticType::Primitive(_)) || source.logical_owner.is_none()
                        || source.boundaries.is_empty() || !source.reference_dependencies.is_empty()
                        || source.boundaries.iter().any(|row| row.alternatives_open)
                    {
                        return Err(Route(PendingRoute::UnresolvedTransport));
                    }
                    source.boundaries.clone()
                }
            };
            cells.push(BoundEnvironmentCell { placement, logical_owner: source.logical_owner.clone(),
                escape_boundaries });
        }
        Ok(EnvironmentEmission { prepared: self.prepared, context: context.clone(), cells })
    }

    pub(super) fn local_region_emission_plan(
        &self,
        context: &Context,
        request: &LocalRegionRequest<'_>,
    ) -> Result<LocalRegionEmission<'p>, OpenReleaseSchedule> {
        use OpenReleaseSchedule::MissingAnchor;
        let Some(BodyDerivation::Observed { local, observed, regions, .. }) = self.bodies.get(context)
            else { return Err(MissingAnchor); };
        let ports = local.resource_ports();
        let binding = ports.binding_index(request.owner)?;
        let installed_at = local.bindings.get(binding).ok_or(MissingAnchor)?.install;
        let version = AllocatorVersion { binding, installed_at };
        let acquisitions = request.acquired.iter().map(|&edge| local.find_emission_edge(edge))
            .collect::<Result<Vec<_>, _>>()?;
        let acquisition_set = acquisitions.iter().copied().collect::<BTreeSet<_>>();
        if acquisition_set.is_empty() || acquisition_set.len() != acquisitions.len() {
            return Err(OpenReleaseSchedule::Route(PendingRoute::UnknownPlacement));
        }
        let mut members = Vec::new();
        let mut fields = Vec::new();
        for requested in request.materialized_members {
            let LocalPlacement::Owned(edge) = requested.placement else { return Err(MissingAnchor); };
            let materialization = local.find_emission_edge(edge)?;
            match &requested.receiver {
                row @ ResourcePort::Binding { .. } =>
                    members.push(Placement { receiver: ports.binding_index(row)?, materialization }),
                row @ ResourcePort::Field { .. } =>
                    fields.push(FieldPlacement { qualification: unique_port(&ports.fields, row)?, materialization }),
                _ => return Err(MissingAnchor),
            }
        }
        let proof = ownership_analysis::local_region_proof(local, observed, version, regions, &acquisitions,
            &members, &fields, &observed.scalar_placements, None)?;
        Ok(LocalRegionEmission { prepared: self.prepared, context: context.clone(), proof })
    }

    pub(super) fn prefer_nonallocating_storage(
        &self, context: &Context,
    ) -> Result<Vec<NonAllocatingPlacement>, OpenReleaseSchedule> {
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(context)
            else { return Err(OpenReleaseSchedule::MissingAnchor); };
        let ports = local.resource_ports();
        ports.bindings.iter().enumerate().map(|(index, receiver)| {
            if ports.binding_index(receiver)? != index {
                return Err(OpenReleaseSchedule::MissingAnchor);
            }
            use super::ownership_resources::frame::{self, NonAllocatingBacking as Choice};
            let exact = frame::preferred(local, observed, index).map(|decision| match decision {
                Choice::ValueOnly => LocalPlacement::Value,
                Choice::FrameSlot => LocalPlacement::FrameSlot,
            });
            Ok(match exact {
                Some(placement) => NonAllocatingPlacement::Prepared(LocalStoragePlan {
                    receiver: receiver.clone(), placement,
                }),
                None => NonAllocatingPlacement::NeedsOwnerDecision(receiver.clone()),
            })
        }).collect()
    }

    /// Plan the local individually releasable route, including a custom
    /// callback sampled at materialization. Transfers, promoted cells,
    /// qualified fields and free_all-only regions have distinct routes.
    pub(super) fn local_emission_plan(
        &self,
        context: &Context,
        input: &[LocalStoragePlan],
    ) -> Result<LocalEmissionPlan<'p>, OpenReleaseSchedule> {
        let Some(BodyDerivation::Observed { local, observed, .. }) = self.bodies.get(context)
            else { return Err(OpenReleaseSchedule::MissingAnchor); };
        let ports = local.resource_ports();
        let open = || OpenReleaseSchedule::Route(PendingRoute::UnknownPlacement);
        let mut seen = BTreeSet::new();
        let mut selected = BTreeSet::new();
        let mut storage = Vec::with_capacity(input.len());
        let mut allocators = Vec::new();
        let mut selected_named = HashMap::with_capacity(input.len());
        for request in input {
            let ResourcePort::Binding { installed, receiver, .. } = &request.receiver else { return Err(open()); };
            let key = (*installed, *receiver);
            let receiver = ports.binding_index(&request.receiver)?;
            if !seen.insert(receiver) { return Err(open()); }
            let site = local.bindings.get(receiver).ok_or_else(open)?;
            match request.placement {
                LocalPlacement::Value if super::ownership_resources::frame::permits_value(local, observed, receiver) => {},
                LocalPlacement::Value => return Err(open()),
                LocalPlacement::FrameSlot => {
                    if !super::ownership_resources::frame::permits_frame(local, observed, receiver) {
                        return Err(open());
                    }
                }
                LocalPlacement::Owned(edge) => {
                    let materialization = local.find_emission_edge(edge)?;
                    if let Some(allocator) = &site.allocator {
                        allocators.push((request.receiver.clone(), local.capture_allocator(allocator, edge, materialization)?));
                    }
                    selected.insert(Placement { receiver, materialization });
                }
            }
            let disposition = match request.placement {
                LocalPlacement::Value => Some(NamedDisposition::ValueOnly),
                LocalPlacement::FrameSlot => Some(NamedDisposition::FrameSlot),
                LocalPlacement::Owned(_) => None,
            };
            selected_named.insert(key, NamedSlot { index: storage.len(), disposition });
            storage.push(request.clone());
        }
        let mut releases = HashMap::<_, Vec<_>>::new();
        for (placement, schedule) in ownership_analysis::local_release_schedules(local, observed, selected) {
            let schedule = schedule?;
            let port = ports.bindings.get(placement.receiver).ok_or_else(open)?;
            let ResourcePort::Binding { installed, receiver, .. } = port else { return Err(open()); };
            let named = selected_named.get_mut(&(*installed, *receiver)).ok_or_else(open)?;
            named.disposition = named_scope_disposition(local, port, &schedule);
            for row in schedule {
                releases.entry((row.edge.from, row.edge.to)).or_default().push(row);
            }
        }
        Ok(LocalEmissionPlan { prepared: self.prepared, context: context.clone(), storage, allocators,
            selected_named, releases })
    }
}
