use super::*;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct FormalRelease {
    caller: usize,
    formal: usize,
}

#[derive(Clone, Debug)]
struct ReleasingCall {
    callee: usize,
    caller: usize,
    // Each vector row gives the caller formals an exact typed actual can carry.
    arguments: Vec<BTreeSet<usize>>,
}

// May-release is a proof obligation, not proof of a release on all paths.
// Compute the least fixed point from real release roots. Recursive forwarding
// cannot invent an obligation, but must retain every obligation it reaches.
fn propagate_formal_release(
    function_count: usize,
    roots: impl IntoIterator<Item = FormalRelease>,
    calls: &[ReleasingCall],
) -> Vec<BTreeSet<usize>> {
    let mut incoming = vec![Vec::new(); function_count];
    for call in calls {
        incoming[call.callee].push(call);
    }
    let mut required = vec![BTreeSet::new(); function_count];
    let mut pending = std::collections::VecDeque::new();
    for root in roots {
        if required[root.caller].insert(root.formal) {
            pending.push_back(root);
        }
    }
    while let Some(FormalRelease { caller: callee, formal }) = pending.pop_front() {
        for call in &incoming[callee] {
            let Some(actuals) = call.arguments.get(formal) else { continue };
            for &actual in actuals {
                if required[call.caller].insert(actual) {
                    pending.push_back(FormalRelease { caller: call.caller, formal: actual });
                }
            }
        }
    }
    required
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn release_equations_reach_recursion_only_from_an_actual_release() {
        let call = |callee, caller, arguments| ReleasingCall { callee, caller, arguments };
        let uses = vec![
            call(0, 1, vec![BTreeSet::new(), BTreeSet::from([2])]),
            call(1, 2, vec![BTreeSet::new(), BTreeSet::new(), BTreeSet::from([0, 1])]),
            call(2, 1, vec![BTreeSet::from([1]), BTreeSet::new()]),
            call(3, 3, vec![BTreeSet::from([0])]),
        ];
        assert_eq!(propagate_formal_release(4, [], &uses), vec![BTreeSet::new(); 4]);
        assert_eq!(propagate_formal_release(4, [FormalRelease { caller: 0, formal: 1 }], &uses),
            vec![BTreeSet::from([1]), BTreeSet::from([1, 2]), BTreeSet::from([0, 1]), BTreeSet::new()]);
    }
}

// Per-edge verification, after arguments have been evaluated in all their
// authored order, before the post-call state is made available to successors.
// The callee must independently prove its release ordering on its formals.
pub(super) fn authorize_release_arguments(
    point: &ReferenceFlowPoint,
    arguments: &[CfgPointId],
    required: &BTreeSet<usize>,
    acquired_formals: &BTreeSet<usize>,
    compatible_inputs: Option<&BTreeSet<(usize, usize)>>,
    state: &ReferenceEdgeState,
    facts: &[ReferenceOrigin],
    allocated: &BTreeSet<ReferenceBindingId>,
    liveness: &ConflictLiveness<'_>,
) -> Result<Vec<(usize, Vec<InvalidationCandidate>)>, ReferenceAnalysisError> {
    let missing = || ReferenceAnalysisError::MissingContext {
        source_span: point.source_span.clone(),
        reason: ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
    };
    let mut transports = Vec::new();
    let mut earlier_owners = BTreeSet::new();
    for &formal in required {
        let argument = arguments.get(formal).ok_or_else(missing)?;
        let origins = state.point_values.get(*argument).ok_or_else(missing)?;
        if origins.is_empty() { return Err(missing()); }
        let mut slots = Vec::new();
        let mut owners = BTreeSet::new();
        for &origin in origins.iter() {
            let loan = match facts.get(origin.0).ok_or_else(missing)? {
                ReferenceOrigin::Fresh { loan, .. } if allocated.contains(&loan.origin_place.binding) => loan,
                ReferenceOrigin::BorrowedFrom { parameter, loan } if acquired_formals.contains(parameter) => loan,
                _ => return Err(missing()),
            };
            let mut owner = loan.origin_place.clone();
            owner.projections.clear();
            if earlier_owners.contains(&owner.binding) || state.released.contains(&owner.binding)
                || state.invalidated.contains(&owner.binding) || state.uninitialized.contains(&owner.binding)
            {
                return Err(missing());
            }
            // The callee proof identifies explicitly compatible peer slots.
            // No unproved alias of the retired owner crosses this boundary.
            let incompatible_actual = arguments.iter().enumerate().any(|(index, argument)| {
                index != formal && state.point_values.get(*argument).is_some_and(|origins| {
                    origins.iter().any(|other| match facts.get(other.0) {
                        Some(ReferenceOrigin::Fresh { loan: other, .. } | ReferenceOrigin::BorrowedFrom { loan: other, .. })
                            if other.origin_place.binding == owner.binding =>
                        {
                            loan.mode != ScalarReferenceMutability::Shared
                                || other.mode != ScalarReferenceMutability::Shared
                                || compatible_inputs.is_none_or(|pairs| !pairs.contains(&(formal, index)))
                        }
                        _ => false,
                    })
                })
            });
            if incompatible_actual { return Err(missing()); }
            let conflicts = conflicting_live_loan(
                liveness, facts, state, point.id, &owner, LoanAccess::Direct,
            );
            if !conflicts.is_empty() {
                return Err(ReferenceAnalysisError::ConflictingPlace {
                    source_span: point.source_span.clone(), origins: conflicts,
                });
            }
            owners.insert(owner.binding.clone());
            slots.push(InvalidationCandidate {
                origin, place: loan.origin_place.clone(), loan: loan.clone(),
            });
        }
        earlier_owners.extend(owners);
        transports.push((formal, slots));
    }
    Ok(transports)
}

// Only normal returning continuation consumes the abstract owner obligation;
// an early terminating callee edge never flows back to this state.
pub(super) fn retire_call_summary_on_return(
    state: &mut ReferenceEdgeState,
    facts: &[ReferenceOrigin],
    transports: &[(usize, Vec<InvalidationCandidate>)],
) {
    let owners: BTreeSet<_> = transports.iter().flat_map(|(_, candidates)| candidates.iter())
        .map(|candidate| candidate.place.binding.clone())
        .collect();
    state.released.extend(owners.iter().cloned());
    retire_allocation_loans(state, facts, |binding| owners.contains(binding));
}

#[derive(Default)]
struct RetirementLexicalRoutes {
    aliases: HashMap<(ByteSpan, ByteSpan), OccurrenceOrdinal>,
    changed: HashSet<(ByteSpan, ByteSpan)>,
}

// Walk the typed address producer to a checked pointer occurrence, without
// inferring lexical identity from its source text, index, or field name.
fn reborrowed_checked_pointer(
    calls: &FunctionCallSites,
    value: OccurrenceOrdinal,
) -> Option<OccurrenceOrdinal> {
    let checked = |value| matches!(calls.structure.checked_types.expressions.get(&value),
        Some(ScalarType::CheckedReference { .. }));
    let ScalarType::CheckedReference { inner, .. } =
        calls.structure.checked_types.expressions.get(&value)? else { return None; };
    let OccurrenceNode::Place(mut place) = *calls.structure.edges.get(&(
        OccurrenceParent::Expression(value), OccurrenceEdge::ExpressionPlace,
    ))? else { return None; };
    // A checked address produces a reference to the place type. An ordinary
    // dereference that reads a stored reference has the place's type itself
    // and must not inherit the storage address's allocation authority.
    if calls.structure.checked_types.places.get(&place) != Some(inner.as_ref()) {
        return None;
    }
    let mut seen = HashSet::new();
    while seen.insert(place) {
        let parent = OccurrenceParent::Place(place);
        if let Some(OccurrenceNode::Expression(pointer)) =
            calls.structure.edges.get(&(parent, OccurrenceEdge::DereferencePointer))
        {
            return checked(*pointer).then_some(*pointer);
        }
        let OccurrenceNode::Place(base) = *calls.structure.edges.get(&(parent, OccurrenceEdge::PlaceBase))?
            else { return None; };
        place = base;
    }
    None
}

fn retirement_aliases(calls: &FunctionCallSites) -> RetirementLexicalRoutes {
    let mut routes = RetirementLexicalRoutes::default();
    for group in calls.assignments.values() {
        for destination in group.destinations() {
            if let Some(DirectDestinationIdentity::Existing(binding)) =
                calls.prepared_direct_destination(destination.destination)
            {
                routes.changed.insert((binding.block_span, binding.declaration_span));
            }
        }
    }
    for block in &calls.structure.blocks {
        for item in &block.items {
            let super::super::control::BlockItemKind::Binding(binding) = &item.kind else { continue; };
            let [receiver] = binding.receivers() else { continue; };
            let super::super::control::BindingInitialization::Outputs(outputs) = &binding.initialization
                else { continue; };
            if !outputs.secondary.is_empty() || !matches!(receiver.ty, ScalarType::CheckedReference { .. })
                || calls.structure.checked_types.expressions.get(&outputs.primary) != Some(&receiver.ty)
                || (!matches!(calls.prepared_plain_name(outputs.primary), Some(PlainNameIdentity::Lexical(_)))
                    && reborrowed_checked_pointer(calls, outputs.primary).is_none())
            {
                continue;
            }
            routes.aliases.insert((block.span, receiver.span), outputs.primary);
        }
    }
    routes
}

// Enrollment follows declaration identity only. It is not evidence that a
// mutable alias still contains its initializer through the actual call/release;
// typed edge transfer authorizes each reaching origin before the ABI is emitted.
fn lexical_formal(
    source: &SourceIdentity,
    function: &ScalarFunction,
    calls: &FunctionCallSites,
    routes: &RetirementLexicalRoutes,
    call: OccurrenceOrdinal,
    argument: usize,
) -> Option<usize> {
    let OccurrenceNode::Expression(mut value) = *calls.structure.edges.get(&(
        OccurrenceParent::Expression(call), OccurrenceEdge::CallArgument(argument),
    ))? else { return None };
    let mut visited = HashSet::new();
    while visited.insert(value) {
        let ty = calls.structure.checked_types.expressions.get(&value)?;
        if !matches!(ty, ScalarType::CheckedReference { .. }) { return None; }
        let Some(PlainNameIdentity::Lexical(binding)) = calls.prepared_plain_name(value) else {
            value = reborrowed_checked_pointer(calls, value)?;
            continue;
        };
        if binding.source != *source || binding.function_span != function.span
            || binding.kind != ReferenceBindingKind::Declared
            || routes.changed.contains(&(binding.block_span, binding.declaration_span))
        {
            return None;
        }
        if binding.block_span == function.body.span {
            if let Some(slot) = calls.boundary.parameters.iter().find(|slot|
                slot.span == binding.declaration_span && &slot.ty == ty)
            {
                return Some(slot.ordinal);
            }
        }
        value = *routes.aliases.get(&(binding.block_span, binding.declaration_span))?;
    }
    None
}

// Exact preparation evidence: a declaration with a checked release of an
// incoming argument may need a caller-supplied original owner. This only
// nominates a site; the flow proof still requires the reaching origin,
// correct lifetime, and validated actual owner at every invocation.
fn nominal_release_sites(
    source: &SourceIdentity,
    function: &ScalarFunction,
    calls: &FunctionCallSites,
    routes: &RetirementLexicalRoutes,
) -> HashMap<OccurrenceOrdinal, usize> {
    calls.call_occurrences.iter().filter_map(|call| {
        if calls.sites.get(call.site)?.target != ResolvedCallTarget::Core(CoreOperationId::Free)
            || calls.declared_unsafe_calls.contains(&call.ordinal.0)
        {
            return None;
        }
        let signature = calls.checked_call_signatures.get(&call.ordinal)?;
        let [ScalarType::CheckedReference { .. }] = signature.parameters.as_slice() else {
            return None;
        };
        lexical_formal(source, function, calls, routes, call.ordinal, 0).map(|formal| (call.ordinal, formal))
    }).collect()
}

fn peer_control_choices(
    root: BlockOrdinal,
    id: OccurrenceOrdinal,
    parents: &HashMap<OccurrenceParent, Option<(OccurrenceParent, OccurrenceEdge)>>,
) -> Option<HashMap<OccurrenceOrdinal, bool>> {
    let mut result = HashMap::new();
    let mut visited = HashSet::new();
    let mut node = OccurrenceParent::Expression(id);
    while node != OccurrenceParent::Block(root) {
        if !visited.insert(node) { return None; }
        let (parent, via) = parents.get(&node)?.as_ref().copied()?;
        if let (OccurrenceParent::Expression(choice), OccurrenceEdge::ThenBranch | OccurrenceEdge::ElseBranch) = (parent, via) {
            if result.insert(choice, via == OccurrenceEdge::ThenBranch).is_some() { return None; }
        }
        node = parent;
    }
    Some(result)
}

fn is_shared_scalar(ty: &ScalarType) -> bool {
    matches!(ty, ScalarType::CheckedReference { mutability: ScalarReferenceMutability::Shared, inner }
        if aggregate::ordinary_value(inner))
}

fn is_root_formal(binding: &ReferenceBindingId, function: &ScalarFunction, span: ByteSpan) -> bool {
    binding.kind == ReferenceBindingKind::Declared && binding.function_span == function.span
        && binding.block_span == function.body.span && binding.declaration_span == span
}

fn formal_has_named_place(body: &FunctionCallSites, function: &ScalarFunction, slot: &ParameterSlot) -> bool {
    match &body.named_place_roots {
        NamedPlaceRootFacts::Raw => true,
        NamedPlaceRootFacts::Prepared(roots) => roots.values().any(|identity|
            matches!(identity, NamedPlaceRootIdentity::Lexical(binding)
                if is_root_formal(binding, function, slot.span))),
    }
}

type PeerParents = HashMap<OccurrenceParent, Option<(OccurrenceParent, OccurrenceEdge)>>;

fn shared_peer_parents(calls: &FunctionCallSites) -> PeerParents {
    let mut parents = HashMap::new();
    for (&(parent, edge), node) in &calls.structure.edges {
        let node = match node {
            OccurrenceNode::Expression(id) => OccurrenceParent::Expression(*id),
            OccurrenceNode::Place(id) => OccurrenceParent::Place(*id),
            OccurrenceNode::Block(id) => OccurrenceParent::Block(*id),
        };
        if parents.insert(node, Some((parent, edge))).is_some() {
            parents.insert(node, None);
        }
    }
    parents
}

fn read_precedes_peer_effect(
    calls: &FunctionCallSites,
    parents: &PeerParents,
    read: OccurrenceOrdinal,
    inner: &ScalarType,
    effect: OccurrenceOrdinal,
    effect_choices: Option<&HashMap<OccurrenceOrdinal, bool>>,
) -> bool {
    let Some(Some((OccurrenceParent::Place(place), OccurrenceEdge::DereferencePointer))) =
        parents.get(&OccurrenceParent::Expression(read))
        else { return false; };
    let Some(Some((OccurrenceParent::Expression(result), OccurrenceEdge::ExpressionPlace))) =
        parents.get(&OccurrenceParent::Place(*place))
        else { return false; };
    if calls.structure.checked_types.expressions.get(result) != Some(inner)
        || calls.structure.checked_types.places.get(place) != Some(inner)
    {
        return false;
    }
    let Some(read_site) = calls.occurrences.get(result.0) else { return false; };
    let Some(effect_site) = calls.occurrences.get(effect.0) else { return false; };
    if read_site.span.end <= effect_site.span.start {
        return true;
    }
    // An argument is evaluated before the callee can perform its effect.
    // The callers of this helper exclude any opaque additional call effects.
    let mut node = OccurrenceParent::Expression(*result);
    let mut visited = HashSet::new();
    while visited.insert(node) {
        let Some(Some((parent, edge))) = parents.get(&node).copied() else { break; };
        if parent == OccurrenceParent::Expression(effect) {
            return matches!(edge, OccurrenceEdge::CallArgument(_));
        }
        node = parent;
    }
    effect_choices.is_some_and(|choices| peer_control_choices(calls.structure.root, *result, parents)
        .is_some_and(|reads| choices.iter().any(|(condition, path)| reads.get(condition).is_some_and(|other| other != path))))
}

// A closed cross-formal contract: a shared peer's ordinary read must be
// before the exact release or on an authored edge exclusive with it. No
// other call may hide a use, and no symbolic branch equivalence is assumed.
fn consumed_shared_peers(
    function: &ScalarFunction,
    calls: &FunctionCallSites,
    release_sites: &HashMap<OccurrenceOrdinal, usize>,
) -> BTreeSet<(usize, usize)> {
    if release_sites.is_empty() || calls.call_occurrences.len() != release_sites.len()
        || !calls.assignments.is_empty()
        || !calls.structure.blocks.get(calls.structure.root.0).is_some_and(|root| root.span == function.body.span)
    {
        return BTreeSet::new();
    }
    let evaluations: HashSet<_> = calls.structure.blocks.iter().flat_map(|block| &block.items)
        .filter_map(|item| match item.kind {
            BlockItemKind::Evaluation { expression } => Some(expression),
            _ => None,
        }).collect();
    let mut releases_by_slot: BTreeMap<usize, Vec<OccurrenceOrdinal>> = BTreeMap::new();
    for (&release, &formal) in release_sites {
        if !evaluations.contains(&release) || calls.occurrences.get(release.0).is_none() {
            return BTreeSet::new();
        }
        releases_by_slot.entry(formal).or_default().push(release);
    }
    let PlainNameFacts::Prepared(names) = &calls.plain_names else { return BTreeSet::new(); };
    let parents = shared_peer_parents(calls);
    let release_choices: HashMap<_, _> = release_sites.keys().map(|&release| {
        (release, peer_control_choices(calls.structure.root, release, &parents))
    }).collect();
    let mut compatible = BTreeSet::new();
    for (&releasing, releases) in &releases_by_slot {
        if !calls.boundary.parameters.get(releasing).is_some_and(|slot| is_shared_scalar(&slot.ty)) {
            continue;
        }
        for peer in &calls.boundary.parameters {
            // Required owner slots must remain independent even when their
            // types match. Only read-only peers can share their allocation.
            if releases_by_slot.contains_key(&peer.ordinal) || !is_shared_scalar(&peer.ty)
                || formal_has_named_place(calls, function, peer)
            {
                continue;
            }
            let ScalarType::CheckedReference { inner, .. } = &peer.ty else { continue; };
            let exact_uses = names.iter().filter(|(_, identity)| matches!(identity, PlainNameIdentity::Lexical(binding)
                if is_root_formal(binding, function, peer.span))).all(|(read, _)| {
                releases.iter().all(|release| read_precedes_peer_effect(
                    calls, &parents, *read, inner, *release, release_choices[release].as_ref(),
                ))
            });
            if exact_uses { compatible.insert((releasing, peer.ordinal)); }
        }
    }
    compatible
}

// A closed forwarding body can preserve an already proven ordering contract
// without equating unrelated roots or introducing another source of release.
fn forwarded_shared_peers(
    function: &ScalarFunction,
    body: &FunctionCallSites,
    call: &ReleasingCall,
    occurrence: OccurrenceOrdinal,
    callee_peers: &BTreeSet<(usize, usize)>,
) -> BTreeSet<(usize, usize)> {
    if body.call_occurrences.len() != 1 || !body.assignments.is_empty() {
        return BTreeSet::new();
    }
    let PlainNameFacts::Prepared(names) = &body.plain_names else { return BTreeSet::new(); };
    let argument = |slot| match body.structure.edges.get(&(
        OccurrenceParent::Expression(occurrence), OccurrenceEdge::CallArgument(slot),
    )) {
        Some(OccurrenceNode::Expression(value)) => Some(*value),
        _ => None,
    };
    let parents = shared_peer_parents(body);
    let forwarded_choices = peer_control_choices(body.structure.root, occurrence, &parents);
    let exact_parameter = |slot: usize, edge: OccurrenceOrdinal, permit_read: bool| {
        let param = body.boundary.parameters.get(slot)?;
        if !is_shared_scalar(&param.ty) || formal_has_named_place(body, function, param) { return None; }
        let ScalarType::CheckedReference { inner, .. } = &param.ty else { return None; };
        let is_param = |name: &PlainNameIdentity| matches!(name, PlainNameIdentity::Lexical(binding)
            if is_root_formal(binding, function, param.span));
        if !names.get(&edge).is_some_and(is_param) { return None; }
        names.iter().all(|(id, name)| *id == edge || !is_param(name) || (permit_read
            && read_precedes_peer_effect(body, &parents, *id, inner, occurrence, forwarded_choices.as_ref())))
            .then_some(slot)
    };
    callee_peers.iter().filter_map(|&(released, reader)| {
        let mut released_slots = call.arguments.get(released)?.iter();
        let mut reader_slots = call.arguments.get(reader)?.iter();
        let released = exact_parameter(*released_slots.next()?, argument(released)?, false)?;
        let reader = exact_parameter(*reader_slots.next()?, argument(reader)?, true)?;
        if released == reader || released_slots.next().is_some() || reader_slots.next().is_some() {
            return None;
        }
        Some((released, reader))
    }).collect()
}

#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct PreparedRetirement {
    pub(super) formal_release_sites: HashMap<OccurrenceOrdinal, usize>,
    pub(super) required_inputs: BTreeSet<usize>,
    pub(super) direct_calls: HashMap<OccurrenceOrdinal, BTreeSet<usize>>,
    pub(super) shared_peers: HashMap<OccurrenceOrdinal, BTreeSet<(usize, usize)>>,
}

pub(super) fn prepare_project_retirement(
    modules: &[ScalarModule],
    preparation: &ProjectCallSiteResults,
) -> BTreeMap<(usize, usize), PreparedRetirement> {
    let mut declarations = HashMap::new();
    let mut bodies = Vec::new();
    let mut roots = Vec::new();
    let mut rows = Vec::new();
    for (module, (source, call_rows)) in modules.iter().zip(&preparation.modules).enumerate() {
        if preparation.duplicate_sources.contains(&source.source) { continue; }
        let Ok(call_rows) = call_rows else { continue };
        for (&item, calls) in &call_rows.functions {
            let ScalarItem::Function(function) = &source.items[item] else { continue };
            if !function.generic_parameters.is_empty() || !function.overload_arms.is_empty()
                || function.body.unsafe_context || !calls.declared_unsafe_calls.is_empty()
                || !calls.structure.module_storage_uses.is_empty()
                || calls.boundary.results.iter().any(|result|
                    result.ty != ScalarType::Unit && !aggregate::ordinary_value(&result.ty))
                || calls.boundary.parameters.iter().any(|slot| {
                    !aggregate::ordinary_value(&slot.ty) && !matches!(&slot.ty,
                        ScalarType::CheckedReference { inner, .. } if aggregate::ordinary_value(inner))
                })
            {
                continue;
            }
            let body = bodies.len();
            let aliases = retirement_aliases(calls);
            let formal_release_sites = nominal_release_sites(&source.source, function, calls, &aliases);
            roots.extend(formal_release_sites.values().map(|&formal| FormalRelease { caller: body, formal }));
            declarations.insert((&source.source, function.name_span), body);
            bodies.push((module, item, source, function, calls, aliases));
            rows.push(PreparedRetirement { formal_release_sites, ..Default::default() });
        }
    }
    if roots.is_empty() { return BTreeMap::new(); }
    let mut calls = Vec::new();
    let mut occurrences = Vec::new();
    for (caller, (_, _, source, function, body, aliases)) in bodies.iter().enumerate() {
        for occurrence in &body.call_occurrences {
            let ResolvedCallTarget::ModuleCallable { source: callee_source, declaration_span,
                concrete: ConcreteCallSelection::Declaration } = &body.sites[occurrence.site].target else { continue };
            let Some(&callee) = declarations.get(&(callee_source, *declaration_span)) else { continue };
            let Some(signature) = body.checked_call_signatures.get(&occurrence.ordinal) else { continue };
            let arguments = (0..signature.parameters.len()).map(|formal| {
                lexical_formal(&source.source, function, body, aliases, occurrence.ordinal, formal)
                    .into_iter().collect()
            }).collect();
            calls.push(ReleasingCall { callee, caller, arguments });
            occurrences.push(occurrence.ordinal);
        }
    }
    let demand = propagate_formal_release(bodies.len(), roots, &calls);
    // A callable used through an ordinary value cannot silently acquire
    // our private owner transport. Every observed use must enter through
    // the exact prepared WOSY function boundary.
    let changes_boundary = |site: &SourceSpan| declarations.get(&(&site.source, site.range))
        .is_some_and(|&body| !demand[body].is_empty());
    let enrolled: HashSet<_> = bodies.iter().map(|&(m, i, _, _, _, _)| (m, i)).collect();
    for (module, result) in preparation.modules.iter().enumerate() {
        let Ok(result) = result else { continue };
        let ModuleInitializationDetail::Occurrences(initialization) = &result.initialization.detail else {
            return BTreeMap::new();
        };
        if initialization.callable_escapes.iter().any(changes_boundary)
            || initialization.call_targets.values().any(|target| matches!(target,
                ModuleInitializationCallTarget::Direct { declaration, .. } if changes_boundary(declaration)))
        { return BTreeMap::new(); }

        for (&item, body) in &result.functions {
            let mut unplanned = Vec::new();
            if !enrolled.contains(&(module, item)) { unplanned.push(body); }
            unplanned.extend(&body.arms);
            if body.callable_escapes.iter().any(changes_boundary) { return BTreeMap::new(); }
            while let Some(unplanned_body) = unplanned.pop() {
                if unplanned_body.callable_escapes.iter().any(changes_boundary)
                    || unplanned_body.sites.iter().any(|site| matches!(&site.target,
                        ResolvedCallTarget::ModuleCallable { source, declaration_span, .. }
                            if declarations.get(&(source, *declaration_span))
                                .is_some_and(|&index| !demand[index].is_empty())))
                { return BTreeMap::new(); }
                unplanned.extend(&unplanned_body.arms);
            }
        }
    }
    let mut compatible_peers: Vec<_> = bodies.iter().zip(&rows).map(|((_, _, _, function, body, _), row)|
        consumed_shared_peers(function, body, &row.formal_release_sites)).collect();
    // Least fixed point: only a proven leaf can ground a forwarding contract.
    let mut incoming = vec![Vec::new(); bodies.len()];
    for (call, &occurrence) in calls.iter().zip(&occurrences) {
        incoming[call.callee].push((call, occurrence));
    }
    let mut pending: std::collections::VecDeque<_> = compatible_peers.iter().enumerate()
        .filter_map(|(body, pairs)| (!pairs.is_empty()).then_some(body)).collect();
    while let Some(callee) = pending.pop_front() {
        for &(call, occurrence) in &incoming[callee] {
            let (_, _, _, function, body, _) = bodies[call.caller];
            let pairs = forwarded_shared_peers(
                function, body, call, occurrence, &compatible_peers[callee],
            );
            let caller_peers = &mut compatible_peers[call.caller];
            let prior = caller_peers.len();
            caller_peers.extend(pairs);
            if caller_peers.len() != prior { pending.push_back(call.caller); }
        }
    }
    for (call, occurrence) in calls.iter().zip(occurrences) {
        let effects = &demand[call.callee];
        if !effects.is_empty() {
            rows[call.caller].direct_calls.insert(occurrence, effects.clone());
            let peers = &compatible_peers[call.callee];
            if !peers.is_empty() {
                rows[call.caller].shared_peers.insert(occurrence, peers.clone());
            }
        }
    }
    for (row, required) in rows.iter_mut().zip(demand) {
        row.required_inputs = required;
    }
    bodies.into_iter().zip(rows).filter_map(|((module, item, _, _, _, _), row)|
        (!row.required_inputs.is_empty() || !row.direct_calls.is_empty()).then_some(((module, item), row))
    ).collect()
}
