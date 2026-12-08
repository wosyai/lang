use super::*;

#[cfg(test)]
thread_local! {
    static BUILT_PLANS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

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
    fn checked_retirement_is_not_computed_during_shared_typed_preparation() {
        let program = r#"%%start
unit(*!u8) retire = fn(view) { core.free(view); };
unit(u64) prepare_value = fn(count) {
    u8[count] bytes;
    bytes[0] = 7;
    *!u8 view = &!bytes[0];
    retire(view);
};
prepare_value(2);
%%end"#;
        let before = BUILT_PLANS.with(std::cell::Cell::get);
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let parsed = crate::parse_source(source.clone(), program.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = crate::derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let typed = crate::prepare_scalar_project(vec![(declarations, vec![])], vec![source],
            crate::ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 }).unwrap();
        assert_eq!(BUILT_PLANS.with(std::cell::Cell::get), before);
        let result = crate::analyze_scalar_build(&typed);
        assert!(result.diagnostics().is_empty(), "{:?}", result.diagnostics());
        assert_eq!(BUILT_PLANS.with(std::cell::Cell::get), before + 1);
    }

    #[test]
    fn inline_callable_owners_do_not_run_build_during_typed_preparation() {
        let program = r#"%%start
u8(u64) observe = fn(index) {
    u8()[2] operations = [fn() { 3 }, fn() { 7 }];
    u8() selected = operations[index];
    selected()
};
if (observe(1) != 7) { core.system_panic(); };
%%end"#;
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let before = BUILT_PLANS.with(std::cell::Cell::get);
            let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
            let parsed = crate::parse_source(source.clone(), program.into(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let declarations = crate::derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
            let typed = crate::prepare_scalar_project_with_access(
                vec![(declarations, vec![])], vec![source],
                crate::ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked())).unwrap();
            assert_eq!(BUILT_PLANS.with(std::cell::Cell::get), before);
            let result = crate::analyze_scalar_build(&typed);
            assert!(result.diagnostics().is_empty(), "{:?}", result.diagnostics());
            assert_eq!(result.inline_arms().count(), 2);
            assert_eq!(BUILT_PLANS.with(std::cell::Cell::get), before + 3);
            if let Some(out) = std::env::var_os("WOSY_DEV4_INLINE_BUILD_IR_DIR") {
                let target = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                // The authored module uses a checked indexing helper, linked
                // as a second prepared module, so emit the project partition.
                let ir = crate::emit_scalar_build_project_llvm(&result).expect("project").to_text();
                std::fs::write(std::path::PathBuf::from(&out).join(format!("{target}-project.ll")), ir).unwrap();
            }
        }
    }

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
    let mut earlier_owners: BTreeMap<ReferenceBindingId, BTreeSet<usize>> = BTreeMap::new();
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
            if earlier_owners.get(&owner.binding).is_some_and(|prior| prior.iter().any(|&peer|
                compatible_inputs.is_none_or(|pairs| !pairs.contains(&(formal, peer)))))
                || state.released.contains(&owner.binding)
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
        for owner in owners { earlier_owners.entry(owner).or_default().insert(formal); }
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
pub(super) fn typed_safe_release_site(calls: &FunctionCallSites, ordinal: OccurrenceOrdinal, span: ByteSpan) -> bool {
    !calls.declared_unsafe_calls.contains(&ordinal.0)
        && !calls.structure.unsafe_blocks.iter().any(|block| block.start <= span.start && span.end <= block.end)
        && calls.checked_call_signatures.get(&ordinal).is_some_and(|signature|
            matches!(signature.parameters.as_slice(), [ScalarType::CheckedReference { .. }]))
}

pub(super) fn exact_safe_release(calls: &FunctionCallSites, call: CallOccurrence) -> bool {
    calls.sites.get(call.site).is_some_and(|site|
        site.target == ResolvedCallTarget::Core(CoreOperationId::Free)
            && typed_safe_release_site(calls, call.ordinal, site.source_span.range))
}

fn nominal_release_sites(
    source: &SourceIdentity,
    function: &ScalarFunction,
    calls: &FunctionCallSites,
    routes: &RetirementLexicalRoutes,
) -> HashMap<OccurrenceOrdinal, usize> {
    calls.call_occurrences.iter().filter_map(|call| {
        if !exact_safe_release(calls, *call) { return None; }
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

// Order an entire delegated call against every other release of this
// particular formal. The callee's own proof orders accesses within the call.
fn delegated_peer_precedes(
    body: &FunctionCallSites,
    parents: &PeerParents,
    call: OccurrenceOrdinal,
    other: OccurrenceOrdinal,
) -> bool {
    if call == other { return true; }
    let Some(call_site) = body.occurrences.get(call.0) else { return false; };
    let Some(other_site) = body.occurrences.get(other.0) else { return false; };
    if call_site.span.end <= other_site.span.start { return true; }
    peer_control_choices(body.structure.root, call, parents).is_some_and(|reads| {
        peer_control_choices(body.structure.root, other, parents).is_some_and(|releases| {
            releases.iter().any(|(condition, path)| reads.get(condition).is_some_and(|other| other != path))
        })
    })
}

#[derive(Default)]
struct PeerEffectBody<'a> {
    calls: HashMap<OccurrenceOrdinal, &'a ReleasingCall>,
    effects: BTreeMap<usize, BTreeSet<OccurrenceOrdinal>>,
    unresolved_effect: bool,
}
type PeerPair = (usize, usize);

// Stores to typed, direct scalar locals cannot modify a borrowed place or
// rebind a loan. Operand evaluation is still constrained by the same
// occurrence-order proof and every actual call must remain resolved.
fn scalar_local_assignments_are_independent(
    source: &SourceIdentity,
    function: &ScalarFunction,
    body: &FunctionCallSites,
) -> bool {
    body.assignments.values().all(|group| group.destinations().all(|destination| {
        let AssignmentReplacement::Resolved(ty) = &destination.replacement
            else { return false; };
        aggregate::ordinary_value(ty)
            && body.structure.checked_types.places.get(&destination.destination) == Some(ty)
            && matches!(body.prepared_direct_destination(destination.destination),
                Some(DirectDestinationIdentity::Existing(binding))
                    if binding.source == *source && binding.function_span == function.span
                    && binding.kind == ReferenceBindingKind::Declared)
    }))
}

fn eligible_peer_pairs(
    source: &SourceIdentity,
    function: &ScalarFunction,
    body: &FunctionCallSites,
    effects: &PeerEffectBody<'_>,
    local_sites: &HashMap<OccurrenceOrdinal, usize>,
) -> BTreeSet<PeerPair> {
    if effects.unresolved_effect
        || body.call_occurrences.len() != local_sites.len() + effects.calls.len()
        || !scalar_local_assignments_are_independent(source, function, body)
        || !body.structure.blocks.get(body.structure.root.0).is_some_and(|root| root.span == function.body.span)
    {
        return BTreeSet::new();
    }
    let evaluations: HashSet<_> = body.structure.blocks.iter().flat_map(|block| &block.items)
        .filter_map(|item| match item.kind {
            BlockItemKind::Evaluation { expression } => Some(expression),
            _ => None,
        }).collect();
    if !local_sites.keys().all(|site| evaluations.contains(site)) {
        return BTreeSet::new();
    }
    effects.effects.keys().copied().filter(|&released| body.boundary.parameters.get(released)
        .is_some_and(|slot| is_shared_scalar(&slot.ty))).flat_map(|released| {
        body.boundary.parameters.iter().filter_map(move |reader| {
            (!effects.effects.contains_key(&reader.ordinal)
                && is_shared_scalar(&reader.ty)
                && !formal_has_named_place(body, function, reader))
                .then_some((released, reader.ordinal))
        })
    }).collect()
}

fn proven_peer_pairs(
    function: &ScalarFunction,
    body: &FunctionCallSites,
    effects: &PeerEffectBody<'_>,
    potential: &BTreeSet<PeerPair>,
    compatible: &[BTreeSet<PeerPair>],
) -> BTreeSet<PeerPair> {
    if potential.is_empty() { return BTreeSet::new(); }
    let PlainNameFacts::Prepared(names) = &body.plain_names else { return BTreeSet::new(); };
    let parents = shared_peer_parents(body);
    let release_choices: HashMap<_, _> = effects.effects.values().flatten().map(|&release| {
        (release, peer_control_choices(body.structure.root, release, &parents))
    }).collect();
    potential.iter().copied().filter(|&(released, peer)| {
        let reader = &body.boundary.parameters[peer];
        let ScalarType::CheckedReference { inner, .. } = &reader.ty else { return false; };
        let anchors = &effects.effects[&released];
        names.iter().filter(|(_, identity)| matches!(identity, PlainNameIdentity::Lexical(binding)
            if is_root_formal(binding, function, reader.span))).all(|(read, _)| {
            if anchors.iter().all(|anchor| read_precedes_peer_effect(
                body, &parents, *read, inner, *anchor, release_choices[anchor].as_ref(),
            )) {
                return true;
            }
            let Some(Some((OccurrenceParent::Expression(site), OccurrenceEdge::CallArgument(callee_peer)))) =
                parents.get(&OccurrenceParent::Expression(*read))
                else { return false; };
            if !anchors.contains(site) { return false; }
            let Some(call) = effects.calls.get(site) else { return false; };
            let Some(peer_slots) = call.arguments.get(*callee_peer) else { return false; };
            if peer_slots.len() != 1 || !peer_slots.contains(&peer) { return false; }
            let paired = compatible[call.callee].iter().any(|&(callee_release, callee_reader)| {
                callee_reader == *callee_peer && call.arguments.get(callee_release)
                    .is_some_and(|slots| slots.len() == 1 && slots.contains(&released))
            });
            paired && anchors.iter().all(|&other| delegated_peer_precedes(body, &parents, *site, other))
        })
    }).collect()
}

// A tree of exact conditionals with one checked release per leaf needs
// no interprocedural ordering assumption. When one shared owner occupies
// both slots, every returning branch retires it once. Keep this proof
// separate from the fixed point for forwarded read peers.
fn direct_exclusive_release_pair(
    function: &ScalarFunction,
    body: &FunctionCallSites,
    release_sites: &HashMap<OccurrenceOrdinal, usize>,
) -> Option<(usize, usize)> {
    fn terminal_evaluation(body: &FunctionCallSites, block: &BlockRegion) -> Option<OccurrenceOrdinal> {
        let (item, prefix) = block.items.split_last()?;
        // A typed scalar declaration can materialize a pre-release read without
        // changing custody. Call coverage and the formal-use proof still inspect
        // its initializer. Do not admit allocations, assignments or early exits.
        for item in prefix {
            let BlockItemKind::Binding(binding) = &item.kind else { return None; };
            let [receiver] = binding.receivers() else { return None; };
            let BindingInitialization::Outputs(outputs) = &binding.initialization
                else { return None; };
            let OccurrenceNode::Place(place) = *body.structure.edges.get(&(
                OccurrenceParent::Expression(outputs.primary), OccurrenceEdge::ExpressionPlace,
            ))? else { return None; };
            if !outputs.secondary.is_empty()
                || !aggregate::ordinary_value(&receiver.ty)
                || body.structure.checked_types.expressions.get(&outputs.primary) != Some(&receiver.ty)
                || body.structure.checked_types.places.get(&place) != Some(&receiver.ty)
            {
                return None;
            }
        }
        match item.kind {
            BlockItemKind::Evaluation { expression } => Some(expression),
            _ => None,
        }
    }
    if release_sites.len() < 2 || body.call_occurrences.len() != release_sites.len() {
        return None;
    }

    let structure = &body.structure;
    let mut pending = vec![terminal_evaluation(body, structure.blocks.get(structure.root.0)?)?];
    let mut seen = HashSet::new();
    let mut actuals: BTreeMap<usize, BTreeSet<OccurrenceOrdinal>> = BTreeMap::new();
    let mut proved_releases = 0;
    while let Some(site) = pending.pop() {
        if !seen.insert(site) { return None; }
        if let Some(&slot) = release_sites.get(&site) {
            let OccurrenceNode::Expression(argument) = *structure.edges.get(&(
                OccurrenceParent::Expression(site), OccurrenceEdge::CallArgument(0),
            ))? else { return None; };
            if !actuals.entry(slot).or_default().insert(argument) { return None; }
            proved_releases += 1;
            continue;
        }
        for edge in [OccurrenceEdge::ThenBranch, OccurrenceEdge::ElseBranch] {
            let OccurrenceNode::Block(branch) = *structure.edges.get(&(
                OccurrenceParent::Expression(site), edge,
            ))? else { return None; };
            pending.push(terminal_evaluation(body, structure.blocks.get(branch.0)?)?);
        }
    }
    if proved_releases != release_sites.len() || actuals.len() != 2 { return None; }

    let PlainNameFacts::Prepared(names) = &body.plain_names else { return None; };
    let parents = shared_peer_parents(body);
    let choices: HashMap<_, _> = release_sites.keys().copied().map(|site|
        (site, peer_control_choices(body.structure.root, site, &parents))
    ).collect();
    for (&slot, arguments) in &actuals {
        let formal = body.boundary.parameters.get(slot)?;
        if !is_shared_scalar(&formal.ty) || formal_has_named_place(body, function, formal) {
            return None;
        }
        let uses = names.iter().filter_map(|(&occurrence, identity)| matches!(
            identity, PlainNameIdentity::Lexical(binding)
                if is_root_formal(binding, function, formal.span),
        ).then_some(occurrence)).collect::<BTreeSet<_>>();
        if !arguments.is_subset(&uses) { return None; }
        let ScalarType::CheckedReference { inner, .. } = &formal.ty else { return None; };
        if !uses.difference(arguments).all(|&read| choices.iter().all(|(&release, branch)| {
            read_precedes_peer_effect(body, &parents, read, inner, release, branch.as_ref())
        })) {
            return None;
        }
    }
    let mut slots = actuals.into_keys();
    Some((slots.next()?, slots.next()?))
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
) -> BTreeMap<(usize, usize), std::sync::Arc<PreparedRetirement>> {
    #[cfg(test)]
    BUILT_PLANS.with(|count| count.set(count.get() + 1));
    // Only an authored, typed release of an incoming formal can seed
    // the retirement relation. Don't construct alias tables at all when
    // there is no checked release to seed it. Other release operations
    // continue to be handled by the ordinary ownership transfer.
    if !preparation.modules.iter().filter_map(|module| module.as_ref().ok())
        .flat_map(|module| module.functions.values())
        .any(|calls| calls.call_occurrences.iter().any(|&call| exact_safe_release(calls, call)))
    {
        return BTreeMap::new();
    }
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
    let mut effects = (0..bodies.len()).map(|_| PeerEffectBody::default()).collect::<Vec<_>>();
    let mut callers = vec![BTreeSet::new(); bodies.len()];
    for (body, row) in rows.iter().enumerate() {
        for (&site, &formal) in &row.formal_release_sites {
            effects[body].effects.entry(formal).or_default().insert(site);
        }
    }
    for (call, &site) in calls.iter().zip(&occurrences) {
        let caller = &mut effects[call.caller];
        caller.calls.insert(site, call);
        callers[call.callee].insert(call.caller);
        for &formal in &demand[call.callee] {
            match call.arguments.get(formal) {
                Some(mapped) if mapped.len() == 1 => {
                    let &mapped = mapped.first().expect("one resolved release actual");
                    caller.effects.entry(mapped).or_default().insert(site);
                }
                _ => caller.unresolved_effect = true,
            }
        }
    }
    // The least, grounded demand above determines which formals may really
    // release. With that fixed, remove every disproven ordering pair until
    // all remaining closed-call requirements hold, including recursive SCCs.
    // An effect cannot be invented by a cycle with no actual release root.
    let mut compatible_peers: Vec<_> = bodies.iter().zip(&rows).zip(&effects)
        .map(|(((_, _, module, function, body, _), row), effects)| eligible_peer_pairs(
            &module.source, function, body, effects, &row.formal_release_sites,
        )).collect();
    let mut pending: std::collections::VecDeque<_> = compatible_peers.iter().enumerate()
        .filter_map(|(body, pairs)| (!pairs.is_empty()).then_some(body)).collect();
    let mut queued: HashSet<_> = pending.iter().copied().collect();
    while let Some(id) = pending.pop_front() {
        queued.remove(&id);
        let (_, _, _, function, body, _) = bodies[id];
        let remaining = proven_peer_pairs(function, body, &effects[id], &compatible_peers[id], &compatible_peers);
        if remaining.len() != compatible_peers[id].len() {
            compatible_peers[id] = remaining;
            for &caller in &callers[id] {
                if !compatible_peers[caller].is_empty() && queued.insert(caller) {
                    pending.push_back(caller);
                }
            }
        }
    }
    let exclusive_release_pairs: Vec<_> = bodies.iter().zip(&rows)
        .map(|((_, _, _, function, body, _), row)|
            direct_exclusive_release_pair(function, body, &row.formal_release_sites))
        .collect();
    for (call, occurrence) in calls.iter().zip(occurrences) {
        let effects = &demand[call.callee];
        if !effects.is_empty() {
            rows[call.caller].direct_calls.insert(occurrence, effects.clone());
            let mut peers = compatible_peers[call.callee].clone();
            if let Some((a, b)) = exclusive_release_pairs[call.callee] {
                peers.extend([(a, b), (b, a)]);
            }
            if !peers.is_empty() {
                rows[call.caller].shared_peers.insert(occurrence, peers);
            }
        }
    }
    for (row, required) in rows.iter_mut().zip(demand) {
        row.required_inputs = required;
    }
    bodies.into_iter().zip(rows).filter_map(|((module, item, _, _, _, _), row)|
        (!row.required_inputs.is_empty() || !row.direct_calls.is_empty()).then_some(((module, item), std::sync::Arc::new(row)))
    ).collect()
}
