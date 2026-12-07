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
            // Callee validation on distinct formal roots cannot prove
            // ordering for two actual arguments aliasing one allocation.
            // Until a specialized same-owner graph is available, do not
            // issue this certificate for such a call.
            let another_actual = arguments.iter().enumerate().any(|(index, argument)| {
                index != formal && state.point_values.get(*argument).is_some_and(|origins| {
                    origins.iter().any(|other| matches!(facts.get(other.0),
                        Some(ReferenceOrigin::Fresh { loan, .. } | ReferenceOrigin::BorrowedFrom { loan, .. })
                            if loan.origin_place.binding == owner.binding))
                })
            });
            if another_actual {
                return Err(missing());
            }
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

fn direct_formal(
    source: &SourceIdentity,
    function: &ScalarFunction,
    calls: &FunctionCallSites,
    call: OccurrenceOrdinal,
    argument: usize,
) -> Option<usize> {
    let OccurrenceNode::Expression(argument) = *calls.structure.edges.get(&(
        OccurrenceParent::Expression(call), OccurrenceEdge::CallArgument(argument),
    ))? else { return None };
    let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(argument)? else { return None };
    let ty = calls.structure.checked_types.expressions.get(&argument)?;
    if !matches!(ty, ScalarType::CheckedReference { .. })
        || binding.source != *source || binding.function_span != function.span
        || binding.block_span != function.body.span || binding.kind != ReferenceBindingKind::Declared
    {
        return None;
    }
    calls.boundary.parameters.iter().find(|slot|
        slot.span == binding.declaration_span && &slot.ty == ty
    ).map(|slot| slot.ordinal)
}

// Exact preparation evidence: a declaration with a checked release of an
// incoming argument may need a caller-supplied original owner. This only
// nominates a site; the flow proof still requires the reaching origin,
// correct lifetime, and validated actual owner at every invocation.
fn nominal_release_sites(
    source: &SourceIdentity,
    function: &ScalarFunction,
    calls: &FunctionCallSites,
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
        direct_formal(source, function, calls, call.ordinal, 0).map(|formal| (call.ordinal, formal))
    }).collect()
}

#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct PreparedRetirement {
    pub(super) formal_release_sites: HashMap<OccurrenceOrdinal, usize>,
    pub(super) required_inputs: BTreeSet<usize>,
    pub(super) direct_calls: HashMap<OccurrenceOrdinal, BTreeSet<usize>>,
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
            let formal_release_sites = nominal_release_sites(&source.source, function, calls);
            roots.extend(formal_release_sites.values().map(|&formal| FormalRelease { caller: body, formal }));
            declarations.insert((&source.source, function.name_span), body);
            bodies.push((module, item, source, function, calls));
            rows.push(PreparedRetirement { formal_release_sites, ..Default::default() });
        }
    }
    if roots.is_empty() { return BTreeMap::new(); }
    let mut calls = Vec::new();
    let mut occurrences = Vec::new();
    for (caller, (_, _, source, function, body)) in bodies.iter().enumerate() {
        for occurrence in &body.call_occurrences {
            let ResolvedCallTarget::ModuleCallable { source: callee_source, declaration_span,
                concrete: ConcreteCallSelection::Declaration } = &body.sites[occurrence.site].target else { continue };
            let Some(&callee) = declarations.get(&(callee_source, *declaration_span)) else { continue };
            let Some(signature) = body.checked_call_signatures.get(&occurrence.ordinal) else { continue };
            let arguments = (0..signature.parameters.len()).map(|formal| {
                direct_formal(&source.source, function, body, occurrence.ordinal, formal)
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
    let enrolled: HashSet<_> = bodies.iter().map(|&(m, i, _, _, _)| (m, i)).collect();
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
    for (call, occurrence) in calls.iter().zip(occurrences) {
        let effects = &demand[call.callee];
        if !effects.is_empty() {
            rows[call.caller].direct_calls.insert(occurrence, effects.clone());
        }
    }
    for (row, required) in rows.iter_mut().zip(demand) {
        row.required_inputs = required;
    }
    bodies.into_iter().zip(rows).filter_map(|((module, item, _, _, _), row)|
        (!row.required_inputs.is_empty() || !row.direct_calls.is_empty()).then_some(((module, item), row))
    ).collect()
}
