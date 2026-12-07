//! One in-run cache for pure qualified provider obligations. Demand never
//! changes symbolic root order or emits diagnostics from another root.
use super::*;
use super::super::checker_flow::charge_call_work;

#[derive(Default)]
pub(super) struct Cache<'proof> {
    verified: SymbolicSummaryIndex<'proof>,
    verdicts: HashMap<PreparedCallable, Verdict>,
    reported_import_failures: HashSet<(PreparedCallable, ByteSpan, Vec<IntegerSet>)>,
    work: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Evidence {
    Certified,
    Refuted,
    Blocked(PreparedCallable),
    Unavailable,
}

struct Verdict {
    active: bool,
    scheduled: bool,
    evidence: Evidence,
    failure: Option<SymbolicProofDiagnostic>,
}

impl Cache<'_> {
    fn refuter(&self, target: PreparedCallable) -> Result<PreparedCallable, ProjectCheck> {
        let verdict = self.verdicts.get(&target).ok_or(ProjectCheck::Unsupported)?;
        let refuter = match verdict.evidence {
            Evidence::Refuted => target,
            Evidence::Blocked(refuter) => refuter,
            Evidence::Certified | Evidence::Unavailable => return Err(ProjectCheck::Unsupported),
        };
        let receipt = self.verdicts.get(&refuter).ok_or(ProjectCheck::Unsupported)?;
        if receipt.evidence != Evidence::Refuted || !(receipt.scheduled || receipt.failure.is_some()) {
            return Err(ProjectCheck::Unsupported);
        }
        Ok(refuter)
    }

    pub(super) fn record_ranked_refutation(&mut self, target: PreparedCallable, failure: Option<SymbolicProofDiagnostic>) -> Result<(), ProjectCheck> {
        let scheduled = failure.is_none();
        if self.verdicts.insert(target, Verdict { active: true, scheduled, evidence: Evidence::Refuted, failure }).is_some() {
            return Err(ProjectCheck::Unsupported);
        }
        Ok(())
    }

    pub(super) fn take_ranked_refutation(&mut self, target: PreparedCallable, position: usize) -> Result<Option<SymbolicProofDiagnostic>, ProjectCheck> {
        let Some(verdict) = self.verdicts.get_mut(&target) else { return Ok(None); };
        if verdict.evidence != Evidence::Refuted || std::mem::replace(&mut verdict.scheduled, true) {
            return Err(ProjectCheck::Unsupported);
        }
        let mut failure = verdict.failure.take().ok_or(ProjectCheck::Unsupported)?;
        failure.directive_position = position;
        Ok(Some(failure))
    }

    pub(super) fn complete(&self) -> Result<(), ProjectCheck> {
        for (&target, verdict) in &self.verdicts {
            if !verdict.scheduled || verdict.failure.is_some() { return Err(ProjectCheck::Unsupported); }
            match verdict.evidence {
                Evidence::Certified if self.verified.lookup(target).is_none() => return Err(ProjectCheck::Unsupported),
                Evidence::Blocked(_) => { self.refuter(target)?; }
                _ => {}
            }
        }
        Ok(())
    }
}

enum Evaluation<'proof> {
    Checked { active: bool, reusable: bool, entry_result: Option<VerifiedSymbolicResult<'proof>> },
    Blocked(PreparedCallable),
}

struct Job<'proof, 'run, 'case> {
    target: PreparedCallable,
    case: &'case MainFlowProofCase<'proof>,
    issuer: Option<&'case SymbolicSummaryIssuer<'proof>>,
    body: &'run FunctionCallSites,
    function: &'run ScalarFunction,
    owner: &'run ScalarModule,
    origins: Vec<RankedScalarOrigin<'run>>,
    conditional_return: bool,
}

pub(super) fn qualified_boolean_condition<const TAIL: bool>(
    predicate: &super::super::reference::CheckerOrdinaryBoolean,
    allowed: &impl Fn(&ReferenceBindingId, &ScalarType) -> bool,
) -> Option<()> {
    use super::super::reference::{CheckerOrdinaryBoolean as Bool, CheckerPreparedIntegerOperand as Operand};
    let mut pending = vec![predicate];
    while let Some(node) = pending.pop() {
        match node {
            Bool::Constant(_) => {}
            Bool::Binding(id) if allowed(id,&ScalarType::Bool) => {}
            Bool::Integer(integer) if allowed(&integer.binding, &integer.ty) => {}
            Bool::Lexical(comparison) if !comparison.contextual
                && comparison.operands.iter().all(|operand| allowed(operand, &comparison.ty)) => {}
            Bool::Difference(comparison) if TAIL && allowed(&comparison.lhs, &comparison.ty)
                && comparison.rhs.iter().all(|operand| match operand {
                    Operand::Literal(_) => true,
                    Operand::Binding(binding) => allowed(binding, &comparison.ty),
                }) => {}
            Bool::Not(operand) => pending.push(operand),
            Bool::And(operands) | Bool::Or(operands) => pending.extend(operands.iter()),
            _ => return None,
        }
    }
    Some(())
}

// Preflight obligations and canonical Unit control regions
// dominated by the imported prefix. The integer walker, not this shape check,
// selects rows and visits actual reachable requirements in checker order.
fn qualified_requirement_suffix(
    calls: &FunctionCallSites, root_items: &[BlockItem],
    origin_binding: impl Fn(&ReferenceBindingId, &ScalarType) -> bool,
) -> Option<bool> {
    let body = &calls.structure;
    if body.checker_directives.is_empty() { return None; }
    let mut remaining = vec![root_items.iter()];
    let mut blocks = HashSet::new();
    let mut obligations = HashSet::new();
    let mut prepared_comparisons = false;
    let typed_comparison = |expression| {
        if let Some(tree) = body.checker_ordinary_booleans.get(&expression) {
            qualified_boolean_condition::<false>(tree, &origin_binding)?;
            Some(true)
        } else if let Some(comparison) = body.checker_ordinary_integer_comparisons.get(&expression) {
            (!comparison.contextual && comparison.operands.iter().all(|operand|
                origin_binding(operand, &comparison.ty))).then_some(true)
        } else {
            Some(false)
        }
    };
    while let Some(items) = remaining.last_mut() {
        let Some(item) = items.next() else { remaining.pop(); continue; };
        let BlockItemKind::Evaluation { expression } = item.kind else { return None; };
        if let Some(directive) = body.checker_directives.get(&expression) {
            // A metered ordinary guard may also be used for directives.
            // Validate that prepared view even when a simpler predicate is
            // available: another site can enable the ordinary walker.
            let ordinary = typed_comparison(expression)?;
            match directive.predicate.as_ref() {
                Some(CheckerPredicate::Integer(predicate))
                    if origin_binding(&predicate.binding, &predicate.ty) => {}
                Some(CheckerPredicate::DirectiveDisjunction { binding, ty, .. })
                    if origin_binding(binding, ty) => {}
                _ if ordinary => prepared_comparisons = true,
                _ => return None,
            }
            if !obligations.insert(expression) { return None; }
            continue;
        }
        let (condition, then_block, else_block) = match calls.conditionals.get(&expression)? {
            ConditionalRegion::Unit { condition, then_block, .. } => (*condition, *then_block, None),
            ConditionalRegion::Value { condition, then_block, else_block, .. }
                if body.checked_types.expressions.get(&expression) == Some(&ScalarType::Unit) =>
                (*condition, *then_block, Some(*else_block)),
            _ => return None,
        };
        // Validate the same prepared predicate the metered walker selects,
        // including when another condition has enabled ordinary comparisons.
        let ordinary = typed_comparison(condition)?;
        match body.checker_branches.get(&condition) {
            Some(CheckerPredicate::Integer(predicate))
                if origin_binding(&predicate.binding, &predicate.ty) => {}
            _ if ordinary => prepared_comparisons = true,
            _ => return None,
        }
        for arm in else_block.into_iter().chain([then_block]) {
            if arm == body.root || !blocks.insert(arm) { return None; }
            let block = body.blocks.get(arm.0)?;
            if block.unsafe_context { return None; }
            remaining.push(block.items.iter());
        }
    }
    (obligations.len() == body.checker_directives.len()).then_some(prepared_comparisons)
}

impl<'proof, 'run, 'case> Job<'proof, 'run, 'case> {
    fn discover(
        watched: &'case MainFlowProofObserver<'proof>, target: PreparedCallable,
        runtime: SymbolicProofRuntime<'run>,
    ) -> Option<Self> {
        let group = if watched.first.0 == target { &watched.first.1 } else { watched.other.get(&target)? };
        let MainFlowProofCases::Bare { first, rest } = &group.cases else { return None; };
        let owner = runtime.project.modules.get(target.0)?;
        if group.seen || !rest.is_empty() || first.proof_source != &owner.source || first.owner != &owner.source
            || runtime.visits?.get(target.0) != Some(&InitializationVisit::Completed)
        {
            return None;
        }
        let ScalarItem::Function(function) = owner.items.get(target.1)? else { return None; };
        if !function.generic_parameters.is_empty() || !function.overload_arms.is_empty() { return None; }
        let body = runtime.calls.function_body(target.0, target.1, None)?;
        let (origins, conditional_return) = if body.call_occurrences.is_empty() {
            if !group.qualified_closed_leaf || !body.checker_pure_calling_frame()
                || !body.structure.checker_direct_targets.is_empty() || !valid_arbitrary_proof_body(body)
            {
                return None;
            }
            (Vec::new(), false)
        } else {
            scalar_return_origins(body, first.bound.literal().is_none())?
        };
        if (!origins.is_empty() && !origins.iter().any(|(callee, _, _, _)| callee.0 != target.0))
            || origins.iter().any(|(callee, _, _, _)| callee.0 == target.0 && callee.1 >= target.1)
            || (first.bound.literal().is_none() && !(
                matches!(first.bound, MainFlowProofBound::Entry(0) | MainFlowProofBound::EntryAffine { slot: 0, .. })
                && first.relation == IntegerRelation::from_operator(&BinaryOperator::Equal)
                && (if origins.is_empty() {
                    body.boundary.results.first().is_some_and(|out| supports_unary_entry_proof(body, &out.ty))
                } else {
                    matches!(body.boundary.parameters.as_slice(), [input]
                        if body.boundary.results.first().is_some_and(|out| out.ty == input.ty))
                })))
        {
            return None;
        }
        Some(Self { target, case: first, issuer: group.qualified_issuer.as_ref(), body, function, owner, origins, conditional_return })
    }

    fn export_issuer(&self) -> Option<&'case SymbolicSummaryIssuer<'proof>> {
        // Export only an exact unary forwarding definition, including a
        // bounded ordered sequence whose dependencies are all verified.
        // All declared entry restrictions survive.
        let issuer = self.issuer.filter(|issuer| std::ptr::eq(issuer.body, self.body))?;
        let [parameter] = self.body.boundary.parameters.as_slice() else { return None; };
        let case = self.case;
        if !is_integer_type(&parameter.ty)
            || case.guard.always_rejects || !case.guard.domains.is_empty() || case.guard.arity != 1
            || !case.guard.boolean.is_empty()
            || case.relation != IntegerRelation::from_operator(&BinaryOperator::Equal)
            || !case.filter.iter().all(|guard| matches!(guard, CheckerPredicate::Integer(_) | CheckerPredicate::Boolean(true)))
            || !self.body.callable_escapes.is_empty() || !self.body.structure.module_storage_uses.is_empty()
            || self.body.contextual_formal().is_some()
        {
            return None;
        }
        Some(issuer)
    }

    fn summary(&self, entry_result: Option<VerifiedSymbolicResult<'proof>>) -> Option<VerifiedSymbolicSummary<'proof>> {
        let issuer = self.export_issuer()?;
        let case = self.case;
        Some(VerifiedSymbolicSummary {
            target: self.target, canonical_target: issuer.canonical_target, layout: issuer.layout, body: issuer.body,
            result: match entry_result {
                Some(result) => result,
                None => VerifiedSymbolicResult::Constant { bound: case.bound.literal()?, shared: std::cell::OnceCell::new() },
            },
            guards: VerifiedSymbolicGuards::Derived(case.guard.comparisons.clone()),
        })
    }
}

// Share the narrow local-source admission predicate between the bounded
// command and its exact proof runner. The call itself is still checked against
// the resolved owner, layout, and signature where the evidence is used.
pub(super) fn same_package_product_edge(
    caller: PreparedCallable, body: &FunctionCallSites,
    origins: &[RankedScalarOrigin<'_>], calls: &ProjectCallSiteResults,
) -> bool {
    if !origins.iter().any(|(callee, ..)| callee.0 != caller.0) {
        return false;
    }
    match body.boundary.results.as_slice() {
        [result] if result.ty == ScalarType::Bool => true,
        [result] if is_integer_type(&result.ty) && body.boundary.parameters.len() > 1 => {
            origins.iter().all(|(callee, ..)| {
                calls.function_body(callee.0, callee.1, None).is_some_and(|provider| {
                    let Some(root) = provider.structure.blocks.get(provider.structure.root.0) else {
                        return false;
                    };
                    matches!(root.items.as_slice(), [BlockItem { kind: BlockItemKind::FinalOutput(tail), .. }]
                        if provider.conditionals.contains_key(&tail.expression)
                            && super::super::checker_flow::ProductComposition::supports_output(provider, *tail))
                        && provider.call_occurrences.is_empty()
                        && provider.checker_pure_calling_frame()
                })
            })
        }
        _ => false,
    }
}

fn checked_edge(
    caller_target: PreparedCallable, caller: &ScalarModule, body: &FunctionCallSites,
    (target, _, origin, occurrence): RankedScalarOrigin<'_>,
    canonical: &ResolvedCallTarget, provider_body: &FunctionCallSites, runtime: SymbolicProofRuntime<'_>,
) -> Result<(), ProjectCheck> {
    let owner = runtime.project.modules.get(target.0).ok_or(ProjectCheck::MissingRoot)?;
    let signature = body.checked_call_signatures.get(&origin.call).ok_or(ProjectCheck::MissingRootOccurrences)?;
    let [output] = provider_body.boundary.results.as_slice() else { return Err(ProjectCheck::Unsupported); };
    let site = body.sites.get(occurrence.site).ok_or(ProjectCheck::MissingRootOccurrences)?;
    let owner_order = if caller_target.0 == target.0 {
        caller.source == owner.source && target.1 < caller_target.1
            && runtime.visits.and_then(|visits| visits.get(target.0)) == Some(&InitializationVisit::Completed)
    } else {
        completed_namespace_owner(&caller.source, &owner.source, target.0, runtime.visits)
            || (caller.namespace_bindings.iter().any(|binding| binding.target == owner.source)
                && runtime.visits.and_then(|visits| visits.get(target.0)) == Some(&InitializationVisit::Completed))
    };
    if !owner_order
        || !std::ptr::eq(runtime.calls.function_body(target.0, target.1, None).ok_or(ProjectCheck::Unsupported)?, provider_body)
        || output.ordinal != 0
        || !production_bound_reuse::matching_call(
            canonical, owner.target_layout, &provider_body.boundary.parameters, &output.ty,
            caller.target_layout, body, origin, &site.target, signature,
        )
    {
        return Err(ProjectCheck::Unsupported);
    }
    Ok(())
}

fn map_import_argument<'arg>(
    body: &FunctionCallSites, slots: &HashMap<&ReferenceBindingId, usize>,
    (site,argument): &'arg (OccurrenceOrdinal, super::super::reference::CheckerIntegerCallArgument),
) -> Option<super::super::checker_flow::ArgumentSource<'arg>> {
    use super::super::checker_flow::{ArgumentSource,IntegerAffineTransform};
    use super::super::reference::{CheckerIntegerCallArgument, PlainNameIdentity};
    let slot=|source| {
        let PlainNameIdentity::Lexical(id)=body.prepared_plain_name(source)? else {return None;};
        slots.get(id).copied()
    };
    Some(match argument {
        CheckerIntegerCallArgument::Literal(v)=>ArgumentSource::Literal(v),
        CheckerIntegerCallArgument::PlainName | CheckerIntegerCallArgument::ExactBoolean(None)=>ArgumentSource::Slot(slot(*site)?),
        CheckerIntegerCallArgument::ExactBoolean(Some(v))=>ArgumentSource::Boolean(*v),
        CheckerIntegerCallArgument::AffineLexical {source,steps} =>
            ArgumentSource::Affine(slot(*source)?,steps.iter().map(|(r,k)|IntegerAffineTransform::unit(*r,k.clone())).collect()),
        _=>return None,
    })
}

fn imported_proof_guard(
    guard:&CheckedIntegerGuardSlots<'_>,body:&FunctionCallSites,work:&mut usize,
) -> Result<Option<Vec<IntegerSet>>,ProjectCheck> {
    if guard.always_rejects {return Ok(None);}
    if body.boundary.parameters.is_empty() && guard.arity==0 && guard.comparisons.is_empty()
        && guard.domains.is_empty() && guard.boolean.is_empty() {
        return Ok(Some(Vec::new()));
    }
    guard.integer_rectangle(body,work).map(Some).ok_or(ProjectCheck::Unsupported)
}

/// Capture and qualify the exact return of one closed imported activation.
/// Keeping this separate from contract scheduling lets multiple client paths
/// rely on the same checked evaluator rather than duplicating its semantics.
fn capture_imported_rectangle<'a>(
    provider: PreparedCallable, body: &'a FunctionCallSites, source: &'a SourceIdentity,
    result: &ScalarType, supplied: &[Rc<IntegerSet>], repeated: bool,
    runtime: SymbolicProofRuntime<'a>, work: &mut usize,
) -> Result<ActualCallResult, ProjectCheck> {
    use super::super::checker_flow::{covers_all_named_pair_inputs, covers_all_partitioned_call_inputs};
    use super::super::checker_flow::ProductComposition;
    // A closed selection between typed input values can be partitioned
    // exactly without projecting a comparison of distinct arguments onto
    // independent intervals. Reuse the same output evaluator as callers.
    if supplied.len() >= 2 && is_integer_type(result) && body.call_occurrences.is_empty()
        && body.checker_pure_calling_frame() && body.structure.checker_directives.is_empty()
        && body.structure.module_storage_uses.is_empty() && body.callable_escapes.is_empty()
        && body.contextual_formal().is_none()
    {
        let block = body.structure.blocks.get(body.structure.root.0).ok_or(ProjectCheck::Unsupported)?;
        if let [BlockItem { kind: BlockItemKind::FinalOutput(tail), .. }] = block.items.as_slice() {
            if body.conditionals.contains_key(&tail.expression) && ProductComposition::supports_output(body, *tail) {
                let formals = body.boundary.checker_parameter_bindings.as_deref().ok_or(ProjectCheck::Unsupported)?;
                if formals.len() != supplied.len() { return Err(ProjectCheck::Unsupported); }
                let slots = formals.iter().zip(0..supplied.len()).collect();
                let receipt = ProductComposition::new(supplied.to_vec()).finish_output(body, *tail, &slots, work)
                    .ok_or(ProjectCheck::Unsupported)?;
                if receipt.covers(supplied, work) != Some(true) { return Err(ProjectCheck::Unsupported); }
                return Ok(ActualCallResult::Product(receipt));
            }
        }
    }
    let (cursor,pair) = match supplied {
        [_,..] if *result==ScalarType::Bool || body.boundary.parameters.iter().any(|p|p.ty==ScalarType::Bool) =>
            (ExactCallCursor::independent_product(body,supplied,result).ok_or(ProjectCheck::Unsupported)?,None),
        [first, ..] if repeated => {
            let mut cursor=ExactCallCursor::projected_coincident(body,Rc::clone(first),result)
                .ok_or(ProjectCheck::Unsupported)?;
            cursor.observe_named_affine_partitions(true).ok_or(ProjectCheck::Unsupported)?;
            (cursor,None)
        }
        [domain] => {
            let mut cursor=ExactCallCursor::projected(body,Rc::clone(domain),result)
                .ok_or(ProjectCheck::Unsupported)?;
            cursor.observe_named_affine_partitions(true).ok_or(ProjectCheck::Unsupported)?;
            (cursor,None)
        }
        [first,second] => {
            let domain=[first.as_ref().clone(),second.as_ref().clone()];
            let cursor=ExactCallCursor::named_pair_root(body,result,domain.clone(),None)
                .ok_or(ProjectCheck::Unsupported)?;
            (cursor,Some(domain))
        }
        [_,_,_,..] => (ExactCallCursor::independent_product(body,supplied,result)
            .ok_or(ProjectCheck::Unsupported)?,None),
        [] => (ExactCallCursor::new(body,&[],result).ok_or(ProjectCheck::Unsupported)?,None),
    };
    let mut isolated=OrderedFailures::default();
    let (actual,active,dependencies)=run_named_partition_cursor::<true>(
        provider,body,source,cursor,&mut isolated,runtime,true,pair.is_some(),false,
    )?;
    if supplied.is_empty() {
        if active || !dependencies.is_empty() || !isolated.records.is_empty() {return Err(ProjectCheck::Unsupported);}
        let ActualCallResult::Integer(value)=actual else{return Err(ProjectCheck::Unsupported);};
        let root=body.structure.blocks.get(body.structure.root.0).ok_or(ProjectCheck::Unsupported)?;
        let Some(BlockItem{kind:BlockItemKind::FinalOutput(last),..})=root.items.last() else {
            return Err(ProjectCheck::Unsupported);
        };
        return Ok(ActualCallResult::Product(super::super::checker_flow::ProductReceipt::nullary(value,last.span)));
    }
    let complete=if let ActualCallResult::Product(receipt)=&actual {
        receipt.covers(supplied,work)
    } else if let Some(pair)=pair {
        covers_all_named_pair_inputs(&actual,&pair,work)
    } else {
        covers_all_partitioned_call_inputs(&actual,&supplied[0],work)
    };
    if active || !dependencies.is_empty() || !isolated.records.is_empty() || complete != Some(true) {
        return Err(ProjectCheck::Unsupported);
    }
    Ok(actual)
}

impl<'proof, 'case> SelectedSymbolicProof<'proof, 'case> {
    fn qualify_edge(
        &self, caller_target: PreparedCallable, caller: &ScalarModule, body: &FunctionCallSites, origin: RankedScalarOrigin<'_>,
        runtime: SymbolicProofRuntime<'_>, ranked: &HashMap<PreparedCallable, RankedOrderedSymbolic<'_, 'proof>>,
    ) -> Result<(), ProjectCheck> {
        let (target, _, argument, _) = origin;
        if target.0 == caller_target.0 {
            // A local dependency here is specifically an earlier, separately
            // enrolled closed unary issuer. It is not an arbitrary local
            // theorem or a source-order grant of authority.
            let provider = Job::discover(self.watched, target, runtime).ok_or(ProjectCheck::Unsupported)?;
            if argument.arguments.as_slice().len() != 1 || !provider.origins.is_empty() {
                return Err(ProjectCheck::Unsupported);
            }
            let issuer = provider.export_issuer().ok_or(ProjectCheck::Unsupported)?;
            return checked_edge(caller_target, caller, body, origin, issuer.canonical_target, issuer.body, runtime);
        }
        if let Some(provider) = ranked.get(&target) {
            let owner = runtime.project.modules.get(target.0).ok_or(ProjectCheck::MissingRoot)?;
            if !provider.allow_qualified_demand || provider.plan.proof_source != &owner.source
                || !matches!(argument.arguments, super::super::reference::CheckerIntegerCallArguments::Wide(_))
            {
                return Err(ProjectCheck::Unsupported);
            }
            return checked_edge(caller_target, caller, body, origin, provider.plan.canonical_target, provider.plan.typed.body, runtime);
        }
        if argument.arguments.as_slice().len() != 1 { return Err(ProjectCheck::Unsupported); }
        if let Some(summary) = self.qualified.verified.lookup_unique(target) {
            return checked_edge(caller_target, caller, body, origin, summary.canonical_target, summary.body, runtime);
        }
        let provider = Job::discover(self.watched, target, runtime).ok_or(ProjectCheck::Unsupported)?;
        let issuer = provider.export_issuer().ok_or(ProjectCheck::Unsupported)?;
        checked_edge(caller_target, caller, body, origin, issuer.canonical_target, issuer.body, runtime)
    }

    fn ensure_qualified_provider(
        &mut self, first: PreparedCallable, requesting: PreparedCallable, runtime: SymbolicProofRuntime<'_>,
        ranked: &mut HashMap<PreparedCallable, RankedOrderedSymbolic<'_, 'proof>>,
    ) -> Result<(), ProjectCheck> {
        let watched = self.watched;
        let mut stack: Vec<(Job<'_, '_, '_>, usize)> = Vec::new();
        let mut pending = HashSet::new();
        let mut next = Some(first);
        loop {
            if let Some(current) = next.take() {
                charge_call_work(&mut self.qualified.work, 1).ok_or(ProjectCheck::Unsupported)?;
                if current == requesting || pending.contains(&current) {
                    return Err(ProjectCheck::Unsupported);
                }
                if self.qualified.verified.lookup_unique(current).is_none() && !self.qualified.verdicts.contains_key(&current) {
                    if let Some(provider) = ranked.get_mut(&current) {
                        let source = &runtime.project.modules.get(current.0).ok_or(ProjectCheck::MissingRoot)?.source;
                        if let Some(failure) = provider.verify_qualified_demand(source)? {
                            self.qualified.record_ranked_refutation(current, Some(failure))?;
                        } else {
                            let summary = ranked_symbolic_equality(provider.plan, source).ok_or(ProjectCheck::Unsupported)?;
                            self.qualified.verified.insert(summary);
                        }
                    } else {
                        let job = Job::discover(watched, current, runtime).ok_or(ProjectCheck::Unsupported)?;
                        job.export_issuer().ok_or(ProjectCheck::Unsupported)?;
                        pending.insert(current);
                        stack.push((job, 0));
                    }
                }
            }
            let Some((job, index)) = stack.last_mut() else { break; };
            if let Some(&edge) = job.origins.get(*index) {
                self.qualify_edge(job.target, job.owner, job.body, edge, runtime, ranked)?;
                *index += 1;
                next = Some(edge.0);
            } else {
                let (job, _) = stack.pop().ok_or(ProjectCheck::Unsupported)?;
                pending.remove(&job.target);
                self.verify_qualified_job(job, runtime)?;
            }
        }
        if self.qualified.verified.lookup_unique(first).is_none() {
            self.qualified.refuter(first)?;
        }
        Ok(())
    }

    fn verify_qualified_job(
        &mut self, job: Job<'proof, '_, 'case>, runtime: SymbolicProofRuntime<'_>,
    ) -> Result<(), ProjectCheck> {
        let index = std::mem::take(&mut self.qualified.verified);
        let previous_failure = self.failure.take();
        let evaluated = (|| {
            if job.case.bound.literal().is_none() && job.origins.is_empty() {
                if job.export_issuer().is_none() {
                    return Err(ProjectCheck::Unsupported);
                }
                let checked = Self::prove_unary_entry_relationship(
                    job.target, job.body, &job.owner.source, runtime, job.case, &mut self.qualified.work,
                )?;
                let Some((entry_result, failure)) = checked else {
                    return Ok(Evaluation::Checked { active: false, reusable: false, entry_result: None });
                };
                if let Some(failure) = failure {
                    self.record(job.case, job.function, &job.owner.source, 0, failure, None)?;
                    return Ok(Evaluation::Checked { active: true, reusable: false, entry_result: None });
                }
                return Ok(Evaluation::Checked { active: true, reusable: true, entry_result: Some(entry_result) });
            }
            let mut imports = Vec::with_capacity(job.origins.len());
            for &(callee, position, origin, occurrence) in &job.origins {
                let Some(summary) = index.lookup_unique(callee) else {
                    return Ok(Evaluation::Blocked(self.qualified.refuter(callee)?));
                };
                let import = summary.import_ordered(job.target, job.body, position, origin, occurrence, true,
                    Some(job.owner.target_layout), callee.0 == job.target.0)?
                    .ok_or(ProjectCheck::Unsupported)?;
                imports.push(Some(import));
            }
            if job.case.bound.literal().is_none() {
                if job.export_issuer().is_none() { return Err(ProjectCheck::Unsupported); }
                let identity;
                let (expected, result) = match job.case.bound {
                    MainFlowProofBound::Entry(0) => {
                        identity = super::super::checker_flow::IntegerAffineTransform::unit(false, BigInt::from(0));
                        (&identity, VerifiedSymbolicResult::EntryAlias(0))
                    }
                    MainFlowProofBound::EntryAffine { slot: 0, transform, .. } =>
                        (transform.as_ref(), VerifiedSymbolicResult::EntryAffine { slot: 0, transform: Rc::clone(transform) }),
                    _ => return Err(ProjectCheck::Unsupported),
                };
                let (active, directives, returned, failure) =
                    super::super::checker_flow::collect_imported_root_entry_relationship(
                        job.body, &job.function.body, 0, job.case.relation()?, expected, job.case.filter, &mut imports, job.conditional_return,
                    ).ok_or(ProjectCheck::Unsupported)?;
                if active || !directives.is_empty() { return Err(ProjectCheck::Unsupported); }
                if let Some(failure) = failure {
                    self.record(job.case, job.function, &job.owner.source, 0, failure, None)?;
                    return Ok(Evaluation::Checked { active: returned, reusable: false, entry_result: None });
                }
                return Ok(Evaluation::Checked { active: returned, reusable: returned, entry_result: Some(result) });
            }
            let mut scratch = OrderedFailures::default();
            let (active, reusable) = self.check_ranked_scalar_import(
                job.case, job.body, job.function, &job.owner.source, &mut scratch, &mut imports,
            )?;
            if !scratch.records.is_empty() { return Err(ProjectCheck::Unsupported); }
            Ok(Evaluation::Checked { active: active.unwrap_or(false), reusable, entry_result: None })
        })();
        let failure = self.failure.take();
        self.failure = previous_failure;
        self.qualified.verified = index;
        let (active, evidence) = match evaluated? {
            Evaluation::Blocked(refuter) if failure.is_none() => (false, Evidence::Blocked(refuter)),
            Evaluation::Blocked(_) => return Err(ProjectCheck::Unsupported),
            Evaluation::Checked { active, .. } if failure.is_some() => (active, Evidence::Refuted),
            Evaluation::Checked { active, reusable, entry_result } => {
                let certified = reusable && job.summary(entry_result).is_some_and(|summary| {
                    if job.origins.is_empty() {
                        self.qualified.verified.insert(summary);
                        true
                    } else {
                        self.qualified.verified.insert_ordered_dependency_links(summary,
                            job.origins.iter().map(|&(provider, ..)| (provider, provider.0 != job.target.0))).is_some()
                    }
                });
                (active, if certified { Evidence::Certified } else { Evidence::Unavailable })
            }
        };
        if self.qualified.verdicts.insert(job.target, Verdict { active, scheduled: false, evidence, failure }).is_some() {
            return Err(ProjectCheck::Unsupported);
        }
        Ok(())
    }

    fn capture_nested_import<'run>(
        &mut self, provider: PreparedCallable, body: &'run FunctionCallSites,
        supplied: &[Rc<IntegerSet>], runtime: SymbolicProofRuntime<'run>, failure_position: usize,
    ) -> Result<ActualCallResult,ProjectCheck> {
        use super::super::checker_flow::{ArgumentSource,IntegerAffineTransform,PartitionedProofGoal,ProductComposition};
        struct Frame<'a> {
            target: PreparedCallable,
            body: &'a FunctionCallSites,
            calls: Vec<RankedScalarOrigin<'a>>,
            next: usize,
            slots: HashMap<&'a ReferenceBindingId,usize>,
            formals: Vec<usize>,
            base: usize,
        }
        fn frame<'a>(target:PreparedCallable,body:&'a FunctionCallSites,slots:Vec<usize>,base:usize) -> Option<Frame<'a>> {
            if !body.checker_pure_calling_frame() || !body.structure.checker_directives.is_empty()
                || !body.structure.module_storage_uses.is_empty() || !body.callable_escapes.is_empty()
                || body.contextual_formal().is_some() {return None;}
            let (calls,_)=scalar_return_origins(body,true)?;
            let formals=body.boundary.checker_parameter_bindings.as_deref()?;
            if formals.len()!=slots.len() {return None;}
            Some(Frame{target,body,calls,next:0,slots:formals.iter().zip(&slots).map(|(id,n)|(id,*n)).collect(),
                formals:slots,base})
        }
        let watched=self.watched;
        let target_group=|target| if watched.first.0==target {Some(&watched.first.1)}else{watched.other.get(&target)};
        let mut plan=ProductComposition::new(supplied.to_vec());
        let mut stack=vec![frame(provider,body,(0..supplied.len()).collect(),0).ok_or(ProjectCheck::Unsupported)?];
        let identity=Rc::new(IntegerAffineTransform::unit(false,BigInt::default()));
        let mut active=HashSet::from([provider]);
        while let Some(caller)=stack.last_mut() {
            if caller.next==caller.calls.len() {
                let completed=stack.pop().ok_or(ProjectCheck::Unsupported)?;
                let root=completed.body.structure.blocks.get(completed.body.structure.root.0).ok_or(ProjectCheck::Unsupported)?;
                let Some(BlockItem{kind:BlockItemKind::FinalOutput(last),..})=root.items.last() else {
                    return Err(ProjectCheck::Unsupported);
                };
                active.remove(&completed.target);
                let Some(parent)=stack.last_mut() else {
                    if !ProductComposition::supports_output(completed.body,*last) {return Err(ProjectCheck::Unsupported);}
                    let returned=plan.finish_output(completed.body,*last,&completed.slots,&mut self.qualified.work)
                        .ok_or(ProjectCheck::Unsupported)?;
                    return Ok(ActualCallResult::Product(returned));
                };
                if !ProductComposition::supports_output(completed.body,*last){return Err(ProjectCheck::Unsupported);}
                let (returned,spans)=plan.bind_output(completed.body,*last,&completed.slots,&mut self.qualified.work)
                    .ok_or(ProjectCheck::Unsupported)?;
                let module=runtime.project.modules.get(completed.target.0).ok_or(ProjectCheck::MissingRoot)?;
                let ScalarItem::Function(function)=module.items.get(completed.target.1).ok_or(ProjectCheck::MissingRoot)? else {
                    return Err(ProjectCheck::Unsupported);
                };
                if let Some(group)=target_group(completed.target) {
                    let MainFlowProofCases::Bare{first,rest}=&group.cases else{return Err(ProjectCheck::Unsupported);};
                    for claim in std::iter::once(first).chain(rest) {
                        let Some(guard)=imported_proof_guard(&claim.guard,completed.body,&mut self.qualified.work)? else{continue;};
                        let goal=match claim.bound {
                            MainFlowProofBound::Literal(v)=>PartitionedProofGoal::Literal(claim.relation()?,v),
                            MainFlowProofBound::Entry(slot)=>PartitionedProofGoal::EntryAffineComparison {slot,transform:&identity,relation:claim.relation()?},
                            MainFlowProofBound::EntryAffine{slot,transform, .. }=>PartitionedProofGoal::EntryAffineComparison {slot,transform,relation:claim.relation()?},
                            _=>return Err(ProjectCheck::Unsupported),
                        };
                        if let Some(failure)=plan.verify_bound_result(completed.body,&completed.formals,returned,&spans,
                            &guard,goal,&mut self.qualified.work).ok_or(ProjectCheck::Unsupported)? {
                            if self.qualified.reported_import_failures.insert((completed.target,claim.proof,guard)) {
                                self.record(claim,function,&module.source,failure_position,failure,None)?;
                            }
                        }
                    }
                }
                let returned=plan.finish_frame(completed.base,returned).ok_or(ProjectCheck::Unsupported)?;
                let origin=parent.calls[parent.next].2;
                if parent.slots.insert(&origin.binding,returned).is_some(){return Err(ProjectCheck::Unsupported);}
                parent.next+=1;
                continue;
            }
            let (callee,position,origin,occurrence)=caller.calls[caller.next];
            let caller_module=runtime.project.modules.get(caller.target.0).ok_or(ProjectCheck::MissingRoot)?;
            let module=runtime.project.modules.get(callee.0).ok_or(ProjectCheck::MissingRoot)?;
            let ScalarItem::Function(function)=module.items.get(callee.1).ok_or(ProjectCheck::MissingRoot)? else {
                return Err(ProjectCheck::Unsupported);
            };
            let callee_body=runtime.calls.function_body(callee.0,callee.1,None).ok_or(ProjectCheck::Unsupported)?;
            let [output]=callee_body.boundary.results.as_slice() else{return Err(ProjectCheck::Unsupported);};
            if !callee_body.checker_pure_calling_frame() || !callee_body.structure.checker_directives.is_empty()
                || !callee_body.structure.module_storage_uses.is_empty() || !callee_body.callable_escapes.is_empty()
                || callee_body.contextual_formal().is_some() {
                return Err(ProjectCheck::Unsupported);
            }
            let resolved = &caller.body.sites.get(occurrence.site).ok_or(ProjectCheck::MissingRootOccurrences)?.target;
            let group=target_group(callee);
            let canonical=if let Some(group)=group {
                let issuer=group.qualified_issuer.as_ref().ok_or(ProjectCheck::Unsupported)?;
                if !std::ptr::eq(issuer.body,callee_body){return Err(ProjectCheck::Unsupported);}
                issuer.canonical_target
            }else{resolved};
            checked_edge(caller.target,caller_module,caller.body,(callee,position,origin,occurrence),canonical,callee_body,runtime)?;
            let mut args=origin.arguments.as_slice().iter().map(|a|map_import_argument(caller.body,&caller.slots,a))
                .collect::<Option<Vec<_>>>().ok_or(ProjectCheck::Unsupported)?;
            let repeated=args.len()>1 && args.windows(2).all(|pair|
                matches!((&pair[0],&pair[1]),(ArgumentSource::Slot(a),ArgumentSource::Slot(b)) if a==b));
            let signature=caller.body.checked_call_signatures.get(&origin.call).ok_or(ProjectCheck::MissingRootOccurrences)?;
            let images=plan.argument_images(&args,&signature.parameters,&mut self.qualified.work)
                .ok_or(ProjectCheck::Unsupported)?;
            let actual=if callee_body.call_occurrences.is_empty() {
                capture_imported_rectangle(callee,callee_body,&module.source,&output.ty,&images,repeated,runtime,&mut self.qualified.work)?
            } else {
                if !active.insert(callee) {return Err(ProjectCheck::Unsupported);}
                let base=plan.slot_count().ok_or(ProjectCheck::Unsupported)?;
                let slots=plan.bind_arguments(&args).ok_or(ProjectCheck::Unsupported)?;
                stack.push(frame(callee,callee_body,slots,base).ok_or(ProjectCheck::Unsupported)?);
                continue;
            };
            if let Some(group)=group {
                let MainFlowProofCases::Bare{first,rest}=&group.cases else{return Err(ProjectCheck::Unsupported);};
                for claim in std::iter::once(first).chain(rest) {
                    let Some(guard)=imported_proof_guard(&claim.guard,callee_body,&mut self.qualified.work)? else{continue;};
                    let goal=match claim.bound {
                        MainFlowProofBound::Literal(v)=>PartitionedProofGoal::Literal(claim.relation()?,v),
                        MainFlowProofBound::Entry(slot)=>PartitionedProofGoal::EntryAffineComparison {slot,transform:&identity,relation:claim.relation()?},
                        MainFlowProofBound::EntryAffine{slot,transform, .. }=>PartitionedProofGoal::EntryAffineComparison {slot,transform,relation:claim.relation()?},
                        _=>return Err(ProjectCheck::Unsupported),
                    };
                    if let Some(failure)=plan.verify_reached(&actual,&args,callee_body,&guard,goal,&mut self.qualified.work)
                        .ok_or(ProjectCheck::Unsupported)? {
                        if self.qualified.reported_import_failures.insert((callee,claim.proof,guard)) {
                            self.record(claim,function,&module.source,failure_position,failure,None)?;
                        }
                    }
                }
            }
            if repeated && matches!(actual,ActualCallResult::PartitionedInteger(_)){args.truncate(1);}
            plan.invoke(&actual,&args,&mut self.qualified.work).ok_or(ProjectCheck::Unsupported)?;
            if caller.slots.insert(&origin.binding,plan.last_slot().ok_or(ProjectCheck::Unsupported)?).is_some(){return Err(ProjectCheck::Unsupported);}
            caller.next+=1;
        }
        Err(ProjectCheck::Unsupported)
    }

    fn collect_closed_product_boolean(
        &mut self,target:PreparedCallable,calls:&FunctionCallSites,function:&ScalarFunction,
        source:&SourceIdentity,effects:&OrderedFailures,runtime:SymbolicProofRuntime<'_>,
    ) -> Result<Option<bool>,ProjectCheck> {
        if !closed_literal_proof_body(calls)||!product_boolean_proof_shape(calls){return Ok(None);}
        let group=if self.watched.first.0==target {Some(&self.watched.first.1)}else{self.watched.other.get(&target)};
        let Some(group)=group else{return Ok(None);};
        let MainFlowProofCases::Bare{first,rest}=&group.cases else{return Ok(None);};
        let mut observed=false;
        for proof in std::iter::once(first).chain(rest) {
            let Some(domains)=imported_proof_guard(&proof.guard,calls,&mut self.qualified.work)? else{continue;};
            if domains.iter().any(IntegerSet::is_empty){continue;}
            let input=domains.iter().cloned().map(Rc::new).collect::<Vec<_>>();
            let result=capture_imported_rectangle(target,calls,source,&ScalarType::Bool,&input,false,runtime,&mut self.qualified.work)?;
            let ActualCallResult::Product(receipt)=result else{return Err(ProjectCheck::Unsupported);};
            let goal=super::super::checker_flow::PartitionedProofGoal::Literal(proof.relation()?,
                proof.bound.literal().ok_or(ProjectCheck::Unsupported)?);
            let verdict=receipt.verify(calls,&domains,goal,&mut self.qualified.work).ok_or(ProjectCheck::Unsupported)?;
            if !verdict.applicable {return Err(ProjectCheck::Unsupported);}
            observed=true;
            if let Some(failure)=verdict.failure {
                self.record(proof,function,source,effects.records.len(),failure,None)?;
            }
        }
        Ok(Some(observed))
    }

    fn check_imported_entry(
        &mut self, target: PreparedCallable, body: &FunctionCallSites, function: &ScalarFunction,
        source: &SourceIdentity, effects: &OrderedFailures, runtime: SymbolicProofRuntime<'_>,
    ) -> Result<Option<bool>, ProjectCheck> {
        use super::super::checker_flow::{
            exact_unary_result_image,
            verify_coincident_call_return, verify_named_pair_return, verify_partitioned_call_return, ImportedVerifiedReturn, IntegerAffineTransform, PartitionedProofGoal,
        };
        use super::super::reference::{CheckerIntegerCallArgument, PlainNameIdentity};
        let group = |id| if self.watched.first.0 == id { Some(&self.watched.first.1) } else { self.watched.other.get(&id) };
        if !body.boundary.results.first().is_some_and(|result|is_integer_type(&result.ty)||result.ty==ScalarType::Bool) {
            return Ok(None);
        }
        let Some(consumer) = group(target) else { return Ok(None); };
        let Some((origins, conditional)) = scalar_return_origins(body, true) else { return Ok(None); };
        let caller = runtime.project.modules.get(target.0).ok_or(ProjectCheck::MissingRoot)?;
        let formals = body.boundary.checker_parameter_bindings.as_deref().ok_or(ProjectCheck::Unsupported)?;
        if formals.is_empty() || formals.iter().zip(&body.boundary.parameters).any(|(_, input)| !is_integer_type(&input.ty) && input.ty != ScalarType::Bool) {
            return Ok(None);
        }
        if !origins.iter().any(|(callee, ..)| runtime.project.modules.get(callee.0)
            .is_some_and(|owner| owner.source.project != source.project || owner.source.package != source.package))
            && !same_package_product_edge(target, body, &origins, runtime.calls)
        { return Ok(None); }
        let mut leaves = Vec::with_capacity(origins.len());
        for &(provider, position, origin, occurrence) in &origins {
            let owner = runtime.project.modules.get(provider.0).ok_or(ProjectCheck::MissingRoot)?;
            let provider_group = group(provider);
            let provider_body = runtime.calls.function_body(provider.0, provider.1, None).ok_or(ProjectCheck::Unsupported)?;
            let resolved = &body.sites.get(occurrence.site).ok_or(ProjectCheck::MissingRootOccurrences)?.target;
            let issuer=if let Some(watched)=provider_group {
                let issuer=watched.qualified_issuer.as_ref().ok_or(ProjectCheck::Unsupported)?;
                if !std::ptr::eq(issuer.body, provider_body) {return Err(ProjectCheck::Unsupported);}
                issuer.canonical_target
            } else {
                // A proof-free function contributes its original typed body,
                // not a guessed postcondition or declaration-name shortcut.
                resolved
            };
            checked_edge(target, caller, body, (provider, position, origin, occurrence),
                issuer, provider_body, runtime)?;
            if !provider_body.checker_pure_calling_frame()
                || !provider_body.structure.checker_directives.is_empty() || !provider_body.structure.module_storage_uses.is_empty()
                || !provider_body.callable_escapes.is_empty() || provider_body.contextual_formal().is_some()
            {
                return Err(ProjectCheck::Unsupported);
            }
            let ScalarItem::Function(provider_fn) = owner.items.get(provider.1).ok_or(ProjectCheck::MissingRoot)? else {
                return Err(ProjectCheck::Unsupported);
            };
            let provider_cases = match provider_group.map(|g| &g.cases) {
                Some(MainFlowProofCases::Bare {first,rest}) => Some((first,rest)),
                Some(_) => return Err(ProjectCheck::Unsupported),
                None => None,
            };
            let [result] = provider_body.boundary.results.as_slice() else { return Err(ProjectCheck::Unsupported); };
            leaves.push((provider, position, origin, owner, provider_body, provider_fn, provider_cases, result));
        }
        let MainFlowProofCases::Bare { first, rest } = &consumer.cases else { return Err(ProjectCheck::Unsupported); };
        let identity = IntegerAffineTransform::unit(false, BigInt::default());
        let identity_transform = Rc::new(IntegerAffineTransform::unit(false, BigInt::default()));
        let mut any_active = false;
        for case in std::iter::once(first).chain(rest) {
            let domains = case.guard.integer_rectangle(body, &mut self.qualified.work).ok_or(ProjectCheck::Unsupported)?;
            if domains.len() != formals.len() { return Err(ProjectCheck::Unsupported); }
            if domains.iter().any(IntegerSet::is_empty) { continue; }
            if leaves.iter().any(|(_,_,_,_,body,..)|!body.call_occurrences.is_empty()) {
                let inputs=domains.iter().cloned().map(Rc::new).collect::<Vec<_>>();
                let actual=self.capture_nested_import(target,body,&inputs,runtime,effects.records.len())?;
                let ActualCallResult::Product(receipt)=actual else{return Err(ProjectCheck::Unsupported);};
                let goal=match case.bound {
                    MainFlowProofBound::Literal(v)=>PartitionedProofGoal::Literal(case.relation()?,v),
                    MainFlowProofBound::Entry(slot)=>PartitionedProofGoal::EntryAffineComparison {slot,transform:&identity_transform,relation:case.relation()?},
                    MainFlowProofBound::EntryAffine{slot,transform, .. }=>PartitionedProofGoal::EntryAffineComparison {slot,transform,relation:case.relation()?},
                    _=>return Err(ProjectCheck::Unsupported),
                };
                let verdict=receipt.verify(body,&domains,goal,&mut self.qualified.work).ok_or(ProjectCheck::Unsupported)?;
                if !verdict.applicable{return Err(ProjectCheck::Unsupported);}
                if let Some(failure)=verdict.failure {
                    self.record(case,function,source,effects.records.len(),failure,None)?;
                }
                any_active=true;
                continue;
            }
            let formal_domains: HashMap<_, _> = formals.iter().zip(domains.into_iter().map(Rc::new)).collect();
            let mut outputs = HashMap::with_capacity(leaves.len());
            // A pure call's result can depend only on its original argument
            // sources. Disjoint source sets mean the independent product of their
            // exact images is realizable; shared sources must not be flattened.
            let mut output_sources: HashMap<&ReferenceBindingId, HashSet<&ReferenceBindingId>> = HashMap::new();
            let mut returns = Vec::with_capacity(leaves.len());
            let mut shared_source = false;
            let mut has_inline_affine = false;
            let mut projected_outputs = HashSet::new();
            use super::super::checker_flow::{ArgumentSource,ProductComposition};
            let compose = |returns: &[(usize, ActualCallResult, Vec<Rc<IntegerSet>>)], work: &mut usize| {
                let entry = formals.iter().map(|formal|formal_domains.get(formal).cloned()).collect::<Option<Vec<_>>>()?;
                let mut plan=ProductComposition::new(entry.clone());
                let mut slots: HashMap<_,_>=formals.iter().enumerate().map(|(i,id)|(id,i)).collect();
                for (i,((_,actual,_),(_,_,origin,..))) in returns.iter().zip(&leaves).enumerate() {
                    let mut args=origin.arguments.as_slice().iter().map(|arg|map_import_argument(body,&slots,arg))
                        .collect::<Option<Vec<_>>>()?;
                    if matches!(actual,ActualCallResult::PartitionedInteger(_)) && args.len()>1 {
                        if !args.windows(2).all(|a| matches!((&a[0],&a[1]),(ArgumentSource::Slot(x),ArgumentSource::Slot(y)) if x==y)) {
                            return None;
                        }
                        args.truncate(1);
                    }
                    plan.invoke(actual,&args,work)?;
                    if slots.insert(&origin.binding,formals.len()+i).is_some() {return None;}
                }
                Some((plan,slots,entry))
            };
            let consumed: HashSet<_> = leaves.iter().flat_map(|&(_, _, origin, ..)| origin.arguments.as_slice())
                .filter_map(|(expression, argument)| {
                    let site = match argument {
                        CheckerIntegerCallArgument::PlainName | CheckerIntegerCallArgument::ExactBoolean(None) => *expression,
                        CheckerIntegerCallArgument::AffineLexical { source, .. } => *source,
                        _ => return None,
                    };
                    let PlainNameIdentity::Lexical(binding) = body.prepared_plain_name(site)? else { return None; };
                    Some(binding)
                }).collect();
            for &(provider, position, origin, owner, provider_body, provider_fn, provider_cases, result) in &leaves {
                let arguments = origin.arguments.as_slice();
                let repeated = if let [(first, CheckerIntegerCallArgument::PlainName), rest @ ..] = arguments {
                    !rest.is_empty() && rest.iter().all(|(expression, argument)|
                        matches!(argument, CheckerIntegerCallArgument::PlainName)
                            && body.prepared_plain_name(*expression) == body.prepared_plain_name(*first))
                } else { false };
                let mut supplied = Vec::new();
                let mut distinct_formals = HashSet::new();
                let mut correlated_arguments = false;
                for (expression, argument) in arguments {
                    if matches!(argument,CheckerIntegerCallArgument::ExactBoolean(_)) {has_inline_affine=true;}
                    let domain = match argument {
                        CheckerIntegerCallArgument::PlainName | CheckerIntegerCallArgument::ExactBoolean(None) | CheckerIntegerCallArgument::AffineLexical {..} => {
                            let (site, transform) = match argument {
                                CheckerIntegerCallArgument::AffineLexical {source, steps} => {
                                    has_inline_affine = true;
                                    (*source, Some(steps))
                                }
                                _ => (*expression, None),
                            };
                            match body.prepared_plain_name(site) {
                            Some(PlainNameIdentity::Lexical(input)) => {
                                let mut add_source = |source| {
                                    let fresh = distinct_formals.insert(source);
                                    fresh || repeated || arguments.len() == 1
                                };
                                let independent = if formal_domains.contains_key(input) { add_source(input) }
                                    else { output_sources.get(input).ok_or(ProjectCheck::Unsupported)?
                                        .iter().fold(true, |all, source| add_source(*source) && all) };
                                if !independent || projected_outputs.contains(input) { correlated_arguments = true; }
                                let original = formal_domains.get(input).or_else(|| outputs.get(input)).ok_or(ProjectCheck::Unsupported)?;
                                if let Some(steps) = transform {
                                    let ty = body.structure.checked_types.expressions.get(expression).ok_or(ProjectCheck::Unsupported)?;
                                    let (min,max) = super::super::typecheck::integer_bounds(ty).ok_or(ProjectCheck::Unsupported)?;
                                    let mut values=Rc::clone(original);
                                    for (reflected,offset) in steps.iter() {
                                        let transform=IntegerAffineTransform::unit(*reflected,offset.clone());
                                        transform.fits(&values,&min,&max).ok_or(ProjectCheck::Unsupported)?;
                                        values=Rc::new(transform.apply(&values,false));
                                    }
                                    values
                                } else { Rc::clone(original) }
                            }
                            _ => return Err(ProjectCheck::Unsupported),
                            }
                        },
                        CheckerIntegerCallArgument::Literal(value) => Rc::new(IntegerSet::singleton(value)),
                        CheckerIntegerCallArgument::ExactBoolean(Some(value))=>Rc::new(IntegerSet::singleton(&BigInt::from(u8::from(*value)))),
                        _ => return Err(ProjectCheck::Unsupported),
                    };
                    supplied.push(domain);
                }
                if correlated_arguments {
                    // Reproject from the exact caller lanes, not from an
                    // earlier activation-wide image that can contain values
                    // requiring mutually exclusive input combinations.
                    let (plan,slots,_)=compose(&returns,&mut self.qualified.work).ok_or(ProjectCheck::Unsupported)?;
                    let mapped=arguments.iter().map(|arg|map_import_argument(body,&slots,arg)).collect::<Option<Vec<_>>>()
                        .ok_or(ProjectCheck::Unsupported)?;
                    let signature=body.checked_call_signatures.get(&origin.call).ok_or(ProjectCheck::MissingRootOccurrences)?;
                    supplied=plan.argument_images(&mapped,&signature.parameters,&mut self.qualified.work)
                        .ok_or(ProjectCheck::Unsupported)?;
                }
                let actual=capture_imported_rectangle(
                    provider,provider_body,&owner.source,&result.ty,&supplied,repeated,runtime,&mut self.qualified.work,
                )?;
                // A product receipt keeps a distinct formal lane for each
                // parameter, unlike the coincident unary cursor. For a
                // repeated actual, refute only a reachable joint invocation.
                correlated_arguments |= repeated && matches!(actual, ActualCallResult::Product(_));
                shared_source |= correlated_arguments;

                for claim in provider_cases.into_iter().flat_map(|(first,rest)|std::iter::once(first).chain(rest)) {
                    let Some(mut domain)=imported_proof_guard(&claim.guard,provider_body,&mut self.qualified.work)? else{continue;};
                    if domain.len() != supplied.len() { return Err(ProjectCheck::Unsupported); }
                    for (restricted, passed) in domain.iter_mut().zip(&supplied) {
                        match restricted.intersection(passed) {
                            IntegerIntersection::Unchanged => {}
                            IntegerIntersection::Changed(kept) => *restricted = kept,
                            IntegerIntersection::Empty => *restricted = IntegerSet::default(),
                        }
                    }
                    let projected_repeat = repeated && matches!(actual, ActualCallResult::PartitionedInteger(_));
                    if projected_repeat {
                        let mut common = domain.first().ok_or(ProjectCheck::Unsupported)?.clone();
                        for relation in &domain[1..] {
                            match common.intersection(relation) {
                                IntegerIntersection::Unchanged => {}
                                IntegerIntersection::Changed(kept) => common = kept,
                                IntegerIntersection::Empty => { common = IntegerSet::default(); break; }
                            }
                        }
                        domain = vec![common];
                    }
                    if domain.iter().any(IntegerSet::is_empty) { continue; }
                    let goal = match claim.bound {
                        MainFlowProofBound::Literal(bound) => PartitionedProofGoal::Literal(claim.relation()?, bound),
                        MainFlowProofBound::Entry(slot) if claim.relation == IntegerRelation::from_operator(&BinaryOperator::Equal) =>
                            PartitionedProofGoal::EntryEquality(slot),
                        MainFlowProofBound::Entry(slot) =>
                            PartitionedProofGoal::EntryAffineComparison { slot, transform: &identity_transform, relation: claim.relation()? },
                        MainFlowProofBound::EntryAffine { slot, transform, .. } =>
                            PartitionedProofGoal::EntryAffineComparison { slot, transform, relation: claim.relation()? },
                        _ => return Err(ProjectCheck::Unsupported),
                    };
                    let verdict = if let ActualCallResult::Product(r)=&actual {
                        r.verify(provider_body,&domain,goal,&mut self.qualified.work)
                    } else {match domain.as_slice() {
                        [axis] if repeated => verify_coincident_call_return(provider_body, &actual, axis, goal, &mut self.qualified.work),
                        [unary] => verify_partitioned_call_return(provider_body, &actual, unary, false, goal, Some(&mut self.qualified.work)),
                        [_, _] => verify_named_pair_return(provider_body, &actual,
                            domain.as_slice().try_into().map_err(|_| ProjectCheck::Unsupported)?, goal, &mut self.qualified.work),
                        _ => return Err(ProjectCheck::Unsupported),
                    }}.ok_or(ProjectCheck::Unsupported)?;
                    if !verdict.applicable { return Err(ProjectCheck::Unsupported); }
                    if let Some(failure) = verdict.failure {
                        let failure = if correlated_arguments {
                            let (plan, slots, _) = compose(&returns, &mut self.qualified.work)
                                .ok_or(ProjectCheck::Unsupported)?;
                            let args = arguments.iter().map(|arg|map_import_argument(body,&slots,arg))
                                .collect::<Option<Vec<_>>>().ok_or(ProjectCheck::Unsupported)?;
                            let guards = if projected_repeat { Cow::Owned(vec![domain[0].clone(); args.len()]) }
                                else { Cow::Borrowed(domain.as_slice()) };
                            let Some(reached_failure) = plan.verify_reached(&actual, &args, provider_body, &guards, goal, &mut self.qualified.work)
                                .ok_or(ProjectCheck::Unsupported)? else { continue; };
                            reached_failure
                        } else { failure };
                        let work = domain.iter().fold(1usize, |count, cell| count.saturating_add(cell.interval_count()));
                        charge_call_work(&mut self.qualified.work, work).ok_or(ProjectCheck::Unsupported)?;
                        if self.qualified.reported_import_failures.insert((provider, claim.proof, domain)) {
                            self.record(claim, provider_fn, &owner.source, effects.records.len(), failure, None)?;
                        }
                    }
                }
                if consumed.contains(&origin.binding) {
                    if correlated_arguments { projected_outputs.insert(&origin.binding); }
                    let image = match &actual {
                        ActualCallResult::PartitionedInteger(pieces) => exact_unary_result_image(pieces, &mut self.qualified.work),
                        ActualCallResult::PartitionedIntegerPair(pair) => pair.exact_result_image(&mut self.qualified.work),
                        ActualCallResult::Product(r) => r.image(&mut self.qualified.work),
                        _ => None,
                    }.ok_or(ProjectCheck::Unsupported)?;
                    if image.is_empty() || output_sources.insert(&origin.binding,distinct_formals).is_some()
                        || outputs.insert(&origin.binding, Rc::new(image)).is_some() {
                        return Err(ProjectCheck::Unsupported);
                    }
                }
                returns.push((position, actual, supplied));
            }
            // For a straight chain of derived results, compose exact return pieces
            // in caller-entry coordinates instead of materializing unrelated affine
            // intermediates into a single equivalence class.
            let eq = IntegerRelation::from_operator(&BinaryOperator::Equal);
            let composable_goal = match case.bound {
                MainFlowProofBound::Entry(slot) if case.relation == eq => Some(PartitionedProofGoal::EntryEquality(slot)),
                MainFlowProofBound::Entry(slot) => Some(PartitionedProofGoal::EntryAffineComparison { slot, transform: &identity_transform, relation: case.relation()? }),
                MainFlowProofBound::EntryAffine {slot,transform, .. } =>
                    Some(PartitionedProofGoal::EntryAffineComparison {slot,transform,relation: case.relation()?}),
                MainFlowProofBound::Literal(bound) => Some(PartitionedProofGoal::Literal(case.relation()?,bound)),
                _ => None,
            };
            let root=body.structure.blocks.get(body.structure.root.0).ok_or(ProjectCheck::Unsupported)?;
            let Some(BlockItem{kind:BlockItemKind::FinalOutput(last),..})=root.items.last() else{return Err(ProjectCheck::Unsupported);};
            let compose_tail = ProductComposition::supports_output(body,*last);
            let constrained_return = returns.iter().any(|(_, result, _)|
                matches!(result, ActualCallResult::Product(receipt) if receipt.has_constraints()));
            if let Some(goal) = composable_goal.filter(|_| compose_tail && (constrained_return || !outputs.is_empty() || has_inline_affine || shared_source || conditional && returns.len() > 1
                || body.boundary.results[0].ty==ScalarType::Bool)) {
                let (plan, slots, entry) = compose(&returns,&mut self.qualified.work).ok_or(ProjectCheck::Unsupported)?;
                let receipt=if conditional {plan.finish_output(body,*last,&slots,&mut self.qualified.work)}
                    else {plan.finish(last.span,&mut self.qualified.work)}.ok_or(ProjectCheck::Unsupported)?;
                let guards=entry.into_iter().map(|v|v.as_ref().clone()).collect::<Vec<_>>();
                let checked=receipt.verify(body,&guards,goal,&mut self.qualified.work).ok_or(ProjectCheck::Unsupported)?;
                if !checked.applicable {return Err(ProjectCheck::Unsupported);}
                if let Some(failure)=checked.failure {self.record(case,function,source,effects.records.len(),failure,None)?;}
                any_active=true;
                continue;
            }
            // The ordinary representation stores only one affine class.
            // Do not attach a projected rectangle to a correlated invocation.
            if shared_source || has_inline_affine { return Err(ProjectCheck::Unsupported); }
            let mut imports = Vec::with_capacity(returns.len());
            for (position, actual, supplied) in &returns {
                let (result, domain) = match actual {
                    ActualCallResult::PartitionedInteger(pieces) =>
                        (ImportedVerifiedReturn::UnaryPartitions(pieces), Some((0, supplied[0].as_ref()))),
                    ActualCallResult::PartitionedIntegerPair(pair) =>
                        (ImportedVerifiedReturn::PairPartitions(pair), None),
                    ActualCallResult::Product(r) => (ImportedVerifiedReturn::ProductPartitions(r),None),
                    _ => return Err(ProjectCheck::Unsupported),
                };
                imports.push(Some(ImportedLocal {
                    position: *position, guards: Vec::new(), values: ImportedIntegerValues::Shared {
                        result, guards: &[], domain, meter_rectangle: true, full_ranked_meter: true,
                    },
                }));
            }
            let checked = match case.bound {
                MainFlowProofBound::Entry(slot) => Some((slot, &identity)),
                MainFlowProofBound::EntryAffine { slot, transform, .. } => Some((slot, transform.as_ref())),
                _ => None,
            };
            let (active, directives, returned, failure) = if let Some((entry, expected)) = checked {
                super::super::checker_flow::collect_imported_root_entry_relationship(
                    body, &function.body, entry, case.relation()?, expected, case.filter, &mut imports, conditional,
                )
            } else {
                super::super::checker_flow::collect_imported_root_literal_proof(
                    body, &function.body, case.relation()?, case.bound.literal().ok_or(ProjectCheck::Unsupported)?,
                    case.filter, &mut imports, conditional,
                )
            }.ok_or(ProjectCheck::Unsupported)?;
            if active || !directives.is_empty() || !returned { return Err(ProjectCheck::Unsupported); }
            if let Some(failure) = failure {
                self.record(case, function, source, effects.records.len(), failure, None)?;
            }
            any_active = true;
        }
        Ok(Some(any_active))
    }

    pub(super) fn try_collect_in_catalog(
        &mut self, target: PreparedCallable, calls: &FunctionCallSites, function: &ScalarFunction,
        source: &SourceIdentity, effects: &mut OrderedFailures, runtime: SymbolicProofRuntime<'_>,
        ranked: &mut HashMap<PreparedCallable, RankedOrderedSymbolic<'_, 'proof>>,
    ) -> Result<Option<bool>, ProjectCheck> {
        if self.watched.qualified_catalog || !ranked.is_empty() {
            if let Some(active)=self.collect_closed_product_boolean(target,calls,function,source,effects,runtime)? {
                return Ok(Some(active));
            }
        }
        if let Some(active) = self.try_collect_scalar_rectangle(target, calls, function, source, effects, runtime)? {
            return Ok(Some(active));
        }
        if self.watched.qualified_catalog || !ranked.is_empty() {
            if let Some(active) = self.check_imported_entry(target, calls, function, source, effects, runtime)? {
                return Ok(Some(active));
            }
            if let Some(active) = self.try_collect_qualified_provider(target, calls, source, effects, runtime, ranked)? {
                return Ok(Some(active));
            }
            if let Some(active) = self.try_collect_qualified_requirement(target, calls, source, effects, runtime, ranked)? {
                return Ok(Some(active));
            }
        }
        self.try_collect_legacy(target, calls, function, source, effects, runtime)
    }

    pub(super) fn try_collect_qualified_requirement(
        &mut self, target: PreparedCallable, calls: &FunctionCallSites, source: &SourceIdentity,
        effects: &mut OrderedFailures, runtime: SymbolicProofRuntime<'_>,
        ranked: &mut HashMap<PreparedCallable, RankedOrderedSymbolic<'_, 'proof>>,
    ) -> Result<Option<bool>, ProjectCheck> {
        let watched = self.watched;
        if target == watched.first.0 || watched.other.contains_key(&target)
            || !calls.checker_returns_unit() || !calls.checker_named_route_frame()
            || !calls.callable_escapes.is_empty() || !calls.structure.module_storage_uses.is_empty()
            || calls.contextual_formal().is_some()
        {
            return Ok(None);
        }
        let body = &calls.structure;
        let Some(root) = body.blocks.get(body.root.0) else { return Ok(None); };
        let count = calls.call_occurrences.len();
        if count == 0 || root.unsafe_context || root.items.len() <= count {
            return Ok(None);
        }
        let (bindings, requirements) = root.items.split_at(count);
        let mut origins = Vec::with_capacity(count);
        let mut issuers = HashSet::new();
        for (binding, occurrence) in bindings.iter().zip(&calls.call_occurrences) {
            let BlockItemKind::Binding(region) = &binding.kind else { return Ok(None); };
            let [receiver] = region.receivers() else { return Ok(None); };
            let Some(origin) = body.checker_integer_call_locals.get(&(body.root, binding.position)) else { return Ok(None); };
            let Some(&callee) = body.checker_direct_targets.get(&origin.call) else { return Ok(None); };
            if callee.0 == target.0 || occurrence.ordinal != origin.call
                || !is_integer_type(&receiver.ty) || receiver.contextual_storage.is_some()
                || issuers.insert(callee)
                    && Job::discover(watched, callee, runtime).and_then(|job| job.export_issuer()).is_none()
            {
                return Ok(None);
            }
            origins.push(((callee, binding.position, origin, occurrence), &receiver.ty));
        }
        let (enum_match, requirements) = if let Some(BlockItem {
            position, kind: BlockItemKind::Binding(region),
        }) = requirements.first()
        {
            let [receiver] = region.receivers() else { return Ok(None); };
            let Some(origin) = body.checker_ordinary_scalar_locals.get(&(body.root, *position)) else { return Ok(None); };
            if !matches!(&origin.kind, super::super::reference::CheckerOrdinaryScalarLocalKind::EnumMatch {
                qualified_prefix: true, ..
            }) || !is_integer_type(&receiver.ty) || receiver.contextual_storage.is_some() {
                return Ok(None);
            }
            (Some((*position, &origin.binding, &receiver.ty)), &requirements[1..])
        } else {
            (None, requirements)
        };
        // Match only the prepared lexical identities already used as axes by
        // the integer walker. Function-boundary formals are immutable in this
        // closed consumer; the suffix admits no writes or other bindings.
        let Some(formal_bindings) = calls.boundary.checker_parameter_bindings.as_deref() else {
            return Ok(None);
        };
        let caller_formals: HashMap<_, _> = formal_bindings.iter()
            .zip(&calls.boundary.parameters)
            .filter_map(|(binding, formal)| (is_integer_type(&formal.ty) || formal.ty == ScalarType::Bool)
                .then_some((binding, &formal.ty)))
            .collect();
        let imported: HashMap<_,_> = origins.iter().map(|((_,_,origin,_),ty)| (&origin.binding,*ty)).collect();
        let Some(prepared_comparisons) = qualified_requirement_suffix(calls, requirements, |binding, predicate_type| {
            caller_formals.get(binding) == Some(&predicate_type)
                || enum_match.is_some_and(|(_, output, ty)| binding == output && predicate_type == ty)
                || imported.get(binding) == Some(&predicate_type)
        }) else {
            return Ok(None);
        };
        let owner = runtime.project.modules.get(target.0).ok_or(ProjectCheck::MissingRoot)?;
        if owner.source != *source { return Err(ProjectCheck::Unsupported); }
        // Inspect each demand's verdict before touching a later edge.
        // A retained authored refutation owns the diagnostic; it is not
        // equivalent to an unavailable or stale provider generation.
        for &(edge, _) in &origins {
            self.qualify_edge(target, owner, calls, edge, runtime, ranked)?;
            self.ensure_qualified_provider(edge.0, target, runtime, ranked)?;
            if self.qualified.verified.lookup_unique(edge.0).is_none() {
                self.qualified.refuter(edge.0)?;
                return Ok(Some(false));
            }
        }
        let mut imports = Vec::with_capacity(count);
        for &((callee, position, origin, occurrence), _) in &origins {
            // A subsequent demand may have changed an ancestor generation.
            let summary = self.qualified.verified.lookup_unique(callee).ok_or(ProjectCheck::Unsupported)?;
            let import = summary.import_local(target, calls, position, origin, occurrence, false, Some(owner.target_layout))?
                .ok_or(ProjectCheck::Unsupported)?;
            imports.push(Some(import));
        }
        let active = super::super::checker_flow::collect_ordered_imported_root_locals(
            calls, &mut imports, prepared_comparisons, enum_match.map(|(position, ..)| position), &mut |failure| effects.push_callable(calls, source, failure),
        ).ok_or(ProjectCheck::Unsupported)?;
        Ok(Some(active))
    }

    pub(super) fn try_collect_qualified_provider(
        &mut self, target: PreparedCallable, calls: &FunctionCallSites, source: &SourceIdentity,
        effects: &OrderedFailures, runtime: SymbolicProofRuntime<'_>,
        ranked: &mut HashMap<PreparedCallable, RankedOrderedSymbolic<'_, 'proof>>,
    ) -> Result<Option<bool>, ProjectCheck> {
        let watched = self.watched;
        let Some(job) = Job::discover(watched, target, runtime) else { return Ok(None); };
        if !std::ptr::eq(job.body, calls) || job.owner.source != *source { return Err(ProjectCheck::Unsupported); }
        if job.origins.is_empty() && job.export_issuer().is_none() { return Ok(None); }
        // Do not take over unrelated existing narrow qualified routes.
        // The old ranked route still owns wide imports; new unary
        // qualification needs an explicitly enrolled pure owner proof.
        if job.origins.iter().any(|(callee, _, origin, _)| {
            !matches!(origin.arguments, super::super::reference::CheckerIntegerCallArguments::Wide(_))
                && Job::discover(watched, *callee, runtime).and_then(|plan| plan.export_issuer()).is_none()
        }) {
            return Ok(None);
        }
        if !self.qualified.verdicts.contains_key(&target) {
            for &origin in &job.origins {
                self.qualify_edge(job.target, job.owner, job.body, origin, runtime, ranked)?;
                self.ensure_qualified_provider(origin.0, target, runtime, ranked)?;
            }
            self.verify_qualified_job(job, runtime)?;
        }
        let verdict = self.qualified.verdicts.get_mut(&target).ok_or(ProjectCheck::Unsupported)?;
        if std::mem::replace(&mut verdict.scheduled, true) { return Err(ProjectCheck::Unsupported); }
        let active = verdict.active;
        if let Some(mut failure) = verdict.failure.take() {
            if verdict.evidence != Evidence::Refuted { return Err(ProjectCheck::Unsupported); }
            failure.directive_position = effects.records.len();
            self.publish_failure(failure);
        } else if verdict.evidence == Evidence::Refuted {
            return Err(ProjectCheck::Unsupported);
        }
        Ok(Some(active))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn qualified_requirement_visits_wide_prefix_and_live_guards_in_source_order() {
        let [main,provider] = ["main","flow"].map(|name|
            SourceIdentity::new("project".into(),"package".into(),format!("src/{name}.w"),name.into()));
        let library = r#"%%start
            u8(u8) get = fn(input) { input };
            proof same for get(entry) -> (out) where (entry <= 8) ensures (out == core.old(entry)) {}
        %%end"#;
        let mut source = String::from(r#"%%start
            calc = namespace package "src/flow.w";
            unit() check = fn {
        "#);
        for index in 0..8 {
            source.push_str(&format!("u8 seen{index} = calc.get({index});"));
        }
        let out = |code| format!(r#"{{ .stdout = ""; .stderr = ""; .code = {code}; .files = []; }}"#);
        let guard = (0..8).map(|index| format!("seen{index} == {index}")).chain(["seen0 <= 1".to_owned()])
            .collect::<Vec<_>>().join(" && ");
        source.push_str(&format!("if ({guard}) {{ core.require(seen7 == 7, {}); }};",out(30)));
        for index in 0..8 {
            source.push_str(&format!("if (seen{index} <= 7) {{ core.require(seen{index} == {index}, {}); }};",out(40+index)));
        }
        source.push_str("}; %%end");
        let wrong = source.replace("core.require(seen7 == 7","core.require(seen7 == 8");
        for target_layout in [ScalarTargetLayout::NATIVE64,ScalarTargetLayout::WASM32] {
            let run = |text:&str,scope| {
                let parse = |source: &SourceIdentity, text:&str|
                    crate::parse_proof_source(source.clone(),text.to_owned(),&[]).ok().unwrap().1;
                let edge = ScalarNamespaceBinding { binding:"calc".into(),target:provider.clone(),span:ByteSpan::new(0,0) };
                check_loaded_scalar_ordered_local_proof_contexts(Vec::new(),[
                    (parse(&main,text),vec![edge]),(parse(&provider,library),Vec::new())],
                    vec![main.clone(),provider.clone()],ScalarPreparationInputs { target_layout },scope,Vec::new()).unwrap()
            };
            let pass = run(&source,ScalarCheckerScope::CurrentPackage);
            assert!(pass.active && pass.directives.is_empty() && pass.symbolic_diagnostic.is_none());
            let no = run(&wrong,ScalarCheckerScope::CurrentPackage);
            assert_eq!(no.directives.iter().map(|failure|failure.code().clone()).collect::<Vec<_>>(),[30.into(),47.into()]);
            assert!(no.directives.iter().all(|failure|
                failure.source == main && &wrong[failure.condition.start as usize..failure.condition.end as usize]=="seen7 == 8"));
            let idle = run(&wrong,ScalarCheckerScope::MainFlowOnly);
            assert!(!idle.active && idle.directives.is_empty());
        }
    }

    #[test]
    fn qualified_entry_relationships_reexport_ordered_composed_proofs() {
        let [app, hub, left, right] = ["main", "hub", "left", "right"].map(|name| {
            SourceIdentity::new("project".into(), "package".into(), format!("src/{name}.w"), name.into())
        });
        let main = r#"%%start
            joined = namespace package "src/hub.w";
            unit() check_low = fn() {
                u8 seen = joined.compose(0);
                core.require(seen == 2, { .stdout = ""; .stderr = "composed lower"; .code = 67; .files = []; });
            };
            unit() check_high = fn() {
                u8 seen = joined.compose(7);
                core.require(seen == 9, { .stdout = ""; .stderr = "composed upper"; .code = 68; .files = []; });
            };
        %%end"#;
        let wrapper = r#"%%start
            first = namespace package "src/left.w";
            second = namespace package "src/right.w";
            u8(u8) compose = fn(input) {
                u8 first_result = first.shift(input);
                u8 final_result = second.shift(first_result);
                final_result
            };
            proof composition for compose(input) -> (out) where (input <= 7) ensures (out == core.old(input) + 2) {}
        %%end"#;
        let increment = r#"%%start
            u8(u8) shift = fn(input) { u8 next = input + 1; next };
            proof shifted for shift(input) -> (out) where (input <= 7) ensures (out == core.old(input) + 1) {}
        %%end"#;
        let decrement = r#"%%start
            u8(u8) shift = fn(input) { u8 next = input - 1; next };
            proof shifted for shift(input) -> (out) where (input >= 1 && input <= 8) ensures (out == core.old(input) - 1) {}
        %%end"#;
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let run = |main: &str, wrapper: &str, lhs: &str, rhs: &str, scope| {
                let parse = |source: &SourceIdentity, text: &str| {
                    crate::parse_proof_source(source.clone(), text.to_owned(), &[]).ok().unwrap().1
                };
                let edge = |binding: &str, target: &SourceIdentity| ScalarNamespaceBinding {
                    binding: binding.to_owned(), target: target.clone(), span: ByteSpan::new(0, 0),
                };
                let mut wrapper_edges = vec![edge("second", &right)];
                let mut order = vec![app.clone(), hub.clone(), right.clone()];
                let mut app_edges = vec![edge("joined", &hub)];
                if main.contains("next = namespace") { app_edges.push(edge("next", &right)); }
                let mut catalogs = vec![(parse(&app, main), app_edges), (parse(&right, rhs), Vec::new())];
                if wrapper.contains("first = namespace") {
                    wrapper_edges.insert(0, edge("first", &left));
                    order.push(left.clone());
                    catalogs.push((parse(&left, lhs), Vec::new()));
                }
                catalogs.insert(1, (parse(&hub, wrapper), wrapper_edges));
                check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), catalogs, order, ScalarPreparationInputs { target_layout }, scope, Vec::new(),
                )
            };
            let package = ScalarCheckerScope::CurrentPackage;
            let wide = increment.replace("input <= 7", "input <= 8");
            let valid = run(main, wrapper, increment, &wide, package).unwrap();
            assert!(valid.active && valid.directives.is_empty() && valid.symbolic_diagnostic.is_none());
            // These are distinct authenticated occurrences in one returning
            // function, not a deep call chain or fabricated proof values.
            for count in [4, 5, 17, 65] {
                let mut source = String::from(r#"%%start
                    second = namespace package "src/right.w";
                    u8(u8) compose = fn(input) {
                "#);
                let mut previous = String::from("input");
                for step in 0..count {
                    let local = format!("value_{step}");
                    source.push_str(&format!("u8 {local} = second.shift({previous});"));
                    previous = local;
                }
                source.push_str(&format!(
                    "{previous} }}; proof composition for compose(input) -> (out) where (input <= 7) ensures (out == core.old(input) + {count}) {{}} %%end"
                ));
                let provider = increment.replace("input <= 7", "input <= 254");
                let caller = main.replace("seen == 2", &format!("seen == {count}"))
                    .replace("seen == 9", &format!("seen == {}", count + 7));
                let report = run(&caller, &source, increment, &provider, package).unwrap();
                assert!(report.active && report.directives.is_empty() && report.symbolic_diagnostic.is_none(), "{target_layout:?}: {count}");
                let wrong = source.replace(&format!("core.old(input) + {count}"), &format!("core.old(input) + {}", count + 1));
                let report = run(&caller, &wrong, increment, &provider, package).unwrap();
                let diagnostic = report.symbolic_diagnostic.unwrap();
                assert_eq!(diagnostic.proof.source, hub);
                assert_eq!(diagnostic.returned, BigInt::from(count));
                let wrong_guard = increment.replace("input <= 7", &format!("input <= {}", count + 5));
                assert!(matches!(run(&caller, &source, increment, &wrong_guard, package), Err(ScalarOrderedCheckerOutcome::Unsupported)));
            }
            let bad = main.replace("seen == 9", "seen == 8");
            let failure = run(&bad, wrapper, increment, &wide, package).unwrap();
            let [directive] = failure.directives.as_slice() else { panic!("one actual result"); };
            assert_eq!(directive.code(), &BigInt::from(68));
            let nine = BigInt::from(9);
            assert!(directive.witness.intervals_at(0, 0).unwrap().eq([(&nine, &nine)]));
            assert!(failure.symbolic_diagnostic.is_none());
            let wrong = wrapper.replace("core.old(input) + 2", "core.old(input) + 1");
            let failure = run(main, &wrong, increment, &wide, package).unwrap();
            assert!(failure.directives.is_empty() && failure.additional_symbolic_diagnostics.is_empty());
            let witness = failure.symbolic_diagnostic.unwrap();
            assert_eq!(witness.proof.source, hub);
            assert_eq!(witness.returned, BigInt::from(2));
            let zero = BigInt::from(0);
            assert!(witness.witness.intervals_at(0, 0).unwrap().eq([(&zero, &zero)]));
            assert!(matches!(run(main, wrapper, increment, increment, package), Err(ScalarOrderedCheckerOutcome::Unsupported)));
            let identity = wrapper.replace("core.old(input) + 2", "core.old(input)");
            let identity_main = main.replace("seen == 2", "seen == 0").replace("seen == 9", "seen == 7");
            let valid = run(&identity_main, &identity, increment, decrement, package).unwrap();
            assert!(valid.active && valid.directives.is_empty() && valid.symbolic_diagnostic.is_none());
            let not_identity = identity_main.replace("seen == 7", "seen == 8");
            let failure = run(&not_identity, &identity, increment, decrement, package).unwrap();
            let [directive] = failure.directives.as_slice() else { panic!("one actual identity"); };
            let seven = BigInt::from(7);
            assert_eq!(directive.code(), &BigInt::from(68));
            assert!(directive.witness.intervals_at(0, 0).unwrap().eq([(&seven, &seven)]));
            assert!(failure.symbolic_diagnostic.is_none());
            let local = r#"
                u8(u8) nearby = fn(input) { u8 next = input + 1; next };
                proof near_goal for nearby(input) -> (out) where (input <= 7)
                    ensures (out == core.old(input) + 1) {}
            "#;
            let mixed = wrapper.replace("first = namespace package \"src/left.w\";", local)
                .replace("first.shift(input)", "nearby(input)");
            let ordered = r#"%%start
                joined = namespace package "src/hub.w";
                next = namespace package "src/right.w";
                unit() check = fn() {
                    u8 first_value = joined.compose(0);
                    u8 second_value = next.shift(first_value);
                    core.require(first_value == 2, { .stdout = ""; .stderr = "first"; .code = 71; .files = []; });
                    core.require(second_value == 3, { .stdout = ""; .stderr = "second"; .code = 72; .files = []; });
                };
            %%end"#;
            let ordered_pass = run(ordered, &mixed, increment, &wide, package).unwrap();
            assert!(ordered_pass.active && ordered_pass.directives.is_empty());
            let bad_ordered = ordered.replace("first_value == 2", "first_value == 1")
                .replace("second_value == 3", "second_value == 2");
            let ordered_report = run(&bad_ordered, &mixed, increment, &wide, package).unwrap();
            let [first, second] = ordered_report.directives.as_slice() else { panic!("both real ordered requirements"); };
            assert_eq!((first.code(), second.code()), (&71.into(), &72.into()));
            for (failure, expected) in [(first, "first_value == 1"), (second, "second_value == 2")] {
                assert_eq!(failure.source, app);
                assert_eq!(&bad_ordered[failure.condition.start as usize..failure.condition.end as usize], expected);
            }
            let branched = r#"%%start
                joined = namespace package "src/hub.w";
                next = namespace package "src/right.w";
                unit() check = fn() {
                    u8 first_value = joined.compose(0);
                    u8 second_value = next.shift(first_value);
                    if (first_value == 2) {
                        core.require(second_value == 3, { .stdout = ""; .stderr = "selected"; .code = 73; .files = []; });
                    } else {
                        core.require(second_value == 99, { .stdout = ""; .stderr = "other"; .code = 74; .files = []; });
                    };
                    core.require(first_value == 2, { .stdout = ""; .stderr = "joined"; .code = 75; .files = []; });
                };
            %%end"#;
            let selected = run(branched, &mixed, increment, &wide, package).unwrap();
            assert!(selected.active && selected.directives.is_empty());
            let wrong_branch_and_join = branched.replace("if (first_value == 2)", "if (first_value == 1)")
                .replace("core.require(first_value == 2", "core.require(first_value == 1");
            let report = run(&wrong_branch_and_join, &mixed, increment, &wide, package).unwrap();
            let [arm, join] = report.directives.as_slice() else { panic!("only selected arm then joined requirement"); };
            for (failure, code, text) in [(arm, 74, "second_value == 99"), (join, 75, "first_value == 1")] {
                assert_eq!(failure.code(), &BigInt::from(code));
                assert_eq!(failure.source, app);
                assert_eq!(&wrong_branch_and_join[failure.condition.start as usize..failure.condition.end as usize], text);
            }
            let compound = branched.replace("if (first_value == 2)",
                "if (first_value < second_value && !(second_value != 3 || first_value > 4))");
            let both_bindings = run(&compound, &mixed, increment, &wide, package).unwrap();
            assert!(both_bindings.active && both_bindings.directives.is_empty());
            let alternate = compound.replace("first_value < second_value", "first_value > second_value");
            let actual = run(&alternate, &mixed, increment, &wide, package).unwrap();
            let [failure] = actual.directives.as_slice() else { panic!("only alternate arm with compound guard"); };
            assert_eq!(failure.code(), &BigInt::from(74));
            assert_eq!(failure.source, app);
            assert_eq!(&alternate[failure.condition.start as usize..failure.condition.end as usize], "second_value == 99");
            let symbolic = r#"%%start
                joined = namespace package "src/hub.w";
                next = namespace package "src/right.w";
                unit(u8) check = fn(input) {
                    u8 first_value = joined.compose(input);
                    u8 second_value = next.shift(first_value);
                    if (first_value == input && second_value <= 127) {
                        core.require(input <= 127, { .stdout = ""; .stderr = "lower"; .code = 76; .files = []; });
                    } else {
                        core.require(second_value >= 128, { .stdout = ""; .stderr = "upper"; .code = 77; .files = []; });
                        core.require(input >= 128, { .stdout = ""; .stderr = "entry"; .code = 78; .files = []; });
                    };
                    core.require(first_value <= 255, { .stdout = ""; .stderr = "joined"; .code = 79; .files = []; });
                };
            %%end"#;
            let pass_through = r#"%%start
                second = namespace package "src/right.w";
                u8(u8) compose = fn(input) { u8 forwarded = second.shift(input); forwarded };
                proof composition for compose(input) -> (out) ensures (out == core.old(input)) {}
            %%end"#;
            let exact_alias = r#"%%start
                u8(u8) shift = fn(input) { input };
                proof shifted for shift(input) -> (out) ensures (out == core.old(input)) {}
            %%end"#;
            let covered = run(symbolic, pass_through, increment, exact_alias, package).unwrap();
            assert!(covered.active && covered.directives.is_empty() && covered.symbolic_diagnostic.is_none());
            let false_entry = symbolic.replace("core.require(input >= 128", "core.require(input >= 129");
            let report = run(&false_entry, pass_through, increment, exact_alias, package).unwrap();
            let [failure] = report.directives.as_slice() else { panic!("only the reachable altered entry obligation"); };
            assert_eq!(failure.code(), &BigInt::from(78));
            assert_eq!(failure.source, app);
            assert_eq!(&false_entry[failure.condition.start as usize..failure.condition.end as usize], "input >= 129");
            let at_boundary = BigInt::from(128);
            for axis in 0..3 {
                assert!(failure.witness.intervals_at(0, axis).unwrap().eq([(&at_boundary, &at_boundary)]));
            }
            let without_symbolic_root = run(&false_entry, pass_through, increment, exact_alias, ScalarCheckerScope::MainFlowOnly).unwrap();
            assert!(!without_symbolic_root.active && without_symbolic_root.directives.is_empty());
            // A second symbolic axis must survive qualification and must not
            // be mistaken for one of the imported result aliases.
            let pair = r#"%%start
                joined = namespace package "src/hub.w";
                next = namespace package "src/right.w";
                unit(u8,u8) check = fn(lower,upper) {
                    u8 first_value = joined.compose(lower);
                    u8 second_value = next.shift(upper);
                    if (first_value <= 127 && upper >= 128) {
                        core.require(lower <= 127,
                            { .stdout = ""; .stderr = "lower"; .code = 82; .files = []; });
                        core.require(second_value >= 128,
                            { .stdout = ""; .stderr = "upper"; .code = 83; .files = []; });
                    };
                };
            %%end"#;
            let result = run(pair, pass_through, increment, exact_alias, package).unwrap();
            assert!(result.active && result.directives.is_empty() && result.symbolic_diagnostic.is_none());
            let bad_pair = pair.replace("second_value >= 128", "second_value >= 129");
            let result = run(&bad_pair, pass_through, increment, exact_alias, package).unwrap();
            let [failure] = result.directives.as_slice() else { panic!("one false pair obligation"); };
            assert_eq!(failure.code(), &BigInt::from(83));
            assert_eq!(failure.source, app);
            let at_boundary = BigInt::from(128);
            for axis in [1, 3] {
                assert!(failure.witness.intervals_at(0, axis).unwrap().eq([(&at_boundary, &at_boundary)]));
            }
            assert!(failure.witness.intervals_at(0, 0).unwrap()
                .all(|(_, upper)| upper < &at_boundary));
            // This is a symbolic product of full u128 domains, not a
            // finite-enumeration fast path for the smaller u8 example.
            let wide_pair = pair.replace("u8", "u128");
            let wide_wrapper = pass_through.replace("u8", "u128");
            let wide_provider = exact_alias.replace("u8", "u128");
            let result = run(&wide_pair, &wide_wrapper, increment, &wide_provider, package).unwrap();
            assert!(result.active && result.directives.is_empty() && result.symbolic_diagnostic.is_none());
            let wide_bad = wide_pair.replace("second_value >= 128", "second_value >= 129");
            let result = run(&wide_bad, &wide_wrapper, increment, &wide_provider, package).unwrap();
            let [failure] = result.directives.as_slice() else { panic!("one wide symbolic failure"); };
            assert_eq!(failure.code(), &BigInt::from(83));
            for axis in [1, 3] {
                assert!(failure.witness.intervals_at(0, axis).unwrap().eq([(&at_boundary, &at_boundary)]));
            }
            // A single authored directive can refer to distinct inputs
            // and imported results through short-circuiting Boolean structure.
            let both = pair.replace(
                "core.require(lower <= 127,",
                "core.require(lower <= 127 && second_value >= 128,")
                .replace("core.require(second_value >= 128,", "core.require(upper >= 128,");
            let result = run(&both, pass_through, increment, exact_alias, package).unwrap();
            assert!(result.active && result.directives.is_empty() && result.symbolic_diagnostic.is_none());
            let bad_both = both.replace("second_value >= 128", "second_value >= 129");
            let result = run(&bad_both, pass_through, increment, exact_alias, package).unwrap();
            let [failure] = result.directives.as_slice() else { panic!("only the joint requirement is refuted"); };
            assert_eq!(failure.code(), &BigInt::from(82));
            assert_eq!(&bad_both[failure.condition.start as usize..failure.condition.end as usize],
                "lower <= 127 && second_value >= 129");
            for axis in [1, 3] {
                assert!(failure.witness.intervals_at(0, axis).unwrap().eq([(&at_boundary, &at_boundary)]));
            }
            // A symbolic categorical input gates the same proof. A refutation
            // must name the one reachable tag as well as the integer boundary.
            let tagged = pair.replace("unit(u8,u8) check = fn(lower,upper)", "unit(bool,u8,u8) check = fn(flag,lower,upper)")
                .replace("if (first_value <= 127", "if (flag && first_value <= 127");
            let result = run(&tagged, pass_through, increment, exact_alias, package).unwrap();
            assert!(result.active && result.directives.is_empty() && result.symbolic_diagnostic.is_none());
            let bad_tagged = tagged.replace("second_value >= 128", "second_value >= 129");
            let result = run(&bad_tagged, pass_through, increment, exact_alias, package).unwrap();
            let [failure] = result.directives.as_slice() else { panic!("the exact Boolean tag and boundary must refute"); };
            assert_eq!(failure.code(), &BigInt::from(83));
            let one = BigInt::from(1);
            assert!(failure.witness.intervals_at(0, 0).unwrap().eq([(&one, &one)]));
            for axis in [2, 4] {
                assert!(failure.witness.intervals_at(0, axis).unwrap().eq([(&at_boundary, &at_boundary)]));
            }
            // Two disjoint admitted ranges must not become their convex hull.
            // The failure is on the first point of the second range, not in
            // the gap, and the same qualified return preserves that identity.
            let split_range = r#"%%start
                joined = namespace package "src/hub.w";
                next = namespace package "src/right.w";
                unit(u8) check = fn(input) {
                    u8 first_value = joined.compose(input);
                    u8 second_value = next.shift(first_value);
                    if (input <= 42 || input >= 250) {
                        core.require(second_value <= 42 || second_value >= 250,
                            { .stdout = ""; .stderr = "two lanes"; .code = 84; .files = []; });
                    };
                };
            %%end"#;
            let result = run(split_range, pass_through, increment, exact_alias, package).unwrap();
            assert!(result.active && result.directives.is_empty() && result.symbolic_diagnostic.is_none());
            let bad_split = split_range.replace("second_value >= 250", "second_value >= 251");
            let result = run(&bad_split, pass_through, increment, exact_alias, package).unwrap();
            let [failure] = result.directives.as_slice() else { panic!("only one disjoint-range failure"); };
            assert_eq!(failure.code(), &BigInt::from(84));
            assert_eq!(failure.source, app);
            let edge = BigInt::from(250);
            for axis in 0..3 {
                assert!(failure.witness.intervals_at(0, axis).unwrap().eq([(&edge, &edge)]));
            }
            // Both reflected calls are checked across the full u8 domain.
            // The first summary has slope -1; composing a second reflection
            // must restore the exact entry axis, not just the same range.
            let affine = symbolic.replace("first_value == input && second_value <= 127",
                "first_value >= input && second_value == input");
            let reflected_wrapper = pass_through.replace("out == core.old(input)", "out == 255 - core.old(input)");
            let reflected_leaf = exact_alias.replace("fn(input) { input }", "fn(input) { u8 reflected = 255 - input; reflected }")
                .replace("out == core.old(input)", "out == 255 - core.old(input)");
            let checked = run(&affine, &reflected_wrapper, increment, &reflected_leaf, package).unwrap();
            assert!(checked.active && checked.directives.is_empty() && checked.symbolic_diagnostic.is_none());
            let wrong_affine_join = affine.replace("core.require(input >= 128", "core.require(input >= 129");
            let outcome = run(&wrong_affine_join, &reflected_wrapper, increment, &reflected_leaf, package).unwrap();
            let [failure] = outcome.directives.as_slice() else { panic!("one applicable affine lane refutes the authored check"); };
            assert_eq!(failure.code(), &BigInt::from(78));
            assert_eq!(failure.source, app);
            assert_eq!(&wrong_affine_join[failure.condition.start as usize..failure.condition.end as usize], "input >= 129");
            for (axis, bound) in [128, 127, 128].into_iter().enumerate() {
                let exact = BigInt::from(bound);
                assert!(failure.witness.intervals_at(0, axis).unwrap().eq([(&exact, &exact)]));
            }
            let refuted_affine_leaf = reflected_leaf.replace("out == 255 - core.old(input)", "out == core.old(input)");
            let withheld = run(&affine, &reflected_wrapper, increment, &refuted_affine_leaf, package).unwrap();
            assert!(withheld.directives.is_empty());
            assert_eq!(withheld.symbolic_diagnostic.unwrap().proof.source, right);
            let wrong_coverage = reflected_leaf.replace("ensures", "where (input <= 254) ensures");
            assert!(matches!(run(&affine, &reflected_wrapper, increment, &wrong_coverage, package),
                Err(ScalarOrderedCheckerOutcome::Unsupported)));
            let dormant_affine = run(&wrong_affine_join, &reflected_wrapper, increment, &reflected_leaf,
                ScalarCheckerScope::MainFlowOnly).unwrap();
            assert!(!dormant_affine.active && dormant_affine.directives.is_empty());
            let narrowed_caller = r#"%%start
                joined = namespace package "src/hub.w";
                next = namespace package "src/right.w";
                unit(u8) check = fn(input) {
                    u8 first_value = joined.compose(input);
                    u8 second_value = next.shift(first_value);
                    if (first_value <= 127) {
                        core.narrow(second_value >= 64, { .stdout = ""; .stderr = "narrowed"; .code = 82; .files = []; });
                        core.require(input >= 64, { .stdout = ""; .stderr = "correlation"; .code = 83; .files = []; });
                    };
                    core.require(first_value >= 64, { .stdout = ""; .stderr = "after"; .code = 84; .files = []; });
                };
            %%end"#;
            let narrowed = run(narrowed_caller, pass_through, increment, exact_alias, package).unwrap();
            assert!(narrowed.active && narrowed.directives.is_empty() && narrowed.symbolic_diagnostic.is_none());
            let removed_constraint = narrowed_caller.replace("core.narrow(second_value >= 64", "core.narrow(second_value >= 63");
            let report = run(&removed_constraint, pass_through, increment, exact_alias, package).unwrap();
            let [first, second] = report.directives.as_slice() else { panic!("selected arm then joined obligation"); };
            for (failure, code, condition) in [(first, 83, "input >= 64"), (second, 84, "first_value >= 64")] {
                assert_eq!(failure.code(), &BigInt::from(code));
                assert_eq!(failure.source, app);
                assert_eq!(&removed_constraint[failure.condition.start as usize..failure.condition.end as usize], condition);
                let edge = BigInt::from(63);
                for axis in 0..3 {
                    assert!(failure.witness.intervals_at(0, axis).unwrap().eq([(&edge, &edge)]));
                }
            }
            let fatal_narrow = narrowed_caller.replace("core.narrow(second_value >= 64", "core.narrow(second_value >= 128");
            let report = run(&fatal_narrow, pass_through, increment, exact_alias, package).unwrap();
            let [failed] = report.directives.as_slice() else { panic!("only selected contradictory narrowing reports"); };
            assert_eq!(failed.operation, ScalarCheckerOperation::Narrow);
            assert_eq!(failed.code(), &BigInt::from(82));
            assert_eq!(&fatal_narrow[failed.condition.start as usize..failed.condition.end as usize], "second_value >= 128");
            let dormant = run(&fatal_narrow, pass_through, increment, exact_alias, ScalarCheckerScope::MainFlowOnly).unwrap();
            assert!(!dormant.active && dormant.directives.is_empty());
            let branched_provider = pass_through.replace("second.shift(input); forwarded",
                "second.shift(input); if (input <= 127) { forwarded } else { input }");
            let passed = run(symbolic, &branched_provider, increment, exact_alias, package).unwrap();
            assert!(passed.active && passed.directives.is_empty() && passed.symbolic_diagnostic.is_none());
            let report = run(&false_entry, &branched_provider, increment, exact_alias, package).unwrap();
            let [failure] = report.directives.as_slice() else { panic!("qualified branch summary reaches the original caller"); };
            assert_eq!(failure.code(), &BigInt::from(78));
            let non_identity_leaf = exact_alias.replace("fn(input) { input }",
                "fn(input) { u8 reflected = 255 - input; reflected }")
                .replace("out == core.old(input)", "out == 255 - core.old(input)");
            let invalidated = run(symbolic, &branched_provider, increment, &non_identity_leaf, package).unwrap();
            assert!(invalidated.directives.is_empty());
            let failure = invalidated.symbolic_diagnostic.unwrap();
            assert_eq!(failure.proof.source, hub);
            assert_eq!(failure.returned, BigInt::from(255u8));
            let zero = BigInt::default();
            assert!(failure.witness.intervals_at(0, 0).unwrap().eq([(&zero, &zero)]));
            let narrower_provider = exact_alias.replace("ensures", "where (input <= 127) ensures");
            assert!(matches!(run(symbolic, &branched_provider, increment, &narrower_provider, package),
                Err(ScalarOrderedCheckerOutcome::Unsupported)));
            let enum_source = r#"%%start
                joined = namespace package "src/hub.w";
                next = namespace package "src/right.w";
                enum copy Region { left(u16, u8); right(u8, u16); }
                unit(u8) check = fn(input) {
                    u8 first_value = joined.compose(input);
                    u8 second_value = next.shift(first_value);
                    u8 chosen = match (if (first_value <= 127) { Region.left(4097, second_value) } else { Region.right(200, 8193) }) {
                        right(wide, decoy) { wide }
                        left(decoy, wide) { wide }
                    };
                    if (input <= 127) {
                        core.require(chosen <= 127, { .stdout = ""; .stderr = "copied"; .code = 80; .files = []; });
                    } else {
                        core.require(chosen == 200, { .stdout = ""; .stderr = "other tag"; .code = 81; .files = []; });
                    };
                };
            %%end"#;
            let matched = run(enum_source, pass_through, increment, exact_alias, package).unwrap();
            assert!(matched.active && matched.directives.is_empty() && matched.symbolic_diagnostic.is_none());
            let bad_enum = enum_source.replace("core.require(chosen <= 127", "core.require(chosen <= 126");
            let report = run(&bad_enum, pass_through, increment, exact_alias, package).unwrap();
            let [failure] = report.directives.as_slice() else { panic!("one match payload counterexample"); };
            assert_eq!(failure.code(), &BigInt::from(80));
            assert_eq!(failure.source, app);
            assert_eq!(&bad_enum[failure.condition.start as usize..failure.condition.end as usize], "chosen <= 126");
            for axis in 0..4 {
                let edge = BigInt::from(127);
                assert!(failure.witness.intervals_at(0, axis).unwrap().eq([(&edge, &edge)]));
            }
            let unchecked = enum_source.replace("left(decoy, wide) { wide }", "left(decoy, wide) { wide + 1 }");
            assert!(run(&unchecked, pass_through, increment, exact_alias, package).is_err());
            let dormant_branch = run(&wrong_branch_and_join, &mixed, increment, &wide, ScalarCheckerScope::MainFlowOnly).unwrap();
            assert!(!dormant_branch.active && dormant_branch.directives.is_empty());
            let guarded = wide.replace("input <= 8", "input >= 3 && input <= 8");
            assert!(matches!(run(ordered, &mixed, increment, &guarded, package), Err(ScalarOrderedCheckerOutcome::Unsupported)));
            let provider_failure = wide.replace("core.old(input) + 1", "core.old(input) + 2");
            let provider_report = run(ordered, &mixed, increment, &provider_failure, package).unwrap();
            assert!(provider_report.directives.is_empty());
            assert_eq!(provider_report.symbolic_diagnostic.unwrap().proof.source, right);
            // This later provider has a real typed theorem but no applicable
            // entry and therefore no current summary. Demand must not let
            // that absence mask the earlier provider's owned diagnostic.
            let later_unavailable = wide.replace("%%end", r#"
                u8(u8) unavailable = fn(input) { u8 next = input + 1; next };
                proof unavailable_goal for unavailable(input) -> (out)
                    where (input >= 5 && input <= 4) ensures (out == core.old(input) + 1) {}
            %%end"#);
            let with_unavailable = ordered.replace("next.shift(first_value)", "next.unavailable(first_value)");
            assert!(matches!(run(&with_unavailable, &mixed, increment, &later_unavailable, package),
                Err(ScalarOrderedCheckerOutcome::Unsupported)));
            let early_refuted = mixed.replace("core.old(input) + 2", "core.old(input) + 3");
            let prioritized = run(&with_unavailable, &early_refuted, increment, &later_unavailable, package).unwrap();
            assert!(prioritized.directives.is_empty() && prioritized.additional_symbolic_diagnostics.is_empty());
            let diagnosis = prioritized.symbolic_diagnostic.unwrap();
            assert_eq!(diagnosis.proof.source, hub);
            assert!(early_refuted[diagnosis.proof.range.start as usize..diagnosis.proof.range.end as usize]
                .contains("proof composition"));
            let mixed_pass = run(main, &mixed, increment, &wide, package).unwrap();
            assert!(mixed_pass.active && mixed_pass.directives.is_empty() && mixed_pass.symbolic_diagnostic.is_none());
            let mixed_failure = run(&bad, &mixed, increment, &wide, package).unwrap();
            let [failure] = mixed_failure.directives.as_slice() else { panic!("mixed original requirement"); };
            assert_eq!(failure.code(), &BigInt::from(68));
            assert!(failure.witness.intervals_at(0, 0).unwrap().eq([(&nine, &nine)]));
            let wrong_local = mixed.replace("core.old(input) + 1", "core.old(input) + 3");
            let failed = run(main, &wrong_local, increment, &wide, package).unwrap();
            let exact = failed.symbolic_diagnostic.unwrap();
            assert_eq!(exact.proof.source, hub);
            assert!(wrong_local[exact.proof.range.start as usize..exact.proof.range.end as usize].contains("proof near_goal"));
            assert!(failed.additional_symbolic_diagnostics.is_empty() && failed.directives.is_empty());
            let narrow_local = mixed.replace("nearby(input) -> (out) where (input <= 7)", "nearby(input) -> (out) where (input <= 6)");
            assert!(matches!(run(main, &narrow_local, increment, &wide, package), Err(ScalarOrderedCheckerOutcome::Unsupported)));
            let dormant = run(&not_identity, &wrong, increment, decrement, ScalarCheckerScope::MainFlowOnly).unwrap();
            assert!(!dormant.active && dormant.directives.is_empty() && dormant.symbolic_diagnostic.is_none());
        }
    }

    #[test]
    fn qualified_symbolic_boolean_result_retains_argument_tags_and_full_integer_domains() {
        let app = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "main".into());
        let main = r#"%%start
            provider = namespace package "src/gate.w";
            bool(bool,u128) selected = fn(flag, value) {
                bool admitted = provider.gate(flag, value);
                admitted
            };
            proof high for selected(flag, value) -> (out)
                where (flag && value >= 128) ensures (out) {}
            proof low for selected(flag, value) -> (out)
                where (flag && value < 128) ensures (!out) {}
            proof disabled for selected(flag, value) -> (out)
                where (!flag) ensures (!out) {}
        %%end"#;
        let library = r#"%%start
            bool(bool,u128) gate = fn(flag, value) {
                if (flag && value >= 128) { true } else { false }
            };
        %%end"#;
        for (target_layout, package_name) in [
            (ScalarTargetLayout::NATIVE64, "package"), (ScalarTargetLayout::WASM32, "package"),
            (ScalarTargetLayout::NATIVE64, "library"), (ScalarTargetLayout::WASM32, "library"),
        ] {
            let owner = SourceIdentity::new("project".into(), package_name.into(), "src/gate.w".into(), "gate".into());
            let main = main.replace("namespace package", &format!("namespace {package_name}"));
            let run = |main: &str, scope| {
                let parse = |source: &SourceIdentity, text: &str| {
                    crate::parse_proof_source(source.clone(), text.to_owned(), &[]).ok().unwrap().1
                };
                let edge = ScalarNamespaceBinding {
                    binding: "provider".into(), target: owner.clone(), span: ByteSpan::new(0, 0),
                };
                check_loaded_scalar_ordered_local_proof_contexts(Vec::new(), [
                    (parse(&app, main), vec![edge]), (parse(&owner, library), Vec::new()),
                ], vec![app.clone(), owner.clone()], ScalarPreparationInputs { target_layout }, scope, Vec::new())
            };
            let package = ScalarCheckerScope::CurrentPackage;
            let verified = run(&main, package).unwrap();
            assert!(verified.active && verified.directives.is_empty() && verified.symbolic_diagnostic.is_none());
            let wrong = main.replace("value >= 128) ensures (out)", "value >= 127) ensures (out)");
            let rejected = run(&wrong, package).unwrap();
            assert!(rejected.directives.is_empty() && rejected.additional_symbolic_diagnostics.is_empty());
            let failure = rejected.symbolic_diagnostic.unwrap();
            assert_eq!(failure.proof.source, app);
            assert_eq!(failure.returned, BigInt::from(0));
            for (axis, expected) in [1, 127].into_iter().enumerate() {
                let point = BigInt::from(expected);
                assert!(failure.witness.intervals_at(0, axis).unwrap().eq([(&point, &point)]));
            }
            let dormant = run(&wrong, ScalarCheckerScope::MainFlowOnly).unwrap();
            assert!(!dormant.active && dormant.directives.is_empty() && dormant.symbolic_diagnostic.is_none());
        }
    }

    #[test]
    fn qualified_symbolic_integer_selection_preserves_correlated_entry_axes() {
        let app = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "main".into());
        let owner = SourceIdentity::new("project".into(), "package".into(), "src/rank.w".into(), "rank".into());
        let main = r#"%%start
            provider = namespace package "src/rank.w";
            u128(u128,u128) minimum = fn(left, right) {
                u128 selected = provider.least(left, right);
                selected
            };
            proof below_left for minimum(left, right) -> (out) ensures (out <= core.old(left)) {}
            proof below_right for minimum(left, right) -> (out) ensures (out <= core.old(right)) {}
            proof separated for minimum(left, right) -> (out)
                where (left >= 128 && right == 127) ensures (out == core.old(right)) {}
        %%end"#;
        let library = r#"%%start
            u128(u128,u128) least = fn(left, right) {
                if (left < right) { left } else { right }
            };
        %%end"#;
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let run = |text: &str| {
                let parse = |source: &SourceIdentity, text: &str| {
                    crate::parse_proof_source(source.clone(), text.to_owned(), &[]).ok().unwrap().1
                };
                let edge = ScalarNamespaceBinding {
                    binding: "provider".into(), target: owner.clone(), span: ByteSpan::new(0, 0),
                };
                check_loaded_scalar_ordered_local_proof_contexts(Vec::new(), [
                    (parse(&app, text), vec![edge]), (parse(&owner, library), Vec::new()),
                ], vec![app.clone(), owner.clone()], ScalarPreparationInputs { target_layout },
                    ScalarCheckerScope::CurrentPackage, Vec::new())
            };
            let verified = run(main).unwrap();
            assert!(verified.active && verified.directives.is_empty() && verified.symbolic_diagnostic.is_none());
            let wrong = main.replace("right == 127) ensures (out == core.old(right))",
                "right == 127) ensures (out == core.old(left))");
            let rejected = run(&wrong).unwrap();
            assert!(rejected.directives.is_empty() && rejected.additional_symbolic_diagnostics.is_empty());
            let failure = rejected.symbolic_diagnostic.unwrap();
            assert_eq!(failure.proof.source, app);
            assert_eq!(failure.returned, BigInt::from(127));
            let lower = BigInt::from(128);
            let right = BigInt::from(127);
            assert!(failure.witness.intervals_at(0, 0).unwrap().all(|(min, _)| min >= &lower));
            assert!(failure.witness.intervals_at(0, 1).unwrap().eq([(&right, &right)]));
        }
    }

    #[test]
    fn qualified_entry_dependent_summary_preserves_the_admitted_input_axis() {
        let app = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "main".into());
        let owner = SourceIdentity::new("project".into(), "package".into(), "src/lib.w".into(), "lib".into());
        let main = r#"%%start
            provider = namespace package "src/lib.w";
            u8(u8) bounded = fn(input) { u8 actual = provider.advance(input); actual };
            proof output_range for bounded(input) -> (out) where (input <= 7) ensures (out <= 8) {}
            unit() lower = fn() {
                u8 seen = provider.advance(2);
                core.require(seen == 3, { .stdout = ""; .stderr = "lower actual"; .code = 65; .files = []; });
            };
            unit() upper = fn() {
                u8 seen = provider.advance(7);
                core.require(seen == 8, { .stdout = ""; .stderr = "upper actual"; .code = 66; .files = []; });
            };
        %%end"#;
        let library = r#"%%start
            u8(u8) advance = fn(input) { u8 next = input + 1; next };
            proof increment for advance(input) -> (out) where (input <= 7) ensures (out == core.old(input) + 1) {}
        %%end"#;
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let run = |main: &str, library: &str, scope| {
                let parse = |id: &SourceIdentity, text: &str| {
                    crate::parse_proof_source(id.clone(), text.to_owned(), &[]).ok().unwrap().1
                };
                check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(),
                    [(parse(&app, main), vec![ScalarNamespaceBinding {
                        binding: "provider".into(), target: owner.clone(), span: ByteSpan::new(0, 0),
                    }]), (parse(&owner, library), Vec::new())],
                    vec![app.clone(), owner.clone()], ScalarPreparationInputs { target_layout }, scope, Vec::new(),
                )
            };
            let scope = ScalarCheckerScope::CurrentPackage;
            let valid = run(main, library, scope).unwrap();
            assert!(valid.active && valid.directives.is_empty() && valid.symbolic_diagnostic.is_none());
            let contrary = main.replace("out <= 8", "out <= 7");
            let failure = run(&contrary, library, scope).unwrap().symbolic_diagnostic.unwrap();
            assert_eq!(failure.proof.source, app);
            assert_eq!(failure.returned, BigInt::from(8));
            let seven = BigInt::from(7);
            assert!(failure.witness.intervals_at(0, 0).unwrap().eq([(&seven, &seven)]));
            let actual = main.replace("seen == 3", "seen == 4").replace("seen == 8","seen == 9");
            let failure = run(&actual, library, scope).unwrap();
            assert!(failure.symbolic_diagnostic.is_none());
            assert_eq!(failure.directives.len(), 2);
            for (record, (code, expected)) in failure.directives.iter().zip([(65, 3), (66, 8)]) {
                let expected = BigInt::from(expected);
                assert_eq!(record.code(), &BigInt::from(code));
                assert!(record.witness.intervals_at(0, 0).unwrap().eq([(&expected, &expected)]));
            }
            let bad_provider = library.replace("core.old(input) + 1", "core.old(input) + 2");
            let failure = run(&actual, &bad_provider, scope).unwrap();
            assert!(failure.directives.is_empty() && failure.additional_symbolic_diagnostics.is_empty());
            assert_eq!(failure.symbolic_diagnostic.unwrap().proof.source, owner);
            for unavailable in [
                library.replace("input <= 7", "input <= 6"),
                library.replace("input <= 7", "input <= 255"),
            ] {
                assert!(matches!(run(main, &unavailable, scope), Err(ScalarOrderedCheckerOutcome::Unsupported)));
            }
            let idle = run(&actual, &bad_provider, ScalarCheckerScope::MainFlowOnly).unwrap();
            assert!(!idle.active && idle.directives.is_empty() && idle.symbolic_diagnostic.is_none());
        }
    }

    #[test]
    fn qualified_dependency_diamond_reaches_ordinary_requirement() {
        let [app, hub, left, right, leaf] = ["main", "hub", "left", "right", "leaf"].map(|name| {
            SourceIdentity::new("project".into(), "package".into(), format!("src/{name}.w"), name.into())
        });
        let main = r#"%%start
            route = namespace package "src/hub.w";
            unit() ordinary = fn() {
                u8 observed = route.merge(2);
                core.require(observed == 7, { .stdout = ""; .stderr = "diamond result"; .code = 64; .files = []; });
            };
        %%end"#;
        let merge = r#"%%start
            first = namespace package "src/left.w";
            second = namespace package "src/right.w";
            u8(u8) merge = fn(input) {
                u8 before = first.relay(input);
                u8 after = second.relay(before);
                after
            };
            proof merge_result for merge(input) -> (out) where (input <= 3) ensures (out == 7) {}
        %%end"#;
        let relay = r#"%%start
            bottom = namespace package "src/leaf.w";
            u8(u8) relay = fn(input) { u8 returned = bottom.descend(input, 2, input, 4); returned };
            proof guarded for relay(input) -> (out) where (input <= 7) ensures (out == 7) {}
        %%end"#;
        let rank = r#"%%start
            u8(u8,u8,u8,u8) descend = fn(page, slot, n, quota) {
                if (n == 0) { 7 } else { descend(page, slot, n - 1, quota) }
            };
            proof induction for descend(page, slot, n, quota) -> (out)
                where (page <= 7 && slot <= 3 && n <= 7 && quota == 4)
                ensures (out == 7) decreases (n) {
                if (n == 0) { core.show(out == 7); }
                else { core.use(induction(page, slot, n - 1, quota)); }
            }
        %%end"#;
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let run = |main: &str, lhs: &str, rhs: &str, leaf_text: &str, scope| {
                let parse = |source: &SourceIdentity, text: &str| {
                    crate::parse_proof_source(source.clone(), text.to_owned(), &[]).ok().unwrap().1
                };
                let edge = |binding: &str, target: &SourceIdentity| ScalarNamespaceBinding {
                    binding: binding.to_owned(), target: target.clone(), span: ByteSpan::new(0, 0),
                };
                check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(),
                    [
                        (parse(&app, main), vec![edge("route", &hub)]),
                        (parse(&hub, merge), vec![edge("first", &left), edge("second", &right)]),
                        (parse(&left, lhs), vec![edge("bottom", &leaf)]),
                        (parse(&right, rhs), vec![edge("bottom", &leaf)]),
                        (parse(&leaf, leaf_text), Vec::new()),
                    ],
                    // Consumer roots deliberately precede suppliers, while
                    // sibling diagnostic order is opposite to use order.
                    vec![app.clone(), hub.clone(), right.clone(), left.clone(), leaf.clone()],
                    ScalarPreparationInputs { target_layout }, scope, Vec::new(),
                )
            };
            let scope = ScalarCheckerScope::CurrentPackage;
            let receipt = run(main, relay, relay, rank, scope).unwrap();
            assert!(receipt.active && receipt.directives.is_empty() && receipt.symbolic_diagnostic.is_none());
            let contrary = main.replace("observed == 7", "observed == 8");
            let failure = run(&contrary, relay, relay, rank, scope).unwrap();
            assert_eq!(failure.directives.len(), 1);
            assert_eq!(failure.directives[0].code(), &BigInt::from(64));
            let seven = BigInt::from(7);
            assert!(failure.directives[0].witness.intervals_at(0, 0).unwrap().eq([(&seven, &seven)]));
            assert!(failure.symbolic_diagnostic.is_none());
            let refuted = relay.replace("ensures (out == 7)", "ensures (out == 8)");
            let failure = run(&contrary, &refuted, &refuted, rank, scope).unwrap();
            assert!(failure.directives.is_empty());
            assert_eq!(failure.symbolic_diagnostic.unwrap().proof.source, right);
            assert_eq!(failure.additional_symbolic_diagnostics.len(), 1);
            assert_eq!(failure.additional_symbolic_diagnostics[0].proof.source, left);
            let uncovered = relay.replace("input <= 7", "input <= 6");
            assert!(matches!(run(main, relay, &uncovered, rank, scope), Err(ScalarOrderedCheckerOutcome::Unsupported)));
            let idle = run(&contrary, &refuted, &refuted, rank, ScalarCheckerScope::MainFlowOnly).unwrap();
            assert!(!idle.active && idle.directives.is_empty() && idle.symbolic_diagnostic.is_none());

            let closed = r#"%%start
                u8(u8) fixed = fn(input) { if (input <= 7) { 7 } else { 9 } };
                proof bounded for fixed(input) -> (out) where (input <= 7) ensures (out == 7) {}
            %%end"#;
            let forwards = relay.replace("descend(input, 2, input, 4)", "fixed(input)");
            let ordinary = run(main, &forwards, &forwards, closed, scope).unwrap();
            assert!(ordinary.active && ordinary.directives.is_empty() && ordinary.symbolic_diagnostic.is_none());
            let failure = run(&contrary, &forwards, &forwards, closed, scope).unwrap();
            assert_eq!(failure.directives.len(), 1);
            assert_eq!(failure.directives[0].code(), &BigInt::from(64));
            assert!(failure.directives[0].witness.intervals_at(0, 0).unwrap().eq([(&seven, &seven)]));
            assert!(failure.symbolic_diagnostic.is_none());
            let false_forward = forwards.replace("ensures (out == 7)", "ensures (out == 8)");
            let siblings = run(&contrary, &false_forward, &false_forward, closed, scope).unwrap();
            assert!(siblings.directives.is_empty());
            assert_eq!(siblings.symbolic_diagnostic.unwrap().proof.source, right);
            assert_eq!(siblings.additional_symbolic_diagnostics.len(), 1);
            assert_eq!(siblings.additional_symbolic_diagnostics[0].proof.source, left);
            let false_leaf = closed.replace("ensures (out == 7)", "ensures (out == 8)");
            let failed = run(&contrary, &forwards, &forwards, &false_leaf, scope).unwrap();
            assert!(failed.directives.is_empty() && failed.additional_symbolic_diagnostics.is_empty());
            let leaf_failure = failed.symbolic_diagnostic.unwrap();
            assert_eq!(leaf_failure.proof.source, leaf);
            assert_eq!(leaf_failure.returned, seven);
            let narrowed_leaf = closed.replace("where (input <= 7)", "where (input <= 6)");
            assert!(matches!(run(main, &forwards, &forwards, &narrowed_leaf, scope), Err(ScalarOrderedCheckerOutcome::Unsupported)));
            let dormant = run(&contrary, &forwards, &forwards, &false_leaf, ScalarCheckerScope::MainFlowOnly).unwrap();
            assert!(!dormant.active && dormant.directives.is_empty() && dormant.symbolic_diagnostic.is_none());
        }
    }

    #[test]
    fn replacing_one_qualified_ancestor_invalidates_the_transitive_lineage() {
        let identities = ["a", "b", "c", "other", "d", "e"].map(|name| {
            SourceIdentity::new("project".into(), "package".into(), format!("src/{name}.w"), name.into())
        });
        let declarations = identities.iter().map(|source| {
            let parsed = crate::parse_source(source.clone(), "%%start u8() fixed = fn { 7 }; u8() merged = fn { 7 }; %%end".to_owned(), &[]);
            (crate::derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())
        }).collect::<Vec<_>>();
        let layout = ScalarTargetLayout::NATIVE64;
        let prepared = prepare_checker_project(declarations, identities.to_vec(), ScalarPreparationInputs { target_layout: layout }).unwrap();
        let (project, calls) = prepared.parts();
        let keys = project.modules.iter().map(|module| [0, 1].map(|item| {
            let ScalarItem::Function(function) = &module.items[item] else { panic!("prepared fixed callable"); };
            ResolvedCallTarget::ModuleCallable {
                source: module.source.clone(), declaration_span: function.name_span,
                concrete: ConcreteCallSelection::Declaration,
            }
        })).collect::<Vec<_>>();
        let value = BigInt::from(7);
        let make_at = |module: usize, item: usize| VerifiedSymbolicSummary {
            target: (module, item), canonical_target: &keys[module][item], layout,
            body: calls.function_body(module, item, None).unwrap(),
            result: VerifiedSymbolicResult::Constant { bound: &value, shared: std::cell::OnceCell::new() },
            guards: if module == 0 || module == 3 { VerifiedSymbolicGuards::Bare(None) }
                else { VerifiedSymbolicGuards::Derived(Vec::new()) },
        };
        let make = |module| make_at(module, 0);
        let mut index = SymbolicSummaryIndex::default();
        index.insert(make(0));
        index.insert(make(3));
        index.insert_linked(make(1), (0, 0), true).unwrap();
        index.insert_linked(make(2), (0, 0), true).unwrap();
        index.insert_dependency_links(make(4), [(1, 0), (2, 0)], true).unwrap();
        assert_eq!(index.dependents.get(&(0, 0)).unwrap().as_slice(), &[(1, 0), (2, 0)]);
        assert_eq!(index.dependents.get(&(1, 0)).unwrap().as_slice(), &[(4, 0)]);
        assert_eq!(index.dependents.get(&(2, 0)).unwrap().as_slice(), &[(4, 0)]);
        index.insert_linked(make(5), (4, 0), true).unwrap();
        index.insert(make(1));
        assert!(index.lookup((0, 0)).is_some() && index.lookup((2, 0)).is_some());
        assert!(index.lookup((4, 0)).is_none() && index.lookup((5, 0)).is_none());
        index.insert(make(4));
        index.insert(make(0));
        assert!(index.lookup((2, 0)).is_none());
        assert!(index.lookup((4, 0)).is_some() && index.lookup_unique((4, 0)).is_none());
        assert!(index.lookup((5, 0)).is_none() && index.lookup((3, 0)).is_some());
        assert!(index.insert_linked(make(1), (0, 0), true).is_none());
        let mut mixed = SymbolicSummaryIndex::default();
        mixed.insert(make(0));
        mixed.insert(make(4));
        mixed.insert_ordered_dependency_links(make_at(4, 1), [((4, 0), false), ((0, 0), true)]).unwrap();
        mixed.insert_linked(make(5), (4, 1), true).unwrap();
        assert!(mixed.lookup_unique((5, 0)).is_some());
        mixed.insert(make(4));
        assert!(mixed.lookup_unique((4, 0)).is_none());
        assert!(mixed.lookup_unique((4, 1)).is_none() && mixed.lookup_unique((5, 0)).is_none());
        assert!(mixed.lookup_unique((0, 0)).is_some());

    }

    #[test]
    fn qualified_provider_demand_preserves_original_root_and_guard() {
        let app = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "app".into());
        let mid = SourceIdentity::new("project".into(), "package".into(), "src/relay.w".into(), "relay".into());
        let lib = SourceIdentity::new("project".into(), "package".into(), "src/lib.w".into(), "lib".into());
        let main = r#"%%start
            bridge = namespace package "src/relay.w";
            u8(u8) client = fn(input) { u8 observed = bridge.relay(input); observed };
            u8(u8) second = fn(input) { u8 observed = bridge.relay(input); observed };
            proof first_client for client(input) -> (out) where (input <= 2) ensures (out == 7) {}
            proof later_client for second(input) -> (out) where (input <= 1) ensures (out == 7) {}
        %%end"#;
        let relay = r#"%%start
            leaf = namespace package "src/lib.w";
            u8(u8) relay = fn(input) { u8 forwarded = leaf.descend(input, 2, input, 4); forwarded };
            proof exported for relay(input) -> (out) where (input <= 3) ensures (out == 7) {}
        %%end"#;
        let library = r#"%%start
            u8(u8,u8,u8,u8) descend = fn(page, slot, left, quota) {
                if (left == 0) { 7 } else { descend(page, slot, left - 1, quota) }
            };
            proof rank for descend(page, slot, left, quota) -> (out)
                where (page <= 3 && slot <= 3 && left <= 3 && quota == 4)
                ensures (out == 7) decreases (left) {
                if (left == 0) { core.show(out == 7); }
                else { core.use(rank(page, slot, left - 1, quota)); }
            }
        %%end"#;
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let run = |main: &str, relay: &str, library: &str, scope| {
                let parse = |identity: &SourceIdentity, code: &str| crate::parse_proof_source(identity.clone(), code.to_owned(), &[])
                    .ok().unwrap().1;
                let import = |binding: &str, target: &SourceIdentity| ScalarNamespaceBinding {
                    binding: binding.to_owned(), target: target.clone(), span: ByteSpan::new(0, 0),
                };
                check_loaded_scalar_ordered_local_proof_contexts(Vec::new(), [
                    (parse(&app, main), vec![import("bridge", &mid)]),
                    (parse(&mid, relay), vec![import("leaf", &lib)]),
                    (parse(&lib, library), Vec::new()),
                ], vec![app.clone(), mid.clone(), lib.clone()], ScalarPreparationInputs { target_layout }, scope, Vec::new())
            };
            let package = ScalarCheckerScope::CurrentPackage;
            let run_chain = |count: usize, falsify_last: bool, ranked_library: &str| {
                let mut owners = vec![mid.clone()];
                owners.extend((1..count).map(|index| {
                    SourceIdentity::new("project".into(), "package".into(), format!("src/relay{index}.w"), index.to_string())
                }));
                let parser = |source: &SourceIdentity, text: &str| {
                    crate::parse_proof_source(source.clone(), text.to_owned(), &[]).ok().unwrap().1
                };
                let edge = |binding: &str, target: &SourceIdentity| ScalarNamespaceBinding {
                    binding: binding.to_owned(), target: target.clone(), span: ByteSpan::new(0, 0),
                };
                let mut catalogs = vec![(parser(&app, main), vec![edge("bridge", &mid)])];
                for (index, owner) in owners.iter().enumerate() {
                    let (text, child) = if let Some(next) = owners.get(index + 1) {
                        (relay.replace("src/lib.w", &format!("src/relay{}.w", index + 1))
                            .replace("leaf.descend(input, 2, input, 4)", "leaf.relay(input)"), next)
                    } else {
                        let text = if falsify_last { relay.replace("ensures (out == 7)", "ensures (out == 8)") }
                            else { relay.to_owned() };
                        (text, &lib)
                    };
                    catalogs.push((parser(owner, &text), vec![edge("leaf", child)]));
                }
                catalogs.push((parser(&lib, ranked_library), Vec::new()));
                let order = std::iter::once(app.clone()).chain(owners).chain(std::iter::once(lib.clone())).collect();
                check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), catalogs, order, ScalarPreparationInputs { target_layout }, package, Vec::new(),
                )
            };
            for count in [4, 5, 16] {
                let covered = run_chain(count, false, library).unwrap();
                assert!(covered.active && covered.symbolic_diagnostic.is_none() && covered.directives.is_empty());
            }
            let checked = run_chain(16, true, library).unwrap();
            let failure = checked.symbolic_diagnostic.unwrap();
            let last = SourceIdentity::new("project".into(),"package".into(),"src/relay15.w".into(),"15".into());
            assert_eq!(failure.proof.source,last);
            assert_eq!(failure.returned,7.into());
            assert!(checked.directives.is_empty() && checked.additional_symbolic_diagnostics.is_empty());
            let false_rank = library.replace("if (left == 0) { 7 }", "if (left == 0) { 8 }");
            let checked = run_chain(16, false, &false_rank).unwrap();
            let failure = checked.symbolic_diagnostic.unwrap();
            assert_eq!((&failure.proof.source,&failure.output.source),(&lib,&lib));
            assert_eq!(failure.returned,8.into());
            let zero = BigInt::from(0);
            assert!(failure.witness.intervals_at(0,2).unwrap().eq([(&zero,&zero)]));
            assert!(checked.directives.is_empty() && checked.additional_symbolic_diagnostics.is_empty());
            let covered = run(main, relay, library, package).unwrap();
            assert!(covered.active && covered.directives.is_empty() && covered.symbolic_diagnostic.is_none());
            // No theorem is authored for this Unit root. A real ordered
            // requirement observes the exact result of its qualified call.
            let add_ordinary = |expected, argument| main.replace("%%end", &format!(r#"
                unit() ordinary = fn() {{
                    u8 seen = bridge.relay({argument});
                    core.require(seen == {expected}, {{ .stdout = ""; .stderr = "ordinary call result"; .code = 63; .files = []; }});
                }};
            %%end"#));
            let yes = run(&add_ordinary(7, 2), relay, library, package).unwrap();
            assert!(yes.active && yes.directives.is_empty() && yes.symbolic_diagnostic.is_none());
            let no = run(&add_ordinary(8, 2), relay, library, package).unwrap();
            assert_eq!(no.directives.len(), 1);
            let requirement = &no.directives[0];
            assert_eq!(requirement.code(), &BigInt::from(63));
            let seven = BigInt::from(7);
            assert!(requirement.witness.intervals_at(0, 0).unwrap().eq([(&seven, &seven)]));
            assert!(no.symbolic_diagnostic.is_none());
            assert!(matches!(run(&add_ordinary(7, 4), relay, library, package), Err(ScalarOrderedCheckerOutcome::Unsupported)));
            let dormant = run(&add_ordinary(8, 2), relay, library, ScalarCheckerScope::MainFlowOnly).unwrap();
            assert!(!dormant.active && dormant.directives.is_empty() && dormant.symbolic_diagnostic.is_none());

            let bad_clients = main.replace("ensures (out == 7)", "ensures (out == 8)");
            let refuted = run(&bad_clients, relay, library, package).unwrap();
            let failures = refuted.symbolic_diagnostic.iter().chain(&refuted.additional_symbolic_diagnostics);
            assert!(failures.map(|failure| {
                assert_eq!(failure.returned, BigInt::from(7));
                assert_eq!(failure.proof.source, app);
                &bad_clients[failure.proof.range.start as usize..failure.proof.range.end as usize]
            }).zip(["proof first_client", "proof later_client"]).all(|(actual, expected)| actual.starts_with(expected)));
            assert_eq!(refuted.additional_symbolic_diagnostics.len(), 1);
            let bad_relay = relay.replace("ensures (out == 7)", "ensures (out == 8)");
            let blocked = run(&add_ordinary(8, 2), &bad_relay, library, package).unwrap();
            assert!(blocked.directives.is_empty() && blocked.additional_symbolic_diagnostics.is_empty());
            assert_eq!(blocked.symbolic_diagnostic.unwrap().proof.source, mid);
            let refuted = run(&bad_clients, &bad_relay, library, package).unwrap();
            assert!(refuted.active && refuted.additional_symbolic_diagnostics.is_empty() && refuted.directives.is_empty());
            let failure = refuted.symbolic_diagnostic.unwrap();
            assert_eq!(failure.proof.source, mid);
            assert_eq!(failure.returned, BigInt::from(7));
            let with_earlier_effect = bad_clients.replace("%%end", r#"
                core.require(false, { .stdout = ""; .stderr = "root output"; .code = 61; .files = []; });
            %%end"#);
            let ordered = run(&with_earlier_effect, &bad_relay, library, package).unwrap();
            assert_eq!(ordered.directives.len(), 1);
            assert_eq!(ordered.directives[0].code(), &BigInt::from(61));
            let provider = ordered.symbolic_diagnostic.unwrap();
            assert_eq!(provider.proof.source, mid);
            assert_eq!(provider.directive_position, 1);
            let idle = run(&bad_clients, &bad_relay, library, ScalarCheckerScope::MainFlowOnly).unwrap();
            assert!(!idle.active && idle.symbolic_diagnostic.is_none());
            for malformed in [
                relay.replace("where (input <= 3)", "where (input <= 4)"),
                relay.replace("input, 2, input, 4", "input, 2, input, 5"),
                relay.replace("forwarded };", "forwarded + 0 };"),
            ] {
                assert!(matches!(run(main, &malformed, library, package), Err(ScalarOrderedCheckerOutcome::Unsupported)));
            }
        }
    }
}
