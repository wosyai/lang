//! Join disjoint typed proof receivers above one ordered checker execution.
use super::*;

#[derive(Default)]
pub(super) struct ScalarDiagnostics {
    actual: Vec<MainFlowProofDiagnostic>,
    symbolic: Option<SymbolicProofDiagnostic>,
    additional: Vec<SymbolicProofDiagnostic>,
}

// These are the closed scalar catalog profiles. Do not merge a stronger
// initializer policy into them merely because an array plan also exists.
pub(super) trait ScalarCatalogEvidence: OrderedRunEvidence {
    fn into_diagnostics(self, symbolic: Self::SymbolicReport) -> ScalarDiagnostics;
}

impl ScalarCatalogEvidence for () {
    fn into_diagnostics(self, _: ()) -> ScalarDiagnostics { ScalarDiagnostics::default() }
}

impl ScalarCatalogEvidence for NamedOrderedEvidence<'_> {
    fn into_diagnostics(self, (symbolic, additional): Self::SymbolicReport) -> ScalarDiagnostics {
        ScalarDiagnostics { actual: self.observed.diagnostics, symbolic, additional }
    }
}

impl ScalarCatalogEvidence for RankedOrderedEvidence<'_, '_> {
    fn into_diagnostics(self, symbolic: Self::SymbolicReport) -> ScalarDiagnostics {
        ScalarDiagnostics { symbolic, ..ScalarDiagnostics::default() }
    }
}

impl ScalarCatalogEvidence for MixedOrderedEvidence<'_, '_> {
    fn into_diagnostics(self, (symbolic, additional): Self::SymbolicReport) -> ScalarDiagnostics {
        let actual = self.bare.map_or_else(Vec::new, |bare| bare.observed.diagnostics);
        ScalarDiagnostics { actual, symbolic, additional }
    }
}

struct WithArrays<'plan, 'proof, Scalar> {
    scalar: Scalar,
    array: array_quantifier::Evidence<'plan, 'proof>,
}

impl<Scalar: ScalarCatalogEvidence> ActualIntegerObserver for WithArrays<'_, '_, Scalar> {
    const ENABLED: bool = Scalar::ENABLED;
    const CONTEXTUAL: bool = Scalar::CONTEXTUAL;
    const FIXED_ARRAY_INITIALIZERS: bool = true;
    const AUTHORED_STARTUP_SCALARS: bool = Scalar::AUTHORED_STARTUP_SCALARS;

    fn observe(&mut self, target: PreparedCallable, arguments: &[&BigInt], value: &BigInt) {
        self.scalar.observe(target, arguments, value);
    }

    fn charge_named_exact_work(&mut self, cost: usize) -> Option<()> {
        self.scalar.charge_named_exact_work(cost)
    }

    fn named_exact_watch(&self, target: PreparedCallable) -> Option<NamedExactWatch> {
        self.scalar.named_exact_watch(target)
    }

    fn named_nested_scalar_route(&self, target: PreparedCallable) -> bool {
        self.scalar.named_nested_scalar_route(target)
    }

    fn enables_character_initializers(&self) -> bool {
        self.scalar.enables_character_initializers()
    }

    fn check_initializer_pair(
        &mut self, target: PreparedCallable, body: &FunctionCallSites, site: InitializerProofSite<'_>,
        parameters: &[ScalarType], arguments: &[&BigInt],
    ) -> Result<[BigInt; 2], ProjectCheck> {
        self.scalar.check_initializer_pair(target, body, site, parameters, arguments)
    }

    fn permits_named_pure_affine_return(&self, target: PreparedCallable, arguments: &[&BigInt]) -> bool {
        self.scalar.permits_named_pure_affine_return(target, arguments)
    }

    fn observe_initializer(
        &mut self, target: PreparedCallable, site: Option<InitializerProofSite<'_>>,
        parameters: &[ScalarType], arguments: &[&BigInt], value: &BigInt,
    ) {
        self.scalar.observe_initializer(target, site, parameters, arguments, value);
    }

    fn proved_recursive_return(
        &mut self, target: PreparedCallable, arguments: &[&BigInt], expected: &ScalarType,
    ) -> Option<BigInt> {
        self.scalar.proved_recursive_return(target, arguments, expected)
    }

    fn watches_fixed_array(&self, target: PreparedCallable) -> bool {
        self.array.watches_fixed_array(target)
    }

    fn observe_fixed_array_initializer(
        &mut self, target: PreparedCallable, body: &FunctionCallSites, arguments: &[&BigInt],
        call: wosy_syntax::SourceSpan, trace: Option<&failure_search::SharedStartupTrace>,
    ) -> Result<Vec<BigInt>, ProjectCheck> {
        self.array.observe_fixed_array_initializer(target, body, arguments, call, trace)
    }
}

struct SymbolicWithArrays<Scalar, Array> {
    scalar: Scalar,
    array: Array,
}

impl<Scalar: SymbolicRootProof, Array: SymbolicRootProof> SymbolicRootProof
    for SymbolicWithArrays<Scalar, Array>
{
    const ENABLED: bool = Scalar::ENABLED || Array::ENABLED;
    const INTEGER_RETURN_PARTITIONS: bool = Scalar::INTEGER_RETURN_PARTITIONS;
    const FIXED_ARRAY_RETURN: bool = Array::FIXED_ARRAY_RETURN;

    fn seed(&self, roots: &mut HashMap<usize, HashSet<usize>>, reached: &HashSet<PreparedCallable>) {
        self.scalar.seed(roots, reached);
        self.array.seed(roots, reached);
    }

    fn complete(&self) -> Result<(), ProjectCheck> {
        self.scalar.complete()?;
        self.array.complete()
    }

    fn watches_literal_leaf(&self, target: PreparedCallable) -> bool {
        self.scalar.watches_literal_leaf(target)
    }

    fn watches_result_pair(&self, target: PreparedCallable) -> bool {
        self.scalar.watches_result_pair(target)
    }

    fn try_collect(
        &mut self, target: PreparedCallable, body: &FunctionCallSites, function: &ScalarFunction,
        source: &SourceIdentity, effects: &mut OrderedFailures, runtime: SymbolicProofRuntime<'_>,
    ) -> Result<Option<bool>, ProjectCheck> {
        if matches!(body.boundary.results.as_slice(), [output] if matches!(output.ty, ScalarType::Array { .. })) {
            self.array.try_collect(target, body, function, source, effects, runtime)
        } else {
            self.scalar.try_collect(target, body, function, source, effects, runtime)
        }
    }
}

impl<'plan, 'proof, Scalar: ScalarCatalogEvidence> OrderedRunEvidence for WithArrays<'plan, 'proof, Scalar> {
    type Symbolic<'run> =
        SymbolicWithArrays<Scalar::Symbolic<'run>, <array_quantifier::Evidence<'plan, 'proof> as OrderedRunEvidence>::Symbolic<'run>>
        where Self: 'run;
    type SymbolicReport =
        (Scalar::SymbolicReport, <array_quantifier::Evidence<'plan, 'proof> as OrderedRunEvidence>::SymbolicReport);
    const HAS_NAMED_ROOT: bool = true;

    fn complete_startup(&self, reached: &HashSet<PreparedCallable>) -> Result<bool, ProjectCheck> {
        Ok(self.scalar.complete_startup(reached)? | self.array.complete_startup(reached)?)
    }

    fn symbolic(&self) -> Self::Symbolic<'_> {
        SymbolicWithArrays { scalar: self.scalar.symbolic(), array: self.array.symbolic() }
    }

    fn finish_symbolic<'run>(proof: Self::Symbolic<'run>) -> Self::SymbolicReport where Self: 'run {
        (Scalar::finish_symbolic(proof.scalar), array_quantifier::Evidence::finish_symbolic(proof.array))
    }
}

pub(super) fn run<Scalar: ScalarCatalogEvidence>(
    prepared: &PreparedProofModule, scope: ScalarCheckerScope, startup_count: usize,
    scalar: Scalar, arrays: Option<&array_quantifier::Cohort<'_>>,
) -> Result<MainFlowProofReceipt, ProjectCheck> {
    run_with_checkpoint(prepared, scope, startup_count, scalar, arrays, None)
}

pub(super) fn run_with_checkpoint<Scalar: ScalarCatalogEvidence>(
    prepared: &PreparedProofModule, scope: ScalarCheckerScope, startup_count: usize,
    scalar: Scalar, arrays: Option<&array_quantifier::Cohort<'_>>,
    checkpoint: Option<&mut MainFlowStartupExchange<'_>>,
) -> Result<MainFlowProofReceipt, ProjectCheck> {
    let (active, directives, scalar, aggregate_diagnostics, entry_evidence, symbolic_step_diagnostics) = if let Some(arrays) = arrays {
        let evidence = WithArrays { scalar, array: array_quantifier::Evidence::new(arrays)? };
        let run = run_prepared_ordered_check(&prepared.prepared, scope, startup_count, OrderedReachPolicy::Closed, evidence)?;
        let (scalar, array) = run.symbolic;
        let aggregate = run.actual.array.into_diagnostics(scope, array)?;
        (run.active, run.directives, run.actual.scalar.into_diagnostics(scalar), aggregate, run.entry_evidence, run.symbolic_step_diagnostics)
    } else {
        let run = run_prepared_ordered_check_profiles::<_, false, false>(
            &prepared.prepared, scope, startup_count, OrderedReachPolicy::Closed, scalar, OrderedFailures::default(), checkpoint,
        )?;
        (run.active, run.directives, run.actual.into_diagnostics(run.symbolic), Vec::new(), run.entry_evidence, run.symbolic_step_diagnostics)
    };
    Ok(MainFlowProofReceipt {
        mixed_context_after_scalar: None,
        active, directives, diagnostics: scalar.actual, contextual_diagnostic: None, additional_contextual_diagnostics: Vec::new(), pointer_effect_diagnostic: None,
        aggregate_diagnostics, symbolic_diagnostic: scalar.symbolic,
        additional_symbolic_diagnostics: scalar.additional, actual_step_diagnostics: Vec::new(), symbolic_step_diagnostics, entry_evidence,
    })
}

/// Named literal/product and fixed-array observations share the *same* startup
/// and failure budget. Array initializer sites are enrolled before the walk;
/// neither proof observer can create authored paths after the budget is spent.
pub(super) fn run_capped_typed(
    owner: &PreparedProofModule, scope: ScalarCheckerScope, cap: Option<std::num::NonZeroUsize>,
    scalar: NamedOrderedEvidence<'_>, plans: &[PlannedModuleProof<'_>],
    arrays: Option<&array_quantifier::Cohort<'_>>,
) -> Result<(MainFlowProofReceipt, StartupAuthoredCompletion), ProjectCheck> {
    if let Some(arrays) = arrays {
        let evidence = WithArrays { scalar, array: array_quantifier::Evidence::new(arrays)? };
        run_capped_typed_walk(owner, scope, cap, false, evidence, plans, Some(arrays), |actual, (scalar, array)| {
            Ok((actual.scalar.into_diagnostics(scalar), actual.array.into_diagnostics(scope, array)?))
        })
    } else {
        run_capped_typed_walk(owner, scope, cap, false, scalar, plans, None, |actual, scalar| {
            Ok((actual.into_diagnostics(scalar), Vec::new()))
        })
    }
}

pub(super) fn run_uncapped_typed_named_identities(
    owner:&PreparedProofModule, scope:ScalarCheckerScope, scalar:NamedOrderedEvidence<'_>,
) -> Result<MainFlowProofReceipt,ProjectCheck> {
    let (report,completion)=run_capped_typed_walk(owner,scope,None,true,scalar,&[],None,|actual,symbolic|
        Ok((actual.into_diagnostics(symbolic),Vec::new())))?;
    if completion!=StartupAuthoredCompletion::Exhausted {return Err(ProjectCheck::Unsupported);}
    Ok(report)
}

fn run_capped_typed_walk<E: OrderedRunEvidence>(
    owner: &PreparedProofModule, scope: ScalarCheckerScope, cap: Option<std::num::NonZeroUsize>,
    all_authored: bool, evidence: E, plans: &[PlannedModuleProof<'_>], arrays: Option<&array_quantifier::Cohort<'_>>,
    finish: impl FnOnce(E, E::SymbolicReport) -> Result<(ScalarDiagnostics, Vec<AggregateProofDiagnostic>), ProjectCheck>,
) -> Result<(MainFlowProofReceipt, StartupAuthoredCompletion), ProjectCheck> {
    let (project,calls)=owner.prepared.parts();
    let (root,ordinals)=package_startup_order(project,&project.modules)?;
    let mut trace=match cap {
        Some(cap)=>failure_search::StartUpSearch::with_named_boundary_coverage(root,cap),
        None if all_authored=>failure_search::StartUpSearch::all_authored(root),
        None=>failure_search::StartUpSearch::formal_only(root),
    };
    trace.proof_free_scalar_initializers=true;
    trace.typed_named_call_stack=true;
    let startup_count=project.initialization_order.len();
    trace.named_cross_source=startup_count>1;
    if let Some(arrays) = arrays {
        arrays.enroll_typed_capped_startup(project, calls, root, &mut trace)?;
        trace.retain_typed_boundary_walk();
    }
    let mut effects=OrderedFailures { startup_search:Some(Rc::new(RefCell::new(trace))),..OrderedFailures::default() };
    let (outcome,evidence)=walk_prepared_initialization::<_,true,true>(
        &owner.prepared,root,ordinals.clone(),evidence,Some(&mut effects),
    );
    let mut trace=Rc::try_unwrap(effects.startup_search.take().ok_or(ProjectCheck::Unsupported)?)
        .map_err(|_|ProjectCheck::Unsupported)?.into_inner();
    let initialization=outcome?;
    // An unfinished *successful* walk has a typed empty lane, so no
    // enrolled occurrence after that narrowing was entered.
    let pruned=initialization.visits.iter().any(|visit|*visit==InitializationVisit::Started);
    if trace.invalid() || (trace.pending_proof_sites() && !pruned) {
        return Err(ProjectCheck::Unsupported);
    }
    let mut active=evidence.complete_startup(&initialization.reached)? || initialization.had_obligations;
    let mut completion=if trace.remaining()==0 { StartupAuthoredCompletion::LimitReached }
        else { StartupAuthoredCompletion::Exhausted };
    let symbolic=if scope==ScalarCheckerScope::CurrentPackage {
        let mut proof=evidence.symbolic();
        if trace.remaining()>0 {
            let (_,mut authored)=package_obligation_roots(&owner.prepared,scope,startup_count,root)?;
            for (&module,items) in &mut authored {
                items.retain(|&item| !initialization.reached.contains(&(module,item))
                    || owner.prepared.may_enter_independently((module,item)));
            }
            authored.retain(|_,items| !items.is_empty());
            let (roots,_,_)=plan_closed_authored_roots(&owner.prepared,root,startup_count,&ordinals,authored,true)?;
            let (end,reported)=collect_unreached_authored_paths(
                &owner.prepared,startup_count,&initialization,&roots,true,&mut trace,&mut effects,
            )?;
            active|=reported;
            completion=end;
        }
        let mut roots=HashMap::new();
        proof.seed(&mut roots,&initialization.reached);
        for plan in plans.iter().filter(|plan|owner.prepared.may_enter_independently(plan.target)) {
            roots.entry(plan.target.0).or_default().insert(plan.target.1);
        }
        let mut roots: Vec<_>=roots.into_iter().flat_map(|(module,items)|
            items.into_iter().map(move |item|(module,item))).collect();
        roots.sort_unstable();
        for (module,item) in roots {
            let owner=project.modules.get(module).ok_or(ProjectCheck::Unsupported)?;
            let Some(ScalarItem::Function(function))=owner.items.get(item) else {return Err(ProjectCheck::Unsupported);};
            let body=calls.function_body(module,item,None).ok_or(ProjectCheck::Unsupported)?;
            active|=proof.try_collect((module,item),body,function,&owner.source,&mut effects,
                SymbolicProofRuntime {project,calls,visits:Some(&initialization.visits)})?
                .ok_or(ProjectCheck::Unsupported)?;
        }
        proof.complete()?;
        E::finish_symbolic(proof)
    } else { E::SymbolicReport::default() };
    let selected=if trace.is_unbounded(){Some(trace.selected_count())}
        else {cap.map_or(0,std::num::NonZeroUsize::get).checked_sub(trace.remaining())};
    if selected!=Some(effects.records.len()) {
        return Err(ProjectCheck::Unsupported);
    }
    effects.finalize_selected_outputs(false)?;
    let (scalar,aggregate_diagnostics)=finish(evidence,symbolic)?;
    Ok((MainFlowProofReceipt {
        active, mixed_context_after_scalar:None, directives:effects.records,
        diagnostics:scalar.actual, contextual_diagnostic:None,
        additional_contextual_diagnostics:Vec::new(), pointer_effect_diagnostic:None,
        aggregate_diagnostics, symbolic_diagnostic:scalar.symbolic,
        additional_symbolic_diagnostics:scalar.additional, actual_step_diagnostics: Vec::new(), symbolic_step_diagnostics:effects.symbolic_step_diagnostics, entry_evidence:None,
    },completion))
}
