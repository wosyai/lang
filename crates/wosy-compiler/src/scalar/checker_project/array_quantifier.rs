//! Quantified claims about prepared immutable fixed-array return cells.
use super::*;
use super::super::checker_flow::{
    charge_call_work, collect_exact_fixed_array_return, observe_fixed_array_returns,
    FixedArrayCheck, FixedArrayEntries, FixedArrayQuantifier, FixedArrayReturnFailure, FixedArraySymbolicCheck,
};

pub(super) struct ArrayProof<'a> {
    proof: &'a CstNode,
    source: &'a SourceIdentity,
    owner: &'a SourceIdentity,
    target: PreparedCallable,
    goal: ByteSpan,
    failed_step: Option<ByteSpan>,
    witness_preimage: Option<(String, WitnessPreimage)>,
    entry_filter: Option<Vec<CheckerPredicate>>,
    entry_decision: Option<std::rc::Rc<EntryDecisionPlan>>,
    branches: WitnessBranches,
    domain: IntegerSet,
    quantifier: FixedArrayQuantifier<BigInt>,
    relation: IntegerRelation,
    expected: BigInt,
    body: &'a FunctionCallSites,
    result: &'a ScalarType,
}

/// A failed checked image cell identifies an original outer-quantifier
/// value. A constant has many incoming values; use the first active one.
enum WitnessPreimage {
    Translation(BigInt),
    Constant(BigInt),
}

impl WitnessPreimage {
    fn original(&self, image: &BigInt) -> BigInt {
        match self {
            Self::Translation(offset) => image - offset,
            Self::Constant(first) => first.clone(),
        }
    }
}

pub(super) fn is_array_target(proof: &SelectedModuleProof<'_>) -> bool {
    matches!(proof.body.boundary.results.as_slice(), [out] if matches!(out.ty, ScalarType::Array { .. }))
}

impl<'a> ArrayProof<'a> {
    pub(super) fn prepare(
        source: &'a SourceIdentity, selected: SelectedModuleProof<'a>, array_work: &mut usize,
    ) -> Result<Vec<Self>, ProjectCheck> {
        let proof = selected.node;
        let target = (selected.function.0, selected.function.1);
        let owner = selected.owner;
        let body = selected.body;
        let [output] = body.boundary.results.as_slice() else { return Err(ProjectCheck::Unsupported); };
        let ScalarType::Array { element, length, .. } = &output.ty else { return Err(ProjectCheck::Unsupported); };
        if !body.boundary.parameters.iter().all(|parameter| is_integer_type(&parameter.ty))
            || !is_integer_type(element)
            || !matches!(selected.target, ResolvedCallTarget::ModuleCallable { source, declaration_span,
                concrete: ConcreteCallSelection::Declaration } if source == &owner.source
                    && *declaration_span == selected.function.2.name_span)
            || owner.source.project != source.project || owner.source.package != source.package
            || (&owner.source != source && proof_target_tokens(proof)?.0.is_none())
            || proof.children().any(|node| node.kind() == SyntaxKind::ProofDecreases)
        {
            return Err(ProjectCheck::Unsupported);
        }
        let target_node = child(proof, SyntaxKind::ProofTarget)?;
        let inputs = proof_input_names(&target_node)?;
        if inputs.len() != body.boundary.parameters.len() {
            return Err(ProjectCheck::InvalidProof);
        }
        let outputs = child(&child(proof, SyntaxKind::ProofOutputs)?, SyntaxKind::Parameters)?;
        let mut result_names = identifiers(&outputs);
        let binding = result_names.next().ok_or(ProjectCheck::InvalidProof)?;
        if result_names.next().is_some() { return Err(ProjectCheck::InvalidProof); }
        let mut unique = HashSet::new();
        if !inputs.iter().chain([&binding]).all(|name| !is_null_literal_name(name) && unique.insert(name.as_str())) {
            return Err(ProjectCheck::InvalidProof);
        }

        let ensures = child(proof, SyntaxKind::ProofEnsures)?;
        let exists = ensures.children().find(|node| node.kind() == SyntaxKind::ProofExists);
        let mut foralls = proof.children().filter(|node| node.kind() == SyntaxKind::ProofForall);
        let (quantifier, existential, dependency) = match (exists, foralls.next(), foralls.next()) {
            (Some(exists), None, None) => (exists, true, None),
            (Some(exists), Some(forall), None) => (exists, true, Some(forall)),
            (None, Some(forall), None) => (forall, false, None),
            _ => return Err(ProjectCheck::Unsupported),
        };
        let index_binder = |clause: &CstNode| -> Result<String, ProjectCheck> {
            let index_ty = super::super::derive_type(&child(clause, SyntaxKind::TypeSpec)?);
            let mut names = identifiers(clause);
            let binder = names.next().ok_or(ProjectCheck::InvalidProof)?;
            if index_ty != ScalarType::U64 || unique.contains(binder.as_str())
                || names.next().is_some() || is_null_literal_name(&binder)
            {
                return Err(ProjectCheck::InvalidProof);
            }
            Ok(binder)
        };
        let index_ty = ScalarType::U64;
        let binder = index_binder(&quantifier)?;
        let target_domain = typed_quantifier_domain(&quantifier, &binder, &inputs, &index_ty)?;
        let (mut domain, witness_dependency) = if let Some(forall) = dependency {
            let universal = index_binder(&forall)?;
            if universal == binder { return Err(ProjectCheck::InvalidProof); }
            let active = typed_quantifier_domain(&forall, &universal, &inputs, &index_ty)?;
            (active, Some((universal, target_domain)))
        } else {
            (target_domain, None)
        };
        let (entry_filter, entry_decision) = match typed_proof_where(proof, source, owner.target_layout, &inputs, body)? {
            Some(expression) => match proof_entry_filters(&expression, &inputs, body, true) {
                Ok(filter) => (Some(filter), None),
                Err(ProjectCheck::Unsupported) => (None, Some(std::rc::Rc::new(
                    EntryDecisionPlan::prepare(&expression, &inputs, body, array_work)?))),
                Err(error) => return Err(error),
            },
            None => (None, None),
        };
        let goal_node = child(if existential { &quantifier } else { &ensures }, SyntaxKind::Expression)?;
        let checked_claim = |expression: &ScalarExpression| -> Result<(IntegerRelation, BigInt), ProjectCheck> {
            let (expression, negated) = proof_literal_polarity(expression);
            let ScalarExpression::Binary { operator, left, right, .. } = expression else {
                return Err(ProjectCheck::Unsupported);
            };
            let ScalarExpression::IndexedRead { place: super::super::ScalarPlace::Index { base, index, .. }, .. } = left.as_ref() else {
                return Err(ProjectCheck::Unsupported);
            };
            if !matches!(base.as_ref(), super::super::ScalarPlace::Name { name, .. } if name == &binding)
                || !matches!(index.as_ref(), ScalarExpression::Name { name, .. } if name == &binder)
            {
                return Err(ProjectCheck::InvalidProof);
            }
            let relation = IntegerRelation::from_operator(operator).ok_or(ProjectCheck::Unsupported)?;
            let relation = if negated { relation.complement() } else { relation };
            let literal = concrete_integer_literal(right).ok_or(ProjectCheck::Unsupported)?;
            integer_literal_fits_type(literal.as_ref(), element).then(|| (relation, literal.into_owned()))
                .ok_or(ProjectCheck::InvalidProof)
        };
        let (relation, expected) = checked_claim(&derive_expression(&goal_node))?;
        let block = child(proof, SyntaxKind::Block)?;
        if existential && witness_split(&block).is_some() {
            let mut branches = Vec::new();
            let mut active = entry_filter.unwrap_or_default();
            compile_witness_branches(block.clone(), &inputs, body, source, owner.target_layout, &mut active, array_work,
                &mut |leaf, filter, path, work| {
                    let leaf = derive_witness_leaf(leaf, false)?;
                    let argument = authored_witness_argument(&leaf)?;
                    let (image, quantifier, witness_preimage) = if let Some((universal, target)) = &witness_dependency {
                        let (image, preimage) = dependent_witness_image(argument, universal, &domain, target, work)?;
                        check_array_index_domain(&image, *length)?;
                        (image, FixedArrayQuantifier::All, Some((universal.clone(), preimage.unwrap_or_else(|| WitnessPreimage::Translation(BigInt::default())))))
                    } else {
                        let index = checked_explicit_index(argument, &domain, *length)?;
                        (Cow::Borrowed(&domain), FixedArrayQuantifier::ExplicitWitness(index), None)
                    };
                    let clone_cost = match &image {
                        Cow::Borrowed(domain) => domain.interval_count(),
                        Cow::Owned(_) => 0,
                    };
                    charge_call_work(work, clone_cost.saturating_add(1))
                        .ok_or(ProjectCheck::Unsupported)?;
                    branches.push(Self {
                        proof, source, owner: &owner.source, target, goal: wosy_syntax::byte_span(&goal_node),
                        failed_step: Some(witness_step_span(&leaf)?), witness_preimage, entry_filter: Some(filter.to_vec()),
                        entry_decision: entry_decision.clone(), branches: path.clone(),
                        domain: image.into_owned(), quantifier, relation, expected: expected.clone(), body, result: &output.ty,
                    });
                    Ok(())
                })?;
            return Ok(branches);
        }
        let steps = derive_witness_leaf(&block, true)?;
        let mut failed_step = None;
        let mut witness_preimage = None;
        let quantifier_kind = if let Some((universal, target_domain)) = witness_dependency {
            let argument = authored_witness_argument(&steps)?;
            let (image, preimage) = dependent_witness_image(argument, &universal, &domain, &target_domain, array_work)?;
            if let Cow::Owned(image) = image { domain = image; }
            witness_preimage = preimage.map(|original| (universal, original));
            failed_step = Some(witness_step_span(&steps)?);
            FixedArrayQuantifier::All
        } else if existential && steps.items.is_empty() {
            FixedArrayQuantifier::FindWitness
        } else if existential {
            let value = checked_explicit_index(authored_witness_argument(&steps)?, &domain, *length)?;
            failed_step = Some(witness_step_span(&steps)?);
            FixedArrayQuantifier::ExplicitWitness(value)
        } else {
            if !steps.items.is_empty() {
                let ([item], [true]) = (steps.items.as_slice(), steps.terminated_items.as_slice()) else {
                    return Err(ProjectCheck::Unsupported);
                };
                let shown = proof_show_expression(item, true)?;
                let (shown_relation, shown_bound) = checked_claim(shown)?;
                if shown_relation != relation || shown_bound != expected { return Err(ProjectCheck::Unsupported); }
                let ScalarBlockItem::Expression(expression) = item else { return Err(ProjectCheck::Unsupported); };
                failed_step = Some(super::super::typecheck::expression_span(expression));
            }
            FixedArrayQuantifier::All
        };
        if !matches!(quantifier_kind, FixedArrayQuantifier::ExplicitWitness(_)) {
            check_array_index_domain(&domain, *length)?;
        }
        let goal = if matches!(quantifier_kind, FixedArrayQuantifier::FindWitness) { &quantifier } else { &goal_node };
        Ok(vec![Self { proof, source, owner: &owner.source, target, goal: wosy_syntax::byte_span(goal), failed_step, witness_preimage,
            entry_filter, entry_decision, branches: WitnessBranches::default(), domain, quantifier: quantifier_kind, relation, expected, body,
            result: &output.ty }])
    }

    fn check(&self) -> FixedArrayCheck<'_> {
        FixedArrayCheck {
            domain: &self.domain, quantifier: self.quantifier.as_ref(),
            relation: self.relation, expected: &self.expected,
        }
    }

    fn diagnostic(
        &self, failure: FixedArrayReturnFailure, source: &SourceIdentity, call: Option<wosy_syntax::SourceSpan>,
    ) -> Result<AggregateProofDiagnostic, ProjectCheck> {
        let at = |span| wosy_syntax::SourceSpan::new(self.source.clone(), span);
        let bindings = self.body.boundary.checker_parameter_bindings.as_deref().ok_or(ProjectCheck::Unsupported)?;
        let axes = bindings.iter().zip(&self.body.boundary.parameters)
            .map(|(binding, parameter)| (binding.clone(), parameter.ty.clone())).collect();
        let equal_axes = failure.inputs.row_equal_axes(0).ok_or(ProjectCheck::Unsupported)?.to_vec();
        Ok(AggregateProofDiagnostic {
            proof: at(wosy_syntax::byte_span(self.proof)), goal: at(self.goal), failed_step: self.failed_step.map(at),
            output: wosy_syntax::SourceSpan::new(source.clone(), failure.span), call,
            cell: failure.cell.map(|(index, value)| {
                let index = BigInt::from(index);
                let universal = self.witness_preimage.as_ref().map(|(name, preimage)| (name.clone(), preimage.original(&index)));
                AggregateProofCell { index, value, universal }
            }),
            witness: ScalarCheckerIntegerWitness { equal_axes, axes, state: failure.inputs },
        })
    }

}

/// Admit only the same single unterminated value expression as the
/// prepared witness form. Keep each arm as its original CST handle so a
/// descendant branch is never recursively derived or copied by its parent.
fn witness_split(block: &CstNode) -> Option<(CstNode, CstNode, CstNode)> {
    let mut children = block.children();
    let item = children.next()?;
    if children.next().is_some() { return None; }
    let expression = match item.kind() {
        SyntaxKind::BlockItem if !item.children_with_tokens().any(|node|
            node.into_token().is_some_and(|token| token.kind() == SyntaxKind::Punctuation && token.text() == ";")) =>
                child(&item, SyntaxKind::Expression).ok()?,
        SyntaxKind::FinalOutputList => {
            let outputs = child(&item, SyntaxKind::OutputList).ok()?;
            let mut slots = outputs.children().filter(|node| node.kind() == SyntaxKind::Expression);
            let slot = slots.next()?;
            if slots.next().is_some() { return None; }
            slot
        }
        _ => return None,
    };
    let branch = child(&expression, SyntaxKind::IfExpr).ok()?;
    let mut parts = branch.children();
    let [condition, yes, no] = [parts.next()?, parts.next()?, parts.next()?];
    (condition.kind() == SyntaxKind::Expression && yes.kind() == SyntaxKind::Block
        && no.kind() == SyntaxKind::Block && parts.next().is_none()).then_some((condition, yes, no))
}

fn derive_witness_leaf(leaf: &CstNode, allow_empty: bool) -> Result<ScalarBlock, ProjectCheck> {
    // Only an actual supported leaf is translated here. Enclosing case
    // trees belong to the witness continuation planner, not this block.
    let mut items = leaf.children();
    match items.next() {
        None if allow_empty => {}
        Some(item) if item.kind() == SyntaxKind::BlockItem && items.next().is_none() => {}
        _ => return Err(ProjectCheck::Unsupported),
    }
    Ok(derive_block(leaf))
}

#[derive(Clone, Default)]
struct WitnessBranches(Option<std::rc::Rc<WitnessBranch>>);

struct WitnessBranch {
    previous: WitnessBranches,
    decision: std::rc::Rc<EntryDecisionPlan>,
    selected: bool,
}

impl WitnessBranches {
    fn push(&self, decision: std::rc::Rc<EntryDecisionPlan>, selected: bool) -> Self {
        Self(Some(std::rc::Rc::new(WitnessBranch { previous: self.clone(), decision, selected })))
    }

    fn entries(&self, work: &mut usize) -> Result<Vec<&WitnessBranch>, ProjectCheck> {
        let mut entries = Vec::new();
        let mut cursor = self.0.as_deref();
        while let Some(branch) = cursor {
            charge_call_work(work, 1).ok_or(ProjectCheck::Unsupported)?;
            entries.push(branch);
            cursor = branch.previous.0.as_deref();
        }
        Ok(entries)
    }

    fn accepts<'plan>(&'plan self, entry: &mut ExactWitnessEntry<'_, 'plan>, work: &mut usize) -> Result<bool, ProjectCheck> {
        for branch in self.entries(work)?.into_iter().rev() {
            if entry.accepts(&branch.decision, work)? != branch.selected { return Ok(false); }
        }
        Ok(true)
    }

    fn restrict(&self, mut rectangles: Vec<Vec<IntegerSet>>, work: &mut usize) -> Result<Vec<Vec<IntegerSet>>, ProjectCheck> {
        for branch in self.entries(work)?.into_iter().rev() {
            let mut admitted = Vec::new();
            for rectangle in rectangles {
                admitted.extend(branch.decision.boxes_for(rectangle, branch.selected, work)?);
            }
            rectangles = admitted;
            if rectangles.is_empty() { break; }
        }
        Ok(rectangles)
    }
}

// One immutable argument tuple is observed at one actual call. Opposite
// witness branches and leaves can reuse exactly the same prepared decision
// and its true/false result; no observations leave this call.
struct ExactWitnessEntry<'a, 'plan> {
    arguments: &'a [&'a BigInt],
    decisions: HashMap<*const EntryDecisionPlan, bool>,
    // Keys identify existing plans for the entire cache lifetime; a
    // temporary plan cannot be dropped and have its address reused.
    identity_lifetime: std::marker::PhantomData<&'plan EntryDecisionPlan>,
}

impl<'a, 'plan> ExactWitnessEntry<'a, 'plan> {
    fn new(arguments: &'a [&'a BigInt]) -> Self {
        Self { arguments, decisions: HashMap::new(), identity_lifetime: std::marker::PhantomData }
    }

    fn accepts(&mut self, decision: &'plan EntryDecisionPlan, work: &mut usize) -> Result<bool, ProjectCheck> {
        charge_call_work(work, 1).ok_or(ProjectCheck::Unsupported)?;
        let key = std::ptr::from_ref(decision);
        if let Some(accepted) = self.decisions.get(&key) { return Ok(*accepted); }
        let accepted = decision.accepts(self.arguments, work)?;
        self.decisions.insert(key, accepted);
        Ok(accepted)
    }
}

fn compile_witness_branches(
    steps: CstNode, inputs: &[String], body: &FunctionCallSites, source: &SourceIdentity,
    layout: ScalarTargetLayout, active: &mut Vec<CheckerPredicate>, work: &mut usize,
    emit: &mut impl FnMut(&CstNode, &[CheckerPredicate], &WitnessBranches, &mut usize) -> Result<(), ProjectCheck>,
) -> Result<(), ProjectCheck> {
    enum Work {
        Start(CstNode, WitnessBranches),
        Finish,
        Enter(CstNode, WitnessBranches, CheckerPredicate),
    }
    let mut pending = vec![Work::Start(steps, WitnessBranches::default())];
    while let Some(next) = pending.pop() {
        charge_call_work(work, 1).ok_or(ProjectCheck::Unsupported)?;
        let (step, path) = match next {
            Work::Finish => { active.pop().ok_or(ProjectCheck::Unsupported)?; continue; }
            Work::Enter(step, path, criterion) => {
                active.push(criterion);
                pending.push(Work::Finish);
                (step, path)
            }
            Work::Start(step, path) => (step, path),
        };
        if let Some((condition, yes, no)) = witness_split(&step) {
            let expression = derive_expression(&condition);
            match proof_input_condition::<true>(&expression, inputs, body, false) {
                Ok(passing) => {
                    let failing = proof_input_condition::<true>(&expression, inputs, body, true)?;
                    pending.push(Work::Enter(no, path.clone(), failing));
                    pending.push(Work::Enter(yes, path, passing));
                }
                Err(ProjectCheck::Unsupported) => {
                    if !pure_proof_input_expression(&expression) { return Err(ProjectCheck::Unsupported); }
                    let params = inputs.iter().zip(&body.boundary.parameters)
                        .map(|(name, parameter)| (name.clone(), parameter.ty.clone()));
                    typecheck_proof_where(source, layout, &expression, params).map_err(ProjectCheck::Invalid)?;
                    let decision = std::rc::Rc::new(EntryDecisionPlan::prepare(&expression, inputs, body, work)?);
                    pending.push(Work::Start(no, path.push(decision.clone(), false)));
                    pending.push(Work::Start(yes, path.push(decision, true)));
                }
                Err(error) => return Err(error),
            }
        } else {
            let cost = active.iter().try_fold(1usize, |total, filter| total.checked_add(match filter {
                CheckerPredicate::EntryDomain { values, .. } => values.interval_count().saturating_add(1),
                _ => 1,
            })).ok_or(ProjectCheck::Unsupported)?;
            charge_call_work(work, cost).ok_or(ProjectCheck::Unsupported)?;
            emit(&step, active, &path, work)?;
        }
    }
    Ok(())
}

fn witness_step_span(steps: &ScalarBlock) -> Result<ByteSpan, ProjectCheck> {
    let [ScalarBlockItem::Expression(expression)] = steps.items.as_slice() else { return Err(ProjectCheck::Unsupported); };
    Ok(super::super::typecheck::expression_span(expression))
}

fn checked_explicit_index(argument: &ScalarExpression, domain: &IntegerSet, length: u64) -> Result<BigInt, ProjectCheck> {
    let value = concrete_integer_literal(argument).ok_or(ProjectCheck::Unsupported)?.into_owned();
    if !integer_literal_fits_type(&value, &ScalarType::U64) || !domain.contains(&value)
        || u64::try_from(&value).ok().is_none_or(|value| value >= length)
    {
        return Err(ProjectCheck::InvalidProof);
    }
    Ok(value)
}

fn check_array_index_domain(domain: &IntegerSet, length: u64) -> Result<(), ProjectCheck> {
    if domain.extremes().is_some_and(|(first, last)| u64::try_from(first).is_err()
        || u64::try_from(last).ok().is_none_or(|last| last >= length))
    {
        return Err(ProjectCheck::Unsupported);
    }
    Ok(())
}

fn dependent_witness_image<'a>(
    argument: &ScalarExpression, universal: &str, domain: &'a IntegerSet, target: &IntegerSet,
    work: &mut usize,
) -> Result<(Cow<'a, IntegerSet>, Option<WitnessPreimage>), ProjectCheck> {
    let (image, preimage) = if let Some(value) = concrete_integer_literal(argument) {
        let Some((first, _)) = domain.extremes() else { return Ok((Cow::Borrowed(domain), None)); };
        if !integer_literal_fits_type(&value, &ScalarType::U64) { return Err(ProjectCheck::InvalidProof); }
        (Cow::Owned(IntegerSet::singleton(&value)), Some(WitnessPreimage::Constant(first.clone())))
    } else {
        let (image, shift) = checked_quantified_witness_translation(argument, universal, domain, &ScalarType::U64, work)?;
        (image, shift.map(WitnessPreimage::Translation))
    };
    let cost = image.interval_count().saturating_add(target.interval_count());
    charge_call_work(work, cost).ok_or(ProjectCheck::Unsupported)?;
    if !image.is_subset_of(target) { return Err(ProjectCheck::Unsupported); }
    Ok((image, preimage))
}

type ArrayCoverage = ProofCoverage<Option<AggregateProofDiagnostic>>;

pub(super) struct Cohort<'a> {
    plans: Vec<ArrayProof<'a>>,
    groups: HashMap<PreparedCallable, Group>,
}

struct Group {
    ids: Vec<usize>,
    supported_body: std::cell::OnceCell<bool>,
}

impl Group {
    fn validate(&self, plan: &ArrayProof<'_>, body: &FunctionCallSites) -> Result<(), ProjectCheck> {
        if !std::ptr::eq(body, plan.body) { return Err(ProjectCheck::Unsupported); }
        let supported = self.supported_body.get_or_init(|| {
            let structure = &body.structure;
            body.call_occurrences.is_empty() && body.assignments.is_empty() && body.arms.is_empty()
                && body.allocation_length_calls.is_empty() && structure.checker_directives.is_empty()
                && !structure.has_ordinary_contextual_places() && !structure.checker_has_bool_contextual_declaration
                && !body.conditionals.values().any(|region| matches!(region, ConditionalRegion::Unit { .. }))
        });
        supported.then_some(()).ok_or(ProjectCheck::Unsupported)
    }
}

impl<'a> Cohort<'a> {
    pub(super) fn new(plans: Vec<ArrayProof<'a>>, roots: Option<&ProjectCallSiteResults>) -> Result<Self, ProjectCheck> {
        let mut groups = HashMap::<PreparedCallable, Group>::new();
        let mut work = 0;
        charge_call_work(&mut work, plans.len()).ok_or(ProjectCheck::Unsupported)?;
        for (id, plan) in plans.iter().enumerate() {
            use std::collections::hash_map::Entry;
            match groups.entry(plan.target) {
                Entry::Vacant(group) => {
                    // The existing resolved-edge walk marks nested uses.
                    // Such a use has no direct array initializer receipt and
                    // must not turn into a symbolic unused root.
                    if roots.is_some_and(|calls| calls.has_nested_proof_use(plan.target)) {
                        return Err(ProjectCheck::Unsupported);
                    }
                    group.insert(Group { ids: vec![id], supported_body: std::cell::OnceCell::new() });
                }
                Entry::Occupied(mut entry) => {
                    let group = entry.get_mut();
                    let prior = &plans[group.ids[0]];
                    if prior.owner != plan.owner || !std::ptr::eq(prior.body, plan.body) {
                        return Err(ProjectCheck::Unsupported);
                    }
                    group.ids.push(id);
                }
            }
        }
        Ok(Self { plans, groups })
    }

    pub(super) fn enroll_typed_capped_startup(
        &self, project: &ScalarProject, calls: &ProjectCallSiteResults, root: &SourceIdentity,
        trace: &mut failure_search::StartUpSearch,
    ) -> Result<(), ProjectCheck> {
        let mut targets = Vec::with_capacity(self.groups.len());
        let sources=project.initialization_order.iter().collect::<Vec<_>>();
        for (&target, group) in &self.groups {
            let plan=&self.plans[group.ids[0]];
            let module=project.modules.get(target.0).ok_or(ProjectCheck::Unsupported)?;
            let Some(ScalarItem::Function(declaration))=module.items.get(target.1)
                else {return Err(ProjectCheck::Unsupported);};
            if &module.source!=plan.owner || !sources.contains(&plan.owner)
                || plan.owner.project!=root.project || plan.owner.package!=root.package
                || group.ids.iter().any(|&id| {
                    let plan=&self.plans[id];
                    plan.owner!=&module.source || (plan.source!=root && plan.source!=plan.owner)
                })
            {return Err(ProjectCheck::Unsupported);}
            targets.push((target,plan.owner,declaration.name_span));
        }
        let incoming=calls.owned_startup_callable_uses_by_source(
            root,&sources,targets.iter().map(|(_,source,span)|(*source,*span)),
            None,None,&[],true,&[],&[],
        ).ok_or(ProjectCheck::Unsupported)?;
        for (target,owner,span) in targets {
            let sites=incoming.get(&(owner,span)).ok_or(ProjectCheck::Unsupported)?;
            trace.enroll_source_proof_sites(target,failure_search::StartupProofRole::Aggregate,sites.iter().copied())
                .ok_or(ProjectCheck::Unsupported)?;
        }
        Ok(())
    }

    /// Actual proof receipts and closed no-incoming-edge deferred claims use
    /// one prepared owner and share a single metered startup walk.
    pub(super) fn run_capped(
        &self, owner: &PreparedProofModule, scope: ScalarCheckerScope, cap: Option<std::num::NonZeroUsize>,
        bare: &[PlannedModuleProof<'_>], rank: Option<&PlannedModuleProof<'_>>, provider: Option<&SourceIdentity>,
    ) -> Result<(MainFlowProofReceipt, StartupAuthoredCompletion), ProjectCheck> {
        use failure_search::StartupProofRole::{Aggregate, Bare, Ranked};
        let prepared = &owner.prepared;
        let (project, calls) = prepared.parts();
        let (root, ordinals) = package_startup_order(project, &project.modules)?;
        if root != &owner.source || (provider.is_some() && rank.is_some()) { return Err(ProjectCheck::Unsupported); }
        let owned = |source: &SourceIdentity| source == root || Some(source) == provider;
        let (_, authored_roots) = package_obligation_roots(prepared, scope, project.modules.len(), root)?;
        if !authored_roots.is_empty() { return Err(ProjectCheck::Unsupported); }

        let mut targets = Vec::with_capacity(self.groups.len().checked_add(bare.len())
            .and_then(|count| count.checked_add(usize::from(rank.is_some()))).ok_or(ProjectCheck::Unsupported)?);
        for (&target, group) in &self.groups {
            let plan = &self.plans[group.ids[0]];
            let module = project.modules.get(target.0).ok_or(ProjectCheck::Unsupported)?;
            let Some(ScalarItem::Function(declaration)) = module.items.get(target.1) else { return Err(ProjectCheck::Unsupported); };
            if &module.source != plan.owner || !owned(plan.owner) || plan.source != plan.owner {
                return Err(ProjectCheck::Unsupported);
            }
            if group.ids.iter().any(|&id| self.plans[id].source != plan.owner) { return Err(ProjectCheck::Unsupported); }
            targets.push((target, plan.owner, declaration.name_span, Aggregate));
        }
        for plan in bare {
            if !owned(plan.proof_source) || self.groups.contains_key(&plan.target) {
                return Err(ProjectCheck::Unsupported);
            }
            targets.push((plan.target, plan.proof_source, plan.function.name_span, Bare));
        }
        if let Some(plan) = rank {
            if plan.target.0 != 0 || plan.proof_source != root || self.groups.contains_key(&plan.target)
                || bare.iter().any(|bare| bare.target == plan.target || bare.name == plan.name)
            { return Err(ProjectCheck::Unsupported); }
            targets.push((plan.target, plan.proof_source, plan.function.name_span, Ranked));
        }
        let scalar = if let [first, rest @ ..] = bare {
            let mut observer = MainFlowProofObserver::from_first_plan(scope, root, first)?;
            for plan in rest {
                observer.insert(scope, false, plan, MainFlowProofCase::prepare(plan, plan.proof_source)?);
            }
            observer.finish_plans(prepared, scope)?;
            Some(observer)
        } else { None };
        let incoming = calls.owned_direct_startup_callable_uses(root, provider,
            targets.iter().map(|(_, source, span, _)| (*source, *span)), rank.map(|plan| (plan.proof_source, plan.target.1, plan.function.name_span))).ok_or(ProjectCheck::Unsupported)?;
        let mut trace = match cap {
            Some(cap) => failure_search::StartUpSearch::new(root, cap),
            None => failure_search::StartUpSearch::formal_only(root),
        };
        trace.retain_after_cutoff = true;
        trace.named_cross_source = provider.is_some();
        let mut reached_arrays = HashSet::new();
        let mut deferred_arrays = Vec::new();
        let mut invoked_scalars = HashSet::new();
        let mut scalar_observations = 0usize;
        let mut verified_rank = None;
        for (target, source, span, role) in targets {
            let sites = incoming.get(&(source, span)).ok_or(ProjectCheck::Unsupported)?;
            if sites.is_empty() {
                if role == Aggregate { deferred_arrays.push(target); }
                continue;
            }
            match role {
                Aggregate => { reached_arrays.insert(target); },
                Bare => {
                    let Some(plan) = bare.iter().find(|plan| plan.target == target) else { return Err(ProjectCheck::Unsupported); };
                    if !matches!(plan.typed.body.boundary.parameters.as_slice(), [slot] if is_integer_type(&slot.ty)) {
                        return Err(ProjectCheck::Unsupported);
                    }
                    if !invoked_scalars.insert(target) { return Err(ProjectCheck::Unsupported); }
                    scalar_observations = scalar_observations.checked_add(sites.len()).ok_or(ProjectCheck::Unsupported)?;
                }
                Ranked => {
                    let plan = rank.filter(|plan| plan.target == target).ok_or(ProjectCheck::Unsupported)?;
                    verified_rank = Some(prepare_capped_ranked_receipts(plan)?);
                    trace.ranked_target = Some(target);
                    trace.metered_frames |= sites.len() > 1;
                },
                failure_search::StartupProofRole::Cited => return Err(ProjectCheck::Unsupported),
            }
            trace.enroll_proof_sites(target, role, sites).ok_or(ProjectCheck::Unsupported)?;
        }
        trace.metered_frames |= scalar_observations > 1;
        deferred_arrays.sort_unstable();
        let mut effects = OrderedFailures { startup_search: Some(Rc::new(RefCell::new(trace))), ..OrderedFailures::default() };
        let (init, evidence) = walk_prepared_initialization::<_, true, true>(
            prepared, root, ordinals, Evidence::new(self)?, Some(&mut effects),
        );
        let mut trace = Rc::try_unwrap(effects.startup_search.take().ok_or(ProjectCheck::Unsupported)?)
            .map_err(|_| ProjectCheck::Unsupported)?.into_inner();
        if trace.invalid() || trace.pending_proof_sites() || evidence.seen != reached_arrays
            || effects.has_authored_state || effects.has_selected_code || !effects.snapshot_records.is_empty()
            || cap.map_or(0, std::num::NonZeroUsize::get).checked_sub(trace.remaining()) != Some(effects.records.len())
        { return Err(ProjectCheck::Unsupported); }
        let (completion, mut active) = match init {
            Ok(init) if cap.is_none() => {
                let applicable = evidence.complete_startup(&init.reached)?;
                (StartupAuthoredCompletion::LimitReached, init.had_obligations || applicable)
            },
            Ok(init) if trace.remaining() > 0 => {
                let applicable = evidence.complete_startup(&init.reached)?;
                (StartupAuthoredCompletion::Exhausted, init.had_obligations || applicable)
            },
            Err(ProjectCheck::StartupAuthoredLimitReached) if trace.remaining() == 0 =>
                (StartupAuthoredCompletion::LimitReached, true),
            Err(error) => return Err(error),
            _ => return Err(ProjectCheck::Unsupported),
        };
        if let Some(verified) = &mut verified_rank {
            check_capped_ranked_receipts(verified, &mut trace, root)?;
            active = true;
        }
        let bare_evidence = scalar.map(|mut observer| {
            if trace.named_observations.len() != scalar_observations { return Err(ProjectCheck::Unsupported); }
            if bare.len() == 1 {
                observe_capped_bare_receipts(&mut observer, &mut trace, invoked_scalars.iter().copied().next(), Some(root))?;
            } else {
                for observed in std::mem::take(&mut trace.named_observations) {
                    observe_capped_bare_receipt(&mut observer, &mut trace, &invoked_scalars, Some(root), observed)?;
                }
                if !observer.complete(&invoked_scalars) { return Err(ProjectCheck::Unsupported); }
            }
            active |= observer.active;
            Ok::<_, ProjectCheck>(NamedOrderedEvidence { observed: observer })
        }).transpose()?;
        let ((diagnostic, additional), bare_evidence) = if scope == ScalarCheckerScope::CurrentPackage {
            let mut ranked = HashMap::new();
            let mut deferred_numeric = bare.iter().filter(|plan| !invoked_scalars.contains(&plan.target))
                .collect::<Vec<_>>();
            if let Some(plan) = rank.filter(|_| verified_rank.is_none()) {
                ranked.insert(plan.target, closed_ranked_evidence::<false>(root, 1, plan,
                    plan.typed.measure.as_ref().ok_or(ProjectCheck::Unsupported)?)?);
                deferred_numeric.push(plan);
            }
            let numeric = MixedOrderedEvidence { ranked, bare: bare_evidence };
            let mut symbolic = numeric.symbolic();
            for ranked in symbolic.ranked.values_mut() { ranked.allow_summary = false; }
            deferred_numeric.sort_unstable_by_key(|plan| plan.target);
            for plan in deferred_numeric {
                active |= symbolic.try_collect(plan.target, plan.typed.body, plan.function, plan.proof_source,
                    &mut effects, SymbolicProofRuntime { project, calls, visits: None })?.ok_or(ProjectCheck::Unsupported)?;
            }
            symbolic.complete()?;
            let result = MixedOrderedEvidence::finish_symbolic(symbolic);
            (result, numeric.bare)
        } else { ((None, Vec::new()), bare_evidence) };
        let actual = bare_evidence.map_or_else(Vec::new, |named| named.observed.diagnostics);
        let symbolic = if scope == ScalarCheckerScope::CurrentPackage {
            let mut symbolic = evidence.symbolic();
            // Only the original complete edge census authorizes deferred
            // work here. No replay of a partly observed startup invocation.
            for (ordinal, item) in deferred_arrays {
                let module = project.modules.get(ordinal).ok_or(ProjectCheck::Unsupported)?;
                let Some(ScalarItem::Function(function)) = module.items.get(item) else { return Err(ProjectCheck::Unsupported); };
                let body = calls.function_body(ordinal, item, None).ok_or(ProjectCheck::Unsupported)?;
                active |= symbolic.try_collect((ordinal, item), body, function, &module.source, &mut effects,
                    SymbolicProofRuntime { project, calls, visits: None })?.ok_or(ProjectCheck::Unsupported)?;
            }
            symbolic.complete()?;
            Evidence::finish_symbolic(symbolic)
        } else { Vec::new() };
        let aggregate_diagnostics = evidence.into_diagnostics(scope, symbolic)?;
        Ok((MainFlowProofReceipt {
            active, directives: effects.records, diagnostics: actual, mixed_context_after_scalar: None,
            contextual_diagnostic: None, additional_contextual_diagnostics: Vec::new(),
            aggregate_diagnostics, pointer_effect_diagnostic: None, symbolic_diagnostic: diagnostic,
            additional_symbolic_diagnostics: additional, actual_step_diagnostics: Vec::new(), symbolic_step_diagnostics: Vec::new(), entry_evidence: None,
        }, completion))
    }
}

pub(super) struct Evidence<'plan, 'proof> {
    cohort: &'plan Cohort<'proof>,
    guards: Vec<Option<CheckedIntegerGuardSlots<'plan>>>,
    seen: HashSet<PreparedCallable>,
    pub(super) applicable: bool,
    pub(super) failures: Vec<AggregateProofDiagnostic>,
    work: usize,
}

impl<'plan, 'proof> Evidence<'plan, 'proof> {
    pub(super) fn new(cohort: &'plan Cohort<'proof>) -> Result<Self, ProjectCheck> {
        let mut work = 0;
        let mut guards = Vec::with_capacity(cohort.plans.len());
        for plan in &cohort.plans {
            let filter = plan.entry_filter.as_deref().unwrap_or_default();
            charge_call_work(&mut work, filter.len().saturating_add(1))
                .ok_or(ProjectCheck::Unsupported)?;
            guards.push(checked_scalar_guard_slots_with_arity::<true>(plan.body, filter, false, true,
                plan.body.boundary.parameters.len()));
        }
        Ok(Self { cohort, guards, seen: HashSet::new(), applicable: false, failures: Vec::new(), work })
    }

    pub(super) fn saw_single_target(&self) -> bool {
        self.cohort.groups.len() == 1 && self.seen.contains(&self.cohort.plans[0].target)
    }

    pub(super) fn into_diagnostics(
        mut self, scope: ScalarCheckerScope, symbolic: Vec<Option<ArrayCoverage>>,
    ) -> Result<Vec<AggregateProofDiagnostic>, ProjectCheck> {
        if scope == ScalarCheckerScope::CurrentPackage {
            if symbolic.len() != self.cohort.plans.len() { return Err(ProjectCheck::Unsupported); }
            for (plan, verdict) in self.cohort.plans.iter().zip(symbolic) {
                match verdict {
                    Some(ProofCoverage::Applicable(Some(failure))) => self.failures.push(failure),
                    None if !self.seen.contains(&plan.target) => return Err(ProjectCheck::Unsupported),
                    _ => {}
                }
            }
        }
        Ok(self.failures)
    }
}

impl ActualIntegerObserver for Evidence<'_, '_> {
    const ENABLED: bool = false;
    const FIXED_ARRAY_INITIALIZERS: bool = true;
    fn observe(&mut self, _: PreparedCallable, _: &[&BigInt], _: &BigInt) {}

    fn watches_fixed_array(&self, target: PreparedCallable) -> bool { self.cohort.groups.contains_key(&target) }

    fn observe_fixed_array_initializer(
        &mut self, target: PreparedCallable, body: &FunctionCallSites, args: &[&BigInt],
        call: wosy_syntax::SourceSpan, trace: Option<&failure_search::SharedStartupTrace>,
    ) -> Result<Vec<BigInt>, ProjectCheck> {
        let group = self.cohort.groups.get(&target).ok_or(ProjectCheck::Unsupported)?;
        let first = &self.cohort.plans[group.ids[0]];
        charge_call_work(&mut self.work, body.occurrences.len().checked_add(group.ids.len())
            .ok_or(ProjectCheck::Unsupported)?).ok_or(ProjectCheck::Unsupported)?;
        group.validate(first, body)?;
        let mut checks = Vec::with_capacity(group.ids.len());
        let mut applicable = false;
        let mut entry = ExactWitnessEntry::new(args);
        for &id in &group.ids {
            let plan = &self.cohort.plans[id];
            let guard = self.guards[id].as_ref().ok_or(ProjectCheck::Unsupported)?;
            let cost = guard.activation_replay_work().ok_or(ProjectCheck::Unsupported)?;
            charge_call_work(&mut self.work, cost).ok_or(ProjectCheck::Unsupported)?;
            let check = plan.check();
            let selected = if guard.accepts(args) && check.applicable() {
                let accepted = plan.entry_decision.as_ref().map_or(Ok(true), |decision|
                    entry.accepts(decision, &mut self.work))?;
                (accepted && plan.branches.accepts(&mut entry, &mut self.work)?).then_some(check)
            } else { None };
            applicable |= selected.is_some();
            checks.push(selected);
        }
        let (returned, failures) = collect_exact_fixed_array_return(
            body, first.result, args, &mut checks, &mut self.work,
            trace.map(|trace| (first.owner, trace)),
        ).ok_or(ProjectCheck::Unsupported)?;
        self.seen.insert(target);
        self.applicable |= applicable;
        for (id, failed) in group.ids.iter().copied().zip(failures) {
            if let Some(failed) = failed {
                let plan = &self.cohort.plans[id];
                self.failures.push(plan.diagnostic(failed, plan.owner, Some(call.clone()))?);
            }
        }
        Ok(returned)
    }
}

impl OrderedRunEvidence for Evidence<'_, '_> {
    type Symbolic<'a> = Symbolic<'a, 'a, 'a> where Self: 'a;
    type SymbolicReport = Vec<Option<ArrayCoverage>>;
    const HAS_NAMED_ROOT: bool = true;

    fn complete_startup(&self, reached: &HashSet<PreparedCallable>) -> Result<bool, ProjectCheck> {
        if self.cohort.groups.keys().any(|target| reached.contains(target) != self.seen.contains(target)) {
            return Err(ProjectCheck::Unsupported);
        }
        Ok(self.applicable)
    }
    fn symbolic(&self) -> Self::Symbolic<'_> {
        Symbolic { cohort: self.cohort, guards: &self.guards,
            coverage: (0..self.cohort.plans.len()).map(|_| None).collect(), work: self.work }
    }
    fn finish_symbolic<'run>(proof: Self::Symbolic<'run>) -> Self::SymbolicReport where Self: 'run { proof.coverage }
}

pub(super) struct Symbolic<'run, 'plan, 'proof> {
    cohort: &'plan Cohort<'proof>,
    guards: &'run [Option<CheckedIntegerGuardSlots<'plan>>],
    coverage: Vec<Option<ArrayCoverage>>,
    work: usize,
}

impl SymbolicRootProof for Symbolic<'_, '_, '_> {
    const ENABLED: bool = true;
    const FIXED_ARRAY_RETURN: bool = true;

    fn seed(&self, roots: &mut HashMap<usize, HashSet<usize>>, reached: &HashSet<PreparedCallable>) {
        for target in self.cohort.groups.keys() {
            if !reached.contains(target) {
                roots.entry(target.0).or_default().insert(target.1);
            }
        }
    }

    fn try_collect(&mut self, target: PreparedCallable, body: &FunctionCallSites, _: &ScalarFunction,
        source: &SourceIdentity, _: &mut OrderedFailures, _: SymbolicProofRuntime<'_>,
    ) -> Result<Option<bool>, ProjectCheck> {
        let Some(group) = self.cohort.groups.get(&target) else { return Ok(None); };
        let first = &self.cohort.plans[group.ids[0]];
        if source != first.owner { return Err(ProjectCheck::Unsupported); }
        charge_call_work(&mut self.work, body.occurrences.len().checked_add(group.ids.len())
            .ok_or(ProjectCheck::Unsupported)?).ok_or(ProjectCheck::Unsupported)?;
        group.validate(first, body)?;
        let entry = self.symbolic_entry(group, first)?;
        let mut checks = Vec::with_capacity(group.ids.len());
        let mut nullary_entry = ExactWitnessEntry::new(&[]);
        for (index, &id) in group.ids.iter().enumerate() {
            let plan = &self.cohort.plans[id];
            let enabled = if matches!(&entry, SymbolicEntry::Nullary) {
                let guard = self.guards[id].as_ref().ok_or(ProjectCheck::Unsupported)?;
                guard.accepts(&[]) && plan.entry_decision.as_ref().map_or(Ok(true), |decision|
                    nullary_entry.accepts(decision, &mut self.work))?
                    && plan.branches.accepts(&mut nullary_entry, &mut self.work)?
            } else { true };
            let domain = match &entry {
                SymbolicEntry::Guarded { rectangles, originals, .. } =>
                    Some(rectangles.get(originals[index].clone()).ok_or(ProjectCheck::Unsupported)?),
                _ => None,
            };
            checks.push(FixedArraySymbolicCheck { check: self.cohort.plans[id].check(), enabled, entry: domain });
        }
        let no_nullary_claims = [CheckerPredicate::Boolean(false)];
        let entries = match &entry {
            SymbolicEntry::Shared(filter) => FixedArrayEntries::Common(filter),
            SymbolicEntry::Guarded { arity, rectangles, .. } => FixedArrayEntries::Guarded { arity: *arity, rectangles },
            SymbolicEntry::Nullary if checks.iter().any(|check| check.enabled) => FixedArrayEntries::Common(&[]),
            SymbolicEntry::Nullary => FixedArrayEntries::Common(&no_nullary_claims),
        };
        let coverage = observe_fixed_array_returns(body, first.result, entries, &checks, &mut self.work)
            .ok_or(ProjectCheck::Unsupported)?;
        let mut applicable = false;
        for (id, verdict) in group.ids.iter().copied().zip(coverage) {
            self.coverage[id] = Some(match verdict {
                ProofCoverage::NoApplicableInputs => ProofCoverage::NoApplicableInputs,
                ProofCoverage::Applicable(failure) => {
                    applicable = true;
                    let diagnostic = failure.map(|failure| self.cohort.plans[id].diagnostic(failure, source, None)).transpose()?;
                    ProofCoverage::Applicable(diagnostic)
                }
            });
        }
        Ok(Some(applicable))
    }
}

enum SymbolicEntry<'a> {
    Shared(&'a [CheckerPredicate]),
    Nullary,
    Guarded {
        arity: usize,
        rectangles: Vec<Vec<IntegerSet>>,
        originals: Vec<std::ops::Range<usize>>,
    },
}

impl Symbolic<'_, '_, '_> {
    fn symbolic_entry<'a>(
        &mut self, group: &Group, first: &'a ArrayProof<'_>,
    ) -> Result<SymbolicEntry<'a>, ProjectCheck> {
        let common = first.entry_filter.as_deref().unwrap_or_default();
        let mut same = first.entry_decision.is_none() && first.branches.0.is_none();
        for &id in &group.ids[1..] {
            let plan = &self.cohort.plans[id];
            if plan.entry_decision.is_some() || plan.branches.0.is_some() { same = false; break; }
            let filter = plan.entry_filter.as_deref().unwrap_or_default();
            let guards = filter.iter().chain(common).try_fold(0usize, |cost, predicate| {
                cost.checked_add(match predicate {
                    CheckerPredicate::EntryDomain { values, .. } => values.interval_count().checked_add(1)?,
                    _ => 1,
                })
            }).ok_or(ProjectCheck::Unsupported)?;
            charge_call_work(&mut self.work, guards.saturating_add(1))
                .ok_or(ProjectCheck::Unsupported)?;
            if common != filter { same = false; break; }
        }
        if same { return Ok(SymbolicEntry::Shared(common)); }
        if first.body.boundary.parameters.is_empty() { return Ok(SymbolicEntry::Nullary); }

        let arity = first.body.boundary.parameters.len();
        let mut rectangles = Vec::new();
        let mut originals = Vec::with_capacity(group.ids.len());
        for &id in &group.ids {
            let base = self.guards[id].as_ref()
                .and_then(|guard| guard.integer_rectangle(first.body, &mut self.work))
                .ok_or(ProjectCheck::Unsupported)?;
            let begin = rectangles.len();
            let plan = &self.cohort.plans[id];
            let selected = if let Some(decision) = plan.entry_decision.as_ref() {
                decision.boxes_for(base, true, &mut self.work)?
            } else { vec![base] };
            rectangles.extend(plan.branches.restrict(selected, &mut self.work)?);
            originals.push(begin..rectangles.len());
        }
        Ok(SymbolicEntry::Guarded { arity, rectangles, originals })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EntryDecision {
    Reject,
    Accept,
    Check(usize),
}

enum EntryDecisionBuild<'a> {
    Visit(&'a ScalarExpression, [EntryDecision; 2]),
    Left(&'a ScalarExpression, [EntryDecision; 2], usize),
}

struct EntryDecisionPlan {
    arity: usize,
    entry: EntryDecision,
    rules: Vec<(usize, IntegerRelation, BigInt, [EntryDecision; 2])>,
}

impl EntryDecisionPlan {
    // Typed source is verified first. Exact startup points use the same
    // decision plan as the disjoint symbolic entry boxes.
    fn prepare(
        expression: &ScalarExpression, inputs: &[String], body: &FunctionCallSites, work: &mut usize,
    ) -> Result<Self, ProjectCheck> {
        let parameters = &body.boundary.parameters;
        let bindings = body.boundary.checker_parameter_bindings.as_deref().ok_or(ProjectCheck::Unsupported)?;
        if bindings.len() != parameters.len() { return Err(ProjectCheck::Unsupported); }
        let axes: HashMap<_, _> = bindings.iter().enumerate().map(|(idx, id)| (id, idx)).collect();
        let mut stack = vec![EntryDecisionBuild::Visit(expression, [EntryDecision::Reject, EntryDecision::Accept])];
        let mut rules = Vec::new();
        let mut next = None;
        while let Some(build) = stack.pop() {
            charge_call_work(work, 1).ok_or(ProjectCheck::Unsupported)?;
            match build {
                EntryDecisionBuild::Left(left, mut exits, continuation) => {
                    exits[continuation] = next.take().ok_or(ProjectCheck::Unsupported)?;
                    stack.push(EntryDecisionBuild::Visit(left, exits));
                }
                EntryDecisionBuild::Visit(ScalarExpression::Unary { operator: UnaryOperator::LogicalNot, operand, .. }, mut exits) => {
                    exits.swap(0, 1);
                    stack.push(EntryDecisionBuild::Visit(operand, exits));
                }
                EntryDecisionBuild::Visit(ScalarExpression::Binary { operator, left, right, .. }, exits)
                    if matches!(operator, BinaryOperator::And | BinaryOperator::Or) =>
                {
                    stack.push(EntryDecisionBuild::Left(left, exits, usize::from(*operator == BinaryOperator::And)));
                    stack.push(EntryDecisionBuild::Visit(right, exits));
                }
                EntryDecisionBuild::Visit(atom, exits) => {
                    next = Some(match proof_input_condition::<false>(atom, inputs, body, false)? {
                        CheckerPredicate::Boolean(value) => exits[usize::from(value)],
                        CheckerPredicate::Integer(atom) => {
                            let axis = *axes.get(&atom.binding).ok_or(ProjectCheck::Unsupported)?;
                            if parameters[axis].ty != atom.ty { return Err(ProjectCheck::Unsupported); }
                            let op = IntegerRelation::from_operator(&atom.operator).ok_or(ProjectCheck::Unsupported)?;
                            if exits[0] == exits[1] { exits[0] }
                            else {
                                let id = rules.len();
                                rules.push((axis, op, atom.bound, exits));
                                EntryDecision::Check(id)
                            }
                        }
                        _ => return Err(ProjectCheck::Unsupported),
                    });
                }
            }
        }

        Ok(Self { arity: parameters.len(), entry: next.ok_or(ProjectCheck::Unsupported)?, rules })
    }

    fn accepts(&self, arguments: &[&BigInt], work: &mut usize) -> Result<bool, ProjectCheck> {
        if arguments.len() != self.arity { return Err(ProjectCheck::Unsupported); }
        let mut entry = self.entry;
        loop {
            charge_call_work(work, 1).ok_or(ProjectCheck::Unsupported)?;
            match entry {
                EntryDecision::Reject => return Ok(false),
                EntryDecision::Accept => return Ok(true),
                EntryDecision::Check(id) => {
                    let (axis, relation, bound, exits) = self.rules.get(id).ok_or(ProjectCheck::Unsupported)?;
                    entry = exits[usize::from(relation.accepts(arguments[*axis].cmp(bound)))];
                }
            }
        }
    }

    fn boxes_for(&self, full: Vec<IntegerSet>, selected: bool, work: &mut usize) -> Result<Vec<Vec<IntegerSet>>, ProjectCheck> {
        let discard = if selected { EntryDecision::Reject } else { EntryDecision::Accept };
        if full.len() != self.arity { return Err(ProjectCheck::Unsupported); }
        if full.iter().any(IntegerSet::is_empty) { return Ok(Vec::new()); }
        let mut boxes = Vec::new();
        let mut pending = vec![(self.entry, full)];
        while let Some((mut entry, mut domains)) = pending.pop() {
            loop {
                charge_call_work(work, 1).ok_or(ProjectCheck::Unsupported)?;
                match entry {
                    EntryDecision::Accept | EntryDecision::Reject => {
                        if entry != discard { boxes.push(domains); }
                        break;
                    }
                    EntryDecision::Check(id) => {
                        let (axis, relation, bound, exits) = self.rules.get(id).ok_or(ProjectCheck::Unsupported)?;
                        let axis = *axis;
                        charge_call_work(work, domains[axis].interval_count()).ok_or(ProjectCheck::Unsupported)?;
                        let (yes, no) = domains[axis].split_relation(*relation, bound);
                        match (yes.is_empty(), no.is_empty()) {
                            (true, true) => break,
                            (true, false) => { domains[axis] = no; entry = exits[0]; }
                            (false, true) => { domains[axis] = yes; entry = exits[1]; }
                            (false, false) if exits[0] == discard => {
                                domains[axis] = yes;
                                entry = exits[1];
                            }
                            (false, false) if exits[1] == discard => {
                                domains[axis] = no;
                                entry = exits[0];
                            }
                            (false, false) => {
                                let cost = domains.iter().map(IntegerSet::interval_count).fold(domains.len(), usize::saturating_add);
                                charge_call_work(work, cost).ok_or(ProjectCheck::Unsupported)?;
                                let mut alternative = domains.clone();
                                alternative[axis] = no;
                                pending.push((exits[0], alternative));
                                domains[axis] = yes;
                                entry = exits[1];
                            }
                        }
                    }
                }
            }
        }
        Ok(boxes)
    }
}

#[cfg(test)]
mod branch_observation_tests {
    use super::*;

    #[test]
    fn authored_witness_decisions_share_prepared_work_only_within_the_actual_argument_tuple() {
        let target = IntegerRelation::from_operator(&BinaryOperator::Greater).unwrap();
        let count = 16_384;
        let current = BigInt::from(count);
        let cutoff = BigInt::from(0);
        let yes = [EntryDecision::Reject, EntryDecision::Accept];
        let decision = EntryDecisionPlan {
            arity: 1, entry: EntryDecision::Check(count - 1),
            rules: (0..count).map(|index| (0, target, BigInt::from(index),
                if index == 0 { yes } else { [EntryDecision::Reject, EntryDecision::Check(index - 1)] })).collect(),
        };
        let actual_arguments = [&current];
        let mut first = ExactWitnessEntry::new(&actual_arguments);
        let mut work = 0;
        assert!(first.accepts(&decision, &mut work).unwrap());
        let one = work;
        assert_eq!(one, count + 2);
        for _ in 0..count {
            assert!(first.accepts(&decision, &mut work).unwrap());
        }
        assert_eq!(work - one, count);
        assert_eq!(first.decisions.len(), 1);

        let next_arguments = [&cutoff];
        let mut separate = ExactWitnessEntry::new(&next_arguments);
        assert!(!separate.accepts(&decision, &mut work).unwrap());
        assert_eq!(separate.decisions.len(), 1);
        assert_eq!(first.decisions.len(), 1);
    }
}
