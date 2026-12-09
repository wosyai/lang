use super::super::proof_match::{AuthoredMatch, MatchError, Payload, Selector};
use super::*;
use super::super::checker_flow::{charge_call_work, verify_partitioned_call_return, PartitionedProofGoal, SymbolicLiteralFailure};

pub(super) struct CaseShows<'a> {
    steps: Vec<Step<'a>>,
    work: usize,
    has_citations: bool,
}

enum Step<'a> {
    Show(ByteSpan, Claim<'a>),
    Use { declaration: u32, equality: &'a BigInt, span: ByteSpan },
    Split(Condition, Vec<Step<'a>>, Vec<Step<'a>>),
    Match(Vec<(IntegerSet, Vec<Step<'a>>)>),
}

pub(super) enum Citation<P> {
    Established,
    FailedPeer,
    Outside(P),
}

pub(super) enum Verdict<F> {
    Established,
    Refuted(F),
    Blocked,
}

enum Claim<'a> {
    Literal(IntegerRelation, Cow<'a, BigInt>),
    Entry,
    False,
    Payload { slot: usize, facts: Rc<PayloadFacts> },
}

type PayloadFacts = Vec<(IntegerSet, Vec<Payload>)>;

impl Claim<'_> {
    fn supplies(&self, premise: &rewrite::Premise<'_>) -> bool {
        match (self, premise) {
            (Self::Entry, rewrite::Premise::Entry) => true,
            (Self::Literal(relation, bound), rewrite::Premise::Literal(value)) =>
                Some(*relation) == IntegerRelation::from_operator(&BinaryOperator::Equal) && bound.as_ref() == *value,
            _ => false,
        }
    }

    fn holds(&self, input: &BigInt, returned: &BigInt) -> Option<bool> {
        Some(match self {
            Self::Literal(relation, bound) => relation.accepts(returned.cmp(bound.as_ref())),
            Self::Entry => returned == input,
            Self::False => false,
            Self::Payload { slot, facts } => {
                let (_, payload) = facts.iter().find(|(domain, _)| domain.contains(input))?;
                match payload.get(*slot)? {
                    Payload::Literal(value) => returned == value,
                    Payload::Entry(_) => returned == input,
                }
            }
        })
    }

    fn verify<'body>(&self, producer: &'body FunctionCallSites, returned: &ActualCallResult, domain: &IntegerSet,
        work: &mut usize,
    ) -> Option<Option<SymbolicLiteralFailure<'body>>> {
        let goal = match self {
            Self::Literal(relation, bound) => PartitionedProofGoal::Literal(*relation, bound),
            Self::Entry => PartitionedProofGoal::EntryEquality(0),
            Self::False => {
                // The enclosing condition selected the false preimage.
                // Obtain a witness from the actual return partition, never
                // from a fabricated value or from a different row.
                let [result] = producer.boundary.results.as_slice() else { return None; };
                let universe = IntegerSet::from_type(&result.ty)?;
                let (min, _) = universe.intervals().next()?;
                let less = IntegerRelation::from_operator(&BinaryOperator::Less)?;
                return Some(verify_partitioned_call_return(
                    producer, returned, domain, false, PartitionedProofGoal::Literal(less, min), Some(work),
                )?.failure);
            }
            Self::Payload { slot, facts } => {
                let equal = IntegerRelation::from_operator(&BinaryOperator::Equal)?;
                for (leaf, payload) in facts.iter() {
                    let cost = leaf.interval_count().saturating_add(domain.interval_count()).saturating_add(1);
                    charge_call_work(work, cost)?;
                    let active = intersect(domain, leaf);
                    if active.is_empty() { continue; }
                    let goal = match payload.get(*slot)? {
                        Payload::Literal(value) => PartitionedProofGoal::Literal(equal, value),
                        Payload::Entry(_) => PartitionedProofGoal::EntryEquality(0),
                    };
                    let failure = verify_partitioned_call_return(producer, returned, &active, false, goal, Some(work))?.failure;
                    if failure.is_some() { return Some(failure); }
                }
                return Some(None);
            }
        };
        Some(verify_partitioned_call_return(producer, returned, domain, false, goal, Some(work))?.failure)
    }

}

enum Condition {
    Boolean(bool),
    Partition { yes: IntegerSet, no: IntegerSet },
    Integer { operator: BinaryOperator, relation: IntegerRelation, bound: BigInt },
}

impl Condition {
    fn holds(&self, input: &BigInt) -> bool {
        match self {
            Self::Boolean(value) => *value,
            Self::Partition { yes, .. } => yes.contains(input),
            Self::Integer { relation, bound, .. } => relation.accepts(input.cmp(bound)),
        }
    }
}

impl<'a> CaseShows<'a> {
    pub(super) fn prepare(
        plan: &'a PlannedModuleProof<'a>, catalog: Option<&PublicProofCatalog<'a>>,
    ) -> Result<Self, ProjectCheck> {
        let typed = &plan.typed;
        let TypedProofGoal::Literal { operator, bound, .. } = &typed.goal else { return Err(ProjectCheck::Unsupported); };
        if typed.measure.is_some() || !supports_unary_entry_proof(typed.body, typed.result_type)
            || !typed.body.structure.checker_direct_targets.is_empty()
        {
            return Err(ProjectCheck::Unsupported);
        }
        let [input] = typed.input_names.as_slice() else { return Err(ProjectCheck::Unsupported); };
        if is_null_literal_name(input) || is_null_literal_name(&typed.output) {
            return Err(ProjectCheck::InvalidProof);
        }
        let [entry] = typed.body.boundary.checker_parameter_bindings.as_deref()
            .ok_or(ProjectCheck::Unsupported)? else { return Err(ProjectCheck::Unsupported); };
        let mut work = CompileWork::default();
        let goal = rewrite::Goal::new(operator, bound);
        let steps = if let Some(matching) = plan.variant_match {
            vec![matching.compile(plan, entry, catalog, goal, &mut work)?]
        } else {
            compile(&plan.steps, plan, entry, catalog, goal, None, &mut work)?
        };
        Ok(Self { steps, work: work.observation, has_citations: work.has_citations })
    }

    /// A unary predicate about the original entry, or its disjunction
    /// with a typed returned-value test, uses complementary preimages.
    pub(super) fn prepare_entry_show(plan: &'a PlannedModuleProof<'a>) -> Result<Option<Self>, ProjectCheck> {
        let typed = &plan.typed;
        let ([ScalarBlockItem::Expression(expression)], [true], [formal]) =
            (plan.steps.items.as_slice(), plan.steps.terminated_items.as_slice(), typed.input_names.as_slice())
        else { return Ok(None); };
        if typed.measure.is_some() || !matches!(typed.goal, TypedProofGoal::Literal { .. })
            || !supports_unary_entry_proof(typed.body, typed.result_type)
            || !typed.body.structure.checker_direct_targets.is_empty()
        { return Ok(None); }
        let Ok(claim) = proof_show_expression(&plan.steps.items[0], true) else { return Ok(None); };
        let refers_entry = |predicate: &ScalarExpression| IntegerComparison::from_expression(predicate)
            .is_some_and(|comparison| comparison.name == formal);
        let (entry_term, alternative) = if refers_entry(claim) {
            (claim, None)
        } else if let ScalarExpression::Binary { operator: BinaryOperator::Or, left, right, .. } = claim {
            if refers_entry(left) { (left.as_ref(), Some(right.as_ref())) }
            else if refers_entry(right) { (right.as_ref(), Some(left.as_ref())) }
            else { return Ok(None); }
        } else { return Ok(None); };
        if is_null_literal_name(formal) || is_null_literal_name(&typed.output) {
            return Err(ProjectCheck::InvalidProof);
        }
        let [entry] = typed.body.boundary.checker_parameter_bindings.as_deref()
            .ok_or(ProjectCheck::Unsupported)? else { return Err(ProjectCheck::Unsupported); };
        let alternative = if let Some(alternative) = alternative {
            let comparison = IntegerComparison::from_expression(alternative).ok_or(ProjectCheck::Unsupported)?;
            let (_, relation, bound) = checked_literal_output_goal_borrowed(
                comparison, &typed.output, &typed.input_names, typed.result_type,
            )?;
            Claim::Literal(relation, bound)
        } else {
            Claim::False
        };
        let mut work = CompileWork::default();
        let condition = compile_condition(entry_term, plan, entry, &mut work)?;
        charge_call_work(&mut work.observation, 2).ok_or(ProjectCheck::Unsupported)?;
        let span = super::super::typecheck::expression_span(expression);
        Ok(Some(Self {
            steps: vec![Step::Split(condition, Vec::new(), vec![Step::Show(span, alternative)])],
            work: work.observation, has_citations: false,
        }))
    }

    pub(super) fn work(&self) -> usize { self.work }

    pub(super) fn has_citations(&self) -> bool { self.has_citations }

    pub(super) fn check_actual(
        &self, input: &BigInt, returned: &BigInt, cite: impl Fn(u32) -> Option<Citation<()>>,
    ) -> Option<Verdict<ByteSpan>> {
        let mut pending = vec![self.steps.as_slice()];
        while let Some(steps) = pending.pop() {
            let Some((head, rest)) = steps.split_first() else { continue; };
            if !rest.is_empty() { pending.push(rest); }
            match head {
                Step::Show(span, claim) => {
                    if !claim.holds(input, returned)? { return Some(Verdict::Refuted(*span)); }
                }
                Step::Use { declaration, span, .. } => match cite(*declaration)? {
                    Citation::Established => {}
                    Citation::FailedPeer => return Some(Verdict::Blocked),
                    Citation::Outside(()) => return Some(Verdict::Refuted(*span)),
                },
                Step::Split(condition, yes, no) =>
                    pending.push(if condition.holds(input) { yes } else { no }),
                Step::Match(arms) => {
                    let (_, branch) = arms.iter().find(|(domain, _)| domain.contains(input))?;
                    pending.push(branch);
                }
            }
        }
        Some(Verdict::Established)
    }

    pub(super) fn check_partitions<'body>(
        &self, producer: &'body FunctionCallSites, returned: &ActualCallResult, domain: &IntegerSet, work: &mut usize,
        mut cite: impl FnMut(u32, &IntegerSet, &mut usize) -> Option<Citation<BigInt>>,
    ) -> Option<Verdict<(SymbolicLiteralFailure<'body>, ByteSpan)>> {
        check_partitions(&self.steps, producer, returned, domain, work, &mut cite)
    }
}

// A child sees only preceding direct shows and authenticated uses from
// its own and enclosing blocks, never facts from a sibling branch.
fn establishes<'step, 'a: 'step>(
    scopes: impl Iterator<Item = &'step [Step<'a>]>,
    premise: &rewrite::Premise<'_>, work: &mut usize,
) -> Result<bool, ProjectCheck> {
    for steps in scopes {
        charge_call_work(work, 1).ok_or(ProjectCheck::Unsupported)?;
        for step in steps.iter().rev() {
            charge_call_work(work, 1).ok_or(ProjectCheck::Unsupported)?;
            if match step {
                Step::Show(_, claim) => claim.supplies(premise),
                Step::Use { equality, .. } => matches!(premise, rewrite::Premise::Literal(value) if value == equality),
                Step::Split(..) | Step::Match(..) => false,
            } { return Ok(true); }
        }
    }
    Ok(false)
}

#[derive(Default)]
struct CompileWork {
    preparation: usize,
    observation: usize,
    has_citations: bool,
}

pub(super) fn match_error(error: MatchError) -> ProjectCheck {
    if error.invalid { ProjectCheck::InvalidProof } else { ProjectCheck::Unsupported }
}

impl AuthoredMatch {
    fn compile<'a>(
        &'a self, plan: &'a PlannedModuleProof<'a>, entry: &ReferenceBindingId,
        catalog: Option<&PublicProofCatalog<'a>>, goal: rewrite::Goal<'a>, work: &mut CompileWork,
    ) -> Result<Step<'a>, ProjectCheck> {
        let owner = plan.typed.target;
        if &owner.source != plan.proof_source { return Err(ProjectCheck::Unsupported); }
        let [parameter] = plan.typed.body.boundary.parameters.as_slice() else { return Err(ProjectCheck::Unsupported); };
        let universe = IntegerSet::from_type(&parameter.ty).ok_or(ProjectCheck::Unsupported)?;
        let [input] = plan.typed.input_names.as_slice() else { return Err(ProjectCheck::Unsupported); };
        let matching = self.resolve(plan.proof_source, &owner.enums,
            &|name, ty| name == input && ty == &parameter.ty, &mut work.preparation).map_err(match_error)?;
        let mut selector = SelectorCompiler { plan, entry, domains: HashMap::new(), work };
        selector.visit(&matching.selector, universe)?;
        let mut domains = selector.domains;
        let mut arms = Vec::with_capacity(matching.arms.len());
        for arm in matching.arms {
            let (domain, facts) = domains.remove(&arm.tag).unwrap_or_default();
            let mut binders = HashMap::new();
            for (slot, (name, ty)) in arm.binders.into_iter().enumerate() {
                if is_null_literal_name(name) || name == input || name == plan.typed.output
                    || binders.insert(name, (slot, ty)).is_some()
                {
                    return Err(ProjectCheck::InvalidProof);
                }
            }
            let binding = ArmPayload::prepare(binders, facts, work)?;
            charge_call_work(&mut work.observation, domain.interval_count().checked_add(1)
                .ok_or(ProjectCheck::Unsupported)?).ok_or(ProjectCheck::Unsupported)?;
            arms.push((domain, compile(arm.body, plan, entry, catalog, goal.clone(), Some(&binding), work)?));
        }
        if !domains.is_empty() { return Err(ProjectCheck::InvalidProof); }
        Ok(Step::Match(arms))
    }
}

// Resolve a single enum declaration, then partition the authenticated unary
// input by the selected canonical variant tag. Tags never stand for proof
// integers and are not transferred into the ordinary evaluator.
struct SelectorCompiler<'a, 'w> {
    plan: &'a PlannedModuleProof<'a>,
    entry: &'a ReferenceBindingId,
    domains: HashMap<u32, (IntegerSet, PayloadFacts)>,
    work: &'w mut CompileWork,
}

impl SelectorCompiler<'_, '_> {
    fn visit(&mut self, selector: &Selector<'_>, domain: IntegerSet) -> Result<(), ProjectCheck> {
        let mut pending = vec![(selector, domain)];
        while let Some((selector, domain)) = pending.pop() {
            charge_call_work(&mut self.work.preparation, 1).ok_or(ProjectCheck::Unsupported)?;
            match selector {
                Selector::Variant { tag, payload, .. } => {
                    let (previous, facts) = self.domains.entry(*tag).or_default();
                    let cost = previous.interval_count().checked_add(domain.interval_count())
                        .and_then(|cost| cost.checked_add(payload.len())).ok_or(ProjectCheck::Unsupported)?;
                    charge_call_work(&mut self.work.preparation, cost).ok_or(ProjectCheck::Unsupported)?;
                    // Retain facts only for variants with payloads. Keep an empty
                    // leaf's type information for static validation and metering.
                    if !payload.is_empty() {
                        charge_call_work(&mut self.work.preparation, domain.interval_count().checked_add(1)
                            .ok_or(ProjectCheck::Unsupported)?).ok_or(ProjectCheck::Unsupported)?;
                        facts.push((domain.clone(), payload.clone()));
                    }
                    *previous = std::mem::take(previous).join(domain);
                }
                Selector::If { condition, then_branch, else_branch } => {
                    let guard = compile_condition(condition, self.plan, self.entry, self.work)?;
                    let (yes, no) = match guard {
                        Condition::Boolean(true) => (domain, IntegerSet::default()),
                        Condition::Boolean(false) => (IntegerSet::default(), domain),
                        Condition::Integer { relation, bound, .. } => {
                            charge_call_work(&mut self.work.preparation, domain.interval_count()).ok_or(ProjectCheck::Unsupported)?;
                            domain.split_relation(relation, &bound)
                        }
                        Condition::Partition { yes, no } => {
                            let cost = domain.interval_count().checked_mul(2)
                                .and_then(|cost| cost.checked_add(yes.interval_count()))
                                .and_then(|cost| cost.checked_add(no.interval_count())).ok_or(ProjectCheck::Unsupported)?;
                            charge_call_work(&mut self.work.preparation, cost).ok_or(ProjectCheck::Unsupported)?;
                            (intersect(&domain, &yes), intersect(&domain, &no))
                        }
                    };
                    // All selectors must resolve to the same declaration even
                    // when an arm of the selector is statically unreachable.
                    pending.push((else_branch, no));
                    pending.push((then_branch, yes));
                }
            }
        }
        Ok(())
    }
}

fn compile_condition(
    expression: &ScalarExpression, plan: &PlannedModuleProof<'_>, entry: &ReferenceBindingId,
    work: &mut CompileWork,
) -> Result<Condition, ProjectCheck> {
    let typed = &plan.typed;
    let leaf = |expression: &ScalarExpression| {
        match proof_input_condition::<true>(expression, &typed.input_names, typed.body, false)? {
            CheckerPredicate::Boolean(value) => Ok(Condition::Boolean(value)),
            CheckerPredicate::Integer(guard) if &guard.binding == entry => {
                let relation = IntegerRelation::from_operator(&guard.operator).ok_or(ProjectCheck::Unsupported)?;
                Ok(Condition::Integer { operator: guard.operator, relation, bound: guard.bound })
            }
            _ => Err(ProjectCheck::Unsupported),
        }
    };
    if !matches!(expression, ScalarExpression::Unary { operator: UnaryOperator::LogicalNot, .. }
        | ScalarExpression::Binary { operator: BinaryOperator::And | BinaryOperator::Or, .. })
    {
        return leaf(expression);
    }
    let [parameter] = typed.body.boundary.parameters.as_slice() else { return Err(ProjectCheck::Unsupported); };
    let universe = IntegerSet::from_type(&parameter.ty).ok_or(ProjectCheck::Unsupported)?;
    let (yes, no) = compile_partition(expression, &universe, &leaf, &mut work.preparation)?;
    charge_call_work(&mut work.observation, yes.interval_count()).ok_or(ProjectCheck::Unsupported)?;
    Ok(Condition::Partition { yes, no })
}

fn intersect(left: &IntegerSet, right: &IntegerSet) -> IntegerSet {
    match left.intersection(right) {
        IntegerIntersection::Unchanged => left.clone(),
        IntegerIntersection::Empty => IntegerSet::default(),
        IntegerIntersection::Changed(result) => result,
    }
}

// Both sides describe the same typed universe. Boolean operations combine
// exact complementary domains, not independent approximations of truth.
fn compile_partition(
    expression: &ScalarExpression, universe: &IntegerSet,
    leaf: &impl Fn(&ScalarExpression) -> Result<Condition, ProjectCheck>,
    work: &mut usize,
) -> Result<(IntegerSet, IntegerSet), ProjectCheck> {
    enum Task<'a> {
        Visit(&'a ScalarExpression),
        Negate,
        Combine(bool),
    }
    let mut pending = vec![Task::Visit(expression)];
    let mut domains: Vec<(IntegerSet, IntegerSet)> = Vec::new();
    while let Some(task) = pending.pop() {
        let result = match task {
            Task::Visit(expression) => {
                charge_call_work(work, 1).ok_or(ProjectCheck::Unsupported)?;
                match expression {
                    ScalarExpression::Unary { operator: UnaryOperator::LogicalNot, operand, .. } => {
                        pending.extend([Task::Negate, Task::Visit(operand)]);
                        continue;
                    }
                    ScalarExpression::Binary {
                        operator: operator @ (BinaryOperator::And | BinaryOperator::Or), left, right, ..
                    } => {
                        // Validate both sides even if one is unreachable.
                        pending.extend([Task::Combine(*operator == BinaryOperator::And),
                            Task::Visit(right), Task::Visit(left)]);
                        continue;
                    }
                    _ => match leaf(expression)? {
                        Condition::Boolean(true) => (universe.clone(), IntegerSet::default()),
                        Condition::Boolean(false) => (IntegerSet::default(), universe.clone()),
                        Condition::Integer { relation, bound, .. } => universe.split_relation(relation, &bound),
                        Condition::Partition { .. } => return Err(ProjectCheck::Unsupported),
                    },
                }
            }
            Task::Negate => {
                let (yes, no) = domains.pop().ok_or(ProjectCheck::InvalidProof)?;
                (no, yes)
            }
            Task::Combine(and) => {
                let (right_yes, right_no) = domains.pop().ok_or(ProjectCheck::InvalidProof)?;
                let (left_yes, left_no) = domains.pop().ok_or(ProjectCheck::InvalidProof)?;
                for set in [&left_yes, &left_no, &right_yes, &right_no] {
                    charge_call_work(work, set.interval_count()).ok_or(ProjectCheck::Unsupported)?;
                }
                if and {
                    (intersect(&left_yes, &right_yes), left_no.join(right_no))
                } else {
                    (left_yes.join(right_yes), intersect(&left_no, &right_no))
                }
            }
        };
        domains.push(result);
    }
    if domains.len() == 1 { domains.pop().ok_or(ProjectCheck::InvalidProof) }
    else { Err(ProjectCheck::InvalidProof) }
}

struct ArmPayload<'a> {
    binders: HashMap<&'a str, (usize, &'a ScalarType)>,
    facts: Rc<PayloadFacts>,
    uniform: Vec<bool>,
    mixed_observation_cost: usize,
}

impl<'a> ArmPayload<'a> {
    fn prepare(binders: HashMap<&'a str, (usize, &'a ScalarType)>, facts: PayloadFacts,
        work: &mut CompileWork,
    ) -> Result<Self, ProjectCheck> {
        let mut uniform = vec![true; binders.len()];
        let mut mixed_observation_cost = 0usize;
        if let Some((_, first)) = facts.first() {
            if first.len() != uniform.len() { return Err(ProjectCheck::Unsupported); }
            for (domain, values) in &facts {
                if values.len() != uniform.len() { return Err(ProjectCheck::Unsupported); }
                charge_call_work(&mut work.preparation, values.len().checked_add(1)
                    .ok_or(ProjectCheck::Unsupported)?).ok_or(ProjectCheck::Unsupported)?;
                for ((is_uniform, initial), value) in uniform.iter_mut().zip(first).zip(values) {
                    *is_uniform &= initial == value;
                }
                mixed_observation_cost = mixed_observation_cost.checked_add(domain.interval_count())
                    .and_then(|cost| cost.checked_add(1)).ok_or(ProjectCheck::Unsupported)?;
            }
        }
        Ok(Self { binders, facts: Rc::new(facts), uniform, mixed_observation_cost })
    }
}

fn arm_payload_claim(payload: &ArmPayload<'_>, expression: &ScalarExpression, output: &str,
    result_type: &ScalarType, work: &mut CompileWork,
) -> Result<Option<Claim<'static>>, ProjectCheck> {
    let ScalarExpression::Binary { operator: BinaryOperator::Equal, left, right, .. } = expression else {
        return Ok(None);
    };
    let (ScalarExpression::Name { name: lhs, .. }, ScalarExpression::Name { name: rhs, .. }) =
        (left.as_ref(), right.as_ref()) else { return Ok(None); };
    let binder = if lhs == output { rhs } else if rhs == output { lhs } else { return Ok(None); };
    let Some(&(slot, ty)) = payload.binders.get(binder.as_str()) else { return Ok(None); };
    if result_type != ty { return Err(ProjectCheck::InvalidProof); }
    // Entry atoms already checked against the only sealed original formal
    // and the declared slot. Equality additionally requires this result type.
    let uniform = payload.uniform.get(slot).copied().ok_or(ProjectCheck::Unsupported)?
        .then(|| payload.facts.first().and_then(|(_, values)| values.get(slot))).flatten();
    let claim = match uniform {
        Some(Payload::Literal(value)) => Claim::Literal(IntegerRelation::from_operator(&BinaryOperator::Equal)
            .ok_or(ProjectCheck::Unsupported)?, Cow::Owned(value.clone())),
        Some(Payload::Entry(_)) => Claim::Entry,
        None => {
            charge_call_work(&mut work.observation, payload.mixed_observation_cost)
                .ok_or(ProjectCheck::Unsupported)?;
            Claim::Payload { slot, facts: Rc::clone(&payload.facts) }
        }
    };
    Ok(Some(claim))
}

fn compile<'a>(
    block: &'a ScalarBlock, plan: &'a PlannedModuleProof<'a>, entry: &ReferenceBindingId,
    catalog: Option<&PublicProofCatalog<'a>>, goal: rewrite::Goal<'a>,
    payload: Option<&ArmPayload<'_>>, work: &mut CompileWork,
) -> Result<Vec<Step<'a>>, ProjectCheck> {
    enum Await<'a> {
        Then { condition: Condition, alternative: Option<&'a ScalarBlock> },
        Else { condition: Condition, yes: Vec<Step<'a>> },
    }
    struct Block<'a> {
        source: &'a ScalarBlock,
        next: usize,
        goal: rewrite::Goal<'a>,
        steps: Vec<Step<'a>>,
        awaiting: Option<Await<'a>>,
    }
    impl<'a> Block<'a> {
        fn prepare(source: &'a ScalarBlock, goal: rewrite::Goal<'a>, work: &mut CompileWork) -> Result<Self, ProjectCheck> {
            if source.terminated_items.len() != source.items.len() { return Err(ProjectCheck::Unsupported); }
            charge_call_work(&mut work.preparation, source.items.len().saturating_add(1)).ok_or(ProjectCheck::Unsupported)?;
            charge_call_work(&mut work.observation, 1).ok_or(ProjectCheck::Unsupported)?;
            Ok(Self { source, next: 0, goal, steps: Vec::with_capacity(source.items.len()), awaiting: None })
        }
        fn push(&mut self, step: Step<'a>, work: &mut CompileWork) -> Result<(), ProjectCheck> {
            charge_call_work(&mut work.observation, 1).ok_or(ProjectCheck::Unsupported)?;
            self.steps.push(step);
            Ok(())
        }
    }

    let typed = &plan.typed;
    let mut frames = vec![Block::prepare(block, goal, work)?];
    loop {
        let active = frames.last().ok_or(ProjectCheck::Unsupported)?;
        if active.next == active.source.items.len() {
            let complete = frames.pop().ok_or(ProjectCheck::Unsupported)?.steps;
            let Some(parent) = frames.last_mut() else { return Ok(complete); };
            match parent.awaiting.take().ok_or(ProjectCheck::Unsupported)? {
                Await::Then { condition, alternative: Some(alternative) } => {
                    parent.awaiting = Some(Await::Else { condition, yes: complete });
                    let alternative = Block::prepare(alternative, parent.goal.clone(), work)?;
                    frames.push(alternative);
                }
                Await::Then { condition, alternative: None } =>
                    parent.push(Step::Split(condition, complete, Vec::new()), work)?,
                Await::Else { condition, yes } =>
                    parent.push(Step::Split(condition, yes, complete), work)?,
            }
            continue;
        }
        let (active, enclosing) = frames.split_last_mut().ok_or(ProjectCheck::Unsupported)?;
        let item = &active.source.items[active.next];
        let terminated = active.source.terminated_items[active.next];
        active.next += 1;
        if let Some((equation, context)) = rewrite::arguments(item) {
            if !terminated { return Err(ProjectCheck::Unsupported); }
            let [formal] = typed.input_names.as_slice() else { return Err(ProjectCheck::Unsupported); };
            let visible = || std::iter::once(active.steps.as_slice()).chain(enclosing.iter().rev().map(|scope| scope.steps.as_slice()));
            active.goal.apply(equation, context, &typed.output, typed.result_type, Some(formal), |premise| {
                establishes(visible(), &premise, &mut work.preparation)
            })?;
            continue;
        }

        let children = match item {
            ScalarBlockItem::Expression(ScalarExpression::If { condition, then_branch, else_branch, .. }) =>
                Some((condition.as_ref(), then_branch, Some(else_branch))),
            ScalarBlockItem::Expression(ScalarExpression::UnitIf { condition, then_branch, .. }) =>
                Some((condition.as_ref(), then_branch, None)),
            _ => None,
        };
        if let Some((predicate, then_branch, alternative)) = children {
            let condition = compile_condition(predicate, plan, entry, work)?;
            active.awaiting = Some(Await::Then { condition, alternative });
            let child = Block::prepare(then_branch, active.goal.clone(), work)?;
            frames.push(child);
            continue;
        }
        let cited = terminated.then(|| plan.peer_use_step(item)).flatten();
        let step = match item {
            _ if cited.is_some() => {
                let name = cited.ok_or(ProjectCheck::Unsupported)?;
                let peer = catalog.and_then(|catalog| catalog.resolve(plan.proof_source, name))
                    .ok_or(ProjectCheck::Unsupported)?;
                let (relation, equality) = peer.peer_literal_goal().ok_or(ProjectCheck::Unsupported)?;
                charge_call_work(&mut work.preparation, 1).ok_or(ProjectCheck::Unsupported)?;
                if !plan.same_peer_target(peer)
                    || Some(relation) != IntegerRelation::from_operator(&BinaryOperator::Equal)
                {
                    return Err(ProjectCheck::Unsupported);
                }
                work.has_citations = true;
                let ScalarBlockItem::Expression(expression)=item else {return Err(ProjectCheck::Unsupported);};
                Step::Use { declaration: wosy_syntax::byte_span(peer.proof).start, equality,
                    span: super::super::typecheck::expression_span(expression) }
            }
            ScalarBlockItem::Expression(expression) => {
                let claim = proof_show_expression(item, terminated)?;
                let (output, names, ty) = (&typed.output, &typed.input_names, typed.result_type);
                let payload_claim = payload.map(|payload| arm_payload_claim(payload, claim, output, ty, work))
                    .transpose()?.flatten();
                let claim = if let Some(claim) = payload_claim {
                    claim
                } else if let Some(comparison) = IntegerComparison::from_expression(claim) {
                    let (_, relation, bound) = checked_literal_output_goal_borrowed(comparison, output, names, ty)?;
                    Claim::Literal(relation, bound)
                } else if let Some(old) = checked_old_output_relation(claim, output, names, typed.body, ty) {
                    let (slot, relation) = old?;
                    if slot != 0 || Some(relation) != IntegerRelation::from_operator(&BinaryOperator::Equal) {
                        return Err(ProjectCheck::Unsupported);
                    }
                    Claim::Entry
                } else {
                    let [formal] = names.as_slice() else { return Err(ProjectCheck::Unsupported); };
                    if !matches!(claim, ScalarExpression::Binary { operator: BinaryOperator::Equal, left, right, .. }
                        if matches!(left.as_ref(), ScalarExpression::Name { name, .. } if name == output)
                        && matches!(right.as_ref(), ScalarExpression::Name { name, .. } if name == formal))
                    {
                        return Err(ProjectCheck::Unsupported);
                    }
                    Claim::Entry
                };
                Step::Show(super::super::typecheck::expression_span(expression), claim)
            }
            _ => return Err(ProjectCheck::Unsupported),
        };
        active.push(step, work)?;
    }
}

fn check_partitions<'body>(
    steps: &[Step<'_>], producer: &'body FunctionCallSites, returned: &ActualCallResult,
    domain: &IntegerSet, work: &mut usize, cite: &mut impl FnMut(u32, &IntegerSet, &mut usize) -> Option<Citation<BigInt>>,
) -> Option<Verdict<(SymbolicLiteralFailure<'body>, ByteSpan)>> {
    #[derive(Clone)]
    enum Domain<'a> {
        Borrowed(&'a IntegerSet),
        Owned(Rc<IntegerSet>),
    }
    impl Domain<'_> {
        fn read(&self) -> &IntegerSet {
            match self { Self::Borrowed(original) => original, Self::Owned(set) => set.as_ref() }
        }
    }
    enum Frame<'plan, 'step, 'domain> {
        Steps(&'step [Step<'plan>], Domain<'domain>),
        Match(&'step [(IntegerSet, Vec<Step<'plan>>)], Domain<'domain>),
        Region(&'step [Step<'plan>], &'step IntegerSet, Domain<'domain>),
    }
    let mut pending = vec![Frame::Steps(steps, Domain::Borrowed(domain))];
    while let Some(frame) = pending.pop() {
        match frame {
            Frame::Match(arms, domain) => {
                let Some(((region, steps), rest)) = arms.split_first() else { continue; };
                if !rest.is_empty() { pending.push(Frame::Match(rest, domain.clone())); }
                pending.push(Frame::Region(steps, region, domain));
            }
            Frame::Region(steps, region, domain) => {
                let domain = domain.read();
                let cost = domain.interval_count().saturating_add(region.interval_count()).saturating_add(1);
                charge_call_work(work, cost)?;
                let active = intersect(domain, region);
                pending.push(Frame::Steps(steps, Domain::Owned(Rc::new(active))));
            }
            Frame::Steps(steps, domain) => {
                if domain.read().is_empty() { continue; }
                let Some((head, rest)) = steps.split_first() else { continue; };
                if !rest.is_empty() { pending.push(Frame::Steps(rest, domain.clone())); }
                charge_call_work(work, 1)?;
                match head {
                    Step::Show(span, claim) => {
                        if let Some(failure) = claim.verify(producer, returned, domain.read(), work)? {
                            return Some(Verdict::Refuted((failure, *span)));
                        }
                    }
                    Step::Use { declaration, span, .. } => match cite(*declaration, domain.read(), work)? {
                        Citation::Established => {}
                        Citation::FailedPeer => return Some(Verdict::Blocked),
                        Citation::Outside(witness) => {
                            if !domain.read().contains(&witness) {return None;}
                            let failure=Claim::False.verify(producer,returned,&IntegerSet::singleton(&witness),work)??;
                            return Some(Verdict::Refuted((failure,*span)));
                        }
                    },
                    Step::Match(arms) => pending.push(Frame::Match(arms, domain)),
                    Step::Split(Condition::Boolean(guard), yes, no) =>
                        pending.push(Frame::Steps(if *guard { yes } else { no }, domain)),
                    Step::Split(Condition::Partition { yes: positive, no: negative }, yes, no) => {
                        pending.push(Frame::Region(no, negative, domain.clone()));
                        pending.push(Frame::Region(yes, positive, domain));
                    }
                    Step::Split(Condition::Integer { operator, bound, .. }, yes, no) => {
                        let domain = domain.read();
                        charge_call_work(work, domain.interval_count())?;
                        let (admitted, excluded) = domain.split(operator, bound)?;
                        pending.push(Frame::Steps(no, Domain::Owned(Rc::new(excluded))));
                        pending.push(Frame::Steps(yes, Domain::Owned(Rc::new(admitted))));
                    }
                };
            }
        }
    }
    Some(Verdict::Established)
}
