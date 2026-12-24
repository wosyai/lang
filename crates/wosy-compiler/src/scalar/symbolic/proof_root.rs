//! Narrow compiler-internal driver for directly established concrete root
//! proofs. It does not issue Check results or provide reusable summaries.
//! Other proof rules remain the full driver's responsibility.

mod inventory;

use crate::proof_kernel::{ProofEngine, ProofUse, VerifiedDerivation};
use crate::{
    verify_prepared_returning, ObservedReturn, PreparedProofArm, PreparedProofEngine,
    PreparedProofFailure, PreparedProofInstance, PreparedProofPlan, PreparedProofRule,
    restrict_proof_domain, ProofDomainEngine, ProofDomainFailure, ProofReadPhase, ReturnClosure, SemanticLookup,
};
use super::{ActivationId, EvaluationIds, ExecutionPartition, PathCondition, PlaceObservations, PreparedExecution, Value};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RootProofReadFailure {
    Unsupported,
    Unavailable,
    Inconclusive,
    WitnessDomainNotEstablished,
    WitnessPredicateNotEstablished,
}

#[derive(Clone)]
pub(super) struct ObservedProofLocals {
    witness: Option<(wosy_syntax::ByteSpan, Value)>,
    arms: Vec<(wosy_syntax::ByteSpan, std::sync::Arc<[Value]>)>,
    pub(super) observations: PlaceObservations,
}

impl ObservedProofLocals {
    pub(super) fn input(&self, slot: &crate::PreparedProofInput) -> Option<&Value> {
        match slot {
            crate::PreparedProofInput::Existential(binder) => self.witness.as_ref()
                .filter(|(span, _)| span == binder).map(|(_, value)| value),
            crate::PreparedProofInput::MatchPayload { arm, position } => self.arms.iter().rev()
                .find(|(span, _)| span == arm)?.1.get(*position),
            _ => None,
        }
    }
}

#[derive(Clone)]
enum RootGoal {
    Term(usize),
    NegatedCase(usize),
    Variant { term: usize, tag: u32, span: wosy_syntax::ByteSpan, arity: usize },
    WitnessDomain(Option<usize>),
    WitnessPredicate(usize),
    RewrittenBool { equality: usize, context: usize, side: crate::RewriteOperand, partial: bool },
    Unsupported,
}

#[derive(Clone)]
pub(super) struct RootProofRow {
    index: usize,
    path: PathCondition,
    universals: Vec<Value>,
    locals: Option<ObservedProofLocals>,
    rewrite_pair: Option<(usize, [Value; 2])>,
}

impl RootProofRow {
    pub(super) fn region_domain(&self) -> (usize, &PathCondition, &[Value], Option<&PlaceObservations>) {
        (self.index, &self.path, &self.universals, self.locals.as_ref().map(|l| &l.observations))
    }
}

struct RootProofEngine<'a, 'p> {
    evaluator: &'a mut PreparedExecution<'p>,
    execution: &'a ExecutionPartition,
    owner: &'a PreparedProofInstance,
    activation: &'a ActivationId,
    drained_child: Option<&'a super::ObservedCall>,
    ids: &'a mut EvaluationIds,
}

impl RootProofEngine<'_, '_> {
    // Classify a fragment of Prepare's typed graph, not its result. Only
    // the existing region evaluator chooses the arm or computes a value.
    // A statement, unresolved type or unmodelled observer does not qualify.
    fn scalar_tree(&self, expression: &crate::ProofTypedNode, context: bool, partial: &mut bool) -> bool {
        use crate::{ProofTypedForm as F, PreparedProofInput as I, SemanticOperation as Op, SemanticPrimitive as P};
        let mut todo = vec![expression];
        while let Some(node) = todo.pop() {
            match &node.form {
                F::Core {
                    operation: crate::CoreOperationId::DivTrunc | crate::CoreOperationId::Rem |
                        crate::CoreOperationId::AddWrapping | crate::CoreOperationId::SubWrapping |
                        crate::CoreOperationId::MulWrapping,
                    operands, ..
                } => {
                    let [a,b] = operands.as_slice() else { return false; };
                    // Equality operands already have a closed execution receipt.
                    // For arithmetic in a *context*, demand both actual
                    // transport probes, including their full coverage.
                    if context { *partial = true; }
                    todo.extend([a,b]);
                }
                F::Core { operation: crate::CoreOperationId::IntTrunc | crate::CoreOperationId::IntExtend, operands, .. } => {
                    let [value] = operands.as_slice() else { return false; };
                    // The typed numeric core determines the destination
                    // width and signedness. Use the prepared region's value.
                    if context { *partial = true; }
                    todo.push(value);
                }
                F::ExpressionBlock { unsafe_context: false, terminated, expressions } =>
                    match (terminated.as_slice(), expressions.as_slice()) {
                        ([false], [only]) => todo.push(only),
                        _ => return false,
                    },
                F::Apply { operation, operands } => match (operation, operands.as_slice()) {
                    (Op::SelectValue, [guard, yes, no]) => todo.extend([guard, yes, no]),
                    (Op::Binary(crate::BinaryOperator::Equal), [left, right]) => todo.extend([left, right]),
                    (Op::Binary(crate::BinaryOperator::Less | crate::BinaryOperator::LessEqual |
                        crate::BinaryOperator::Greater | crate::BinaryOperator::GreaterEqual |
                        crate::BinaryOperator::NotEqual), [left, right]) => {
                        // Only total integer comparisons. Let the prepared evaluator
                        // establish both truth partitions rather than interpreting
                        // the relation or assuming an abstract value is comparable.
                        let p = self.evaluator.prepared;
                        let integer = |n: &crate::ProofTypedNode| matches!(
                            n.ty.as_ref().and_then(|ty| p.semantic_modules().resolve_bound_type(p.project(), ty, &[])),
                            Some(crate::SemanticType::Primitive(P::I8 | P::I16 | P::I32 | P::I64 | P::I128
                                | P::U8 | P::U16 | P::U32 | P::U64 | P::U128)));
                        if !integer(left) || !integer(right) { return false; }
                        if context { *partial = true; }
                        todo.extend([left, right]);
                    }
                    (Op::Unary(crate::UnaryOperator::LogicalNot), [value]) => todo.push(value),
                    (Op::Binary(crate::BinaryOperator::And | crate::BinaryOperator::Or), [left, right]) => {
                        // Classify both operands, but never read the right operand
                        // here: only the executable short-circuit edge demands it.
                        if context { *partial = true; }
                        todo.extend([left, right]);
                    }
                    _ => return false,
                },
                F::Bound(I::CallInput(_) | I::CallOutput(_) | I::Universal(_) | I::RewriteHole)
                | F::Constant(crate::SemanticConstant::Boolean(_) | crate::SemanticConstant::Integer(_)) => {
                    if !context && matches!(node.form, F::Bound(I::RewriteHole)) { return false; }
                    let p = self.evaluator.prepared;
                    let ty = node.ty.as_ref().and_then(|ty| p.semantic_modules().resolve_bound_type(p.project(), ty, &[]));
                    if !matches!(ty, Some(crate::SemanticType::Primitive(P::Bool | P::I8 | P::I16 | P::I32 | P::I64 | P::I128
                        | P::U8 | P::U16 | P::U32 | P::U64 | P::U128))) { return false; }
                }
                _ => return false,
            }
        }
        true
    }

    // Both truth partitions are actual outcomes of the lowered context. A
    // missing, failing or incompletely covered read cannot authorize transport.
    fn context_truth(&mut self, row: &RootProofRow, context: usize, hole: &Value)
        -> Result<[Vec<PathCondition>; 2], RootProofReadFailure>
    {
        use RootProofReadFailure as F;
        let read = self.evaluator.read_rewrite_context(self.execution, self.owner, self.activation,
            context, row, hole, self.ids).ok_or(F::Unavailable)?;
        if !read.pending.is_empty() || !read.terminal_paths.is_empty() || !read.contract_failures.is_empty()
            || !read.observation_effects.is_empty() || !read.parameter_diagnostics.is_empty() || !read.narrow_discards.is_empty()
            || !read.deferred_cycles.is_empty() || !read.conditional_returns.is_empty() || !read.calls.is_empty()
            || read.returns.is_empty() { return Err(F::Inconclusive); }
        let mut truth = [Vec::new(), Vec::new()];
        for r in read.returns {
            let [Value::Bool(value)] = r.outputs.as_slice() else { return Err(F::Inconclusive); };
            if !row.path.covers(&r.path) { return Err(F::Inconclusive); }
            for b in [false,true] { truth[b as usize].extend(r.path.refine(value,b)); }
        }
        if !row.path.uncovered_by(truth.iter().flatten()).is_empty()
            || truth[0].iter().any(|no| truth[1].iter().any(|yes| no.intersection(yes).is_some())) {
            return Err(F::Inconclusive);
        }
        Ok(truth)
    }

    fn observed_values(&mut self, row: &RootProofRow, term: usize, phase: ProofReadPhase)
        -> Result<Vec<(PathCondition, Value, PlaceObservations)>, RootProofReadFailure>
    {
        self.observed_partition(row, term, phase, false).map(|(closed, _)| closed)
    }

    fn observed_partition(&mut self, row: &RootProofRow, term: usize, phase: ProofReadPhase,
        retain_pending: bool)
        -> Result<(Vec<(PathCondition, Value, PlaceObservations)>, Vec<PathCondition>), RootProofReadFailure>
    {
        use RootProofReadFailure as Failure;
        let read = match self.drained_child {
            Some(call) => {
                let returned = self.execution.call_returns.get(row.index).ok_or(Failure::Unavailable)?;
                self.evaluator.partition_observed_proof_term(self.owner, &call.activation, &call.observations,
                    returned, term, phase, Some(&row.path), &row.universals, row.locals.as_ref(), self.ids)
            }
            None => self.evaluator.partition_root_proof_term_in_domain(self.execution, self.owner,
                self.activation, row.index, term, phase, Some(&row.path), &row.universals, row.locals.as_ref(), self.ids),
        };
        let SemanticLookup::Found(read) = read else { return Err(Failure::Unavailable); };
        if (!read.pending.is_empty() && (!retain_pending || !read.calls.is_empty())) || !read.terminal_paths.is_empty() || !read.observation_effects.is_empty()
            || !read.parameter_diagnostics.is_empty() || !read.narrow_discards.is_empty() || !read.contract_failures.is_empty()
            || !read.deferred_cycles.is_empty() || !read.conditional_returns.is_empty()
        {
            return Err(Failure::Inconclusive);
        }
        let mut rows = Vec::new();
        for returned in read.returns {
            let Ok([value]) = <[_; 1]>::try_from(returned.outputs) else { return Err(Failure::Inconclusive); };
            if !row.path.covers(&returned.path) { return Err(Failure::Inconclusive); }
            rows.push((returned.path, value, returned.observations));
        }
        let pending: Vec<_> = read.pending.into_iter().map(|r| r.path).collect();
        if pending.iter().any(|p| !row.path.covers(p) || rows.iter().any(|(r, _, _)| r.intersection(p).is_some()))
            || !row.path.uncovered_by(rows.iter().map(|(path, _, _)| path).chain(&pending)).is_empty() {
            return Err(Failure::Inconclusive);
        }
        Ok((rows, pending))
    }

    fn predicate_rows(&mut self, row: &RootProofRow, term: usize, phase: ProofReadPhase)
        -> Result<(Vec<RootProofRow>, Vec<RootProofRow>), RootProofReadFailure>
    {
        self.predicate_partition(row, term, phase, false).map(|(yes, no, _)| (yes, no))
    }

    fn predicate_partition(&mut self, row: &RootProofRow, term: usize, phase: ProofReadPhase,
        retain_pending: bool)
        -> Result<(Vec<RootProofRow>, Vec<RootProofRow>, bool), RootProofReadFailure>
    {
        let mut yes = Vec::new();
        let mut no = Vec::new();
        let (closed, pending) = self.observed_partition(row, term, phase, retain_pending)?;
        for (path, value, observations) in closed {
            let Value::Bool(value) = value else { return Err(RootProofReadFailure::Inconclusive); };
            // The path can mention the symbolic identity of a lazy initial
            // cell. Keep the memo that gave that read its identity; a later
            // term imports only initial observations into its own snapshot.
            let successor = |path| RootProofRow {
                path, locals: Some(ObservedProofLocals {
                    witness: row.locals.as_ref().and_then(|l| l.witness.clone()),
                    arms: row.locals.as_ref().map_or_else(Vec::new, |l| l.arms.clone()),
                    observations: observations.clone(),
                }), ..row.clone()
            };
            yes.extend(path.refine(&value, true).into_iter().map(successor));
            no.extend(path.refine(&value, false).into_iter().map(successor));
        }
        if !row.path.uncovered_by(yes.iter().chain(&no).map(|r| &r.path).chain(&pending)).is_empty() { return Err(RootProofReadFailure::Inconclusive); }
        Ok((yes, no, !pending.is_empty()))
    }
}

impl ProofDomainEngine for RootProofEngine<'_, '_> {
    type State = RootProofRow;
    type Failure = RootProofReadFailure;

    fn bind_universal(&mut self, row: RootProofRow, ordinal: usize, ty: &crate::ScalarType)
        -> Result<Vec<RootProofRow>, RootProofReadFailure>
    {
        if row.universals.len() != ordinal || self.owner.binding().quantified.get(ordinal) != Some(ty) {
            return Err(RootProofReadFailure::Unavailable);
        }
        let prepared = self.evaluator.prepared;
        let ty = prepared.semantic_modules().resolve_bound_type(prepared.project(), ty, &[])
            .ok_or(RootProofReadFailure::Unavailable)?;
        let values = self.evaluator.typed_value_partitions(&ty, &row.path, self.ids)
            .ok_or(RootProofReadFailure::Inconclusive)?;
        Ok(values.into_iter().map(|(path, value)| {
            let mut universals = row.universals.clone();
            universals.push(value);
            RootProofRow { path, universals, ..row.clone() }
        }).collect())
    }

    fn restrict(&mut self, row: RootProofRow, term: usize, phase: ProofReadPhase)
        -> Result<Vec<RootProofRow>, RootProofReadFailure>
    {
        Ok(self.predicate_rows(&row, term, phase)?.0)
    }

    fn restrict_partition(&mut self, row: RootProofRow, term: usize, phase: ProofReadPhase)
        -> Result<(Vec<Self::State>, Option<Self::Failure>), Self::Failure>
    {
        // Both direct roots and scheduler-drained leaves read the authored
        // header on the selected activation's entry/return snapshots. A
        // disjoint pending path is still an unclosed obligation for either.
        let retain = self.owner.binding().plan.as_ref().is_some_and(|plan| {
            match phase {
                ProofReadPhase::CallEntry => plan.applicability == Some(term),
                ProofReadPhase::CallReturn => plan.universal_domains.contains(&Some(term)),
            }
        });
        let (yes, _, open) = self.predicate_partition(&row, term, phase, retain)?;
        Ok((yes, open.then_some(RootProofReadFailure::Inconclusive)))
    }
}

impl ProofEngine for RootProofEngine<'_, '_> {
    type Goal = RootGoal;
    type State = RootProofRow;
    type Use = usize;
    type Rewrite = usize;
    type Witness = usize;
    // This slice consults no authorized reusable proof summaries.
    type SummaryDependency = std::convert::Infallible;
    type Failure = RootProofReadFailure;

    fn is_deferred_failure(&self, _: &RootProofReadFailure) -> bool { true }

    fn establish(&mut self, row: &RootProofRow, term: &Self::Goal) -> Result<(), RootProofReadFailure> {
        let RootGoal::Term(term) = *term else { return Err(RootProofReadFailure::Unsupported); };
        let (_, no) = self.predicate_rows(row, term, ProofReadPhase::CallReturn)?;
        no.is_empty().then_some(()).ok_or(RootProofReadFailure::Inconclusive)
    }

    fn with_established(&mut self, row: RootProofRow, _: &Self::Goal) -> RootProofRow {
        // establish_states already carried the actual successful evaluations.
        row
    }

    fn apply(&mut self, _: &RootProofRow, _: &usize) -> Result<ProofUse<Self::Goal, Self::SummaryDependency>, RootProofReadFailure> {
        Err(RootProofReadFailure::Unsupported)
    }

    fn rewrite(&mut self, current: &Self::Goal, equation: &Self::Goal, context: &usize) -> Result<Self::Goal, RootProofReadFailure> {
        let (RootGoal::Term(current), RootGoal::Term(equality)) = (current, equation) else {
            return Err(RootProofReadFailure::Unsupported);
        };
        let terms = &self.owner.binding().terms;
        let graph = |i: usize| terms.get(i).map(|t| &t.graph).ok_or(RootProofReadFailure::Unavailable);
        let (current, equation, template) = (graph(*current)?, graph(*equality)?, graph(*context)?);
        // A partial observer additionally requires both actual context reads.
        // Equality never authorizes an arbitrary call or representation read.
        let mut partial = false;
        if !self.scalar_tree(template, true, &mut partial) || !self.scalar_tree(equation, false, &mut partial) {
            return Err(RootProofReadFailure::Unsupported);
        }
        let (_, side) = crate::select_prepared_rewrite(current, equation, template, terms)
            .map_err(|_| RootProofReadFailure::Unsupported)?;
        Ok(RootGoal::RewrittenBool { equality: *equality, context: *context, side, partial })
    }

    fn validate_rewrite_transport(&mut self, row: &RootProofRow, _: &Self::Goal, rewritten: &Self::Goal)
        -> Result<std::collections::BTreeSet<Self::SummaryDependency>, RootProofReadFailure>
    {
        let RootGoal::RewrittenBool { equality, context, partial, .. } = rewritten else { return Err(RootProofReadFailure::Unsupported); };
        let (_, pair) = row.rewrite_pair.as_ref().filter(|(i, _)| i == equality).ok_or(RootProofReadFailure::Unavailable)?;
        if !matches!(pair, [Value::Bool(_), Value::Bool(_)]) && !(pair[0].is_integer() && pair[1].is_integer()) {
            return Err(RootProofReadFailure::Unsupported);
        }
        let same = row.path.observed_equality_condition(&pair[0], &pair[1]).ok_or(RootProofReadFailure::Inconclusive)?;
        if !row.path.refine(&same, false).is_empty() { return Err(RootProofReadFailure::Inconclusive); }
        if *partial {
            let a = self.context_truth(row, *context, &pair[0])?;
            let b = self.context_truth(row, *context, &pair[1])?;
            for (left, right) in a.iter().zip(&b) {
                if left.iter().any(|p| !p.uncovered_by(right.iter()).is_empty()) ||
                   right.iter().any(|p| !p.uncovered_by(left.iter()).is_empty()) {
                    return Err(RootProofReadFailure::Inconclusive);
                }
            }
        }
        Ok(Default::default())
    }

    fn witness_obligations(&mut self, _: &RootProofRow, _: &Self::Goal, _: &usize)
        -> Result<(Self::Goal, Self::Goal), RootProofReadFailure>
    {
        Err(RootProofReadFailure::Unsupported)
    }

    fn witness_cases(&mut self, row: RootProofRow, current: &RootGoal, value: &usize)
        -> Result<Vec<(RootProofRow, RootGoal, RootGoal)>, RootProofReadFailure>
    {
        use RootProofReadFailure as F;
        let RootGoal::Term(current) = *current else { return Err(F::Unsupported); };
        let binding = self.owner.binding();
        let goal = binding.terms.get(current).ok_or(F::Unavailable)?;
        let crate::ProofTypedForm::Logical(crate::ProofLogicalBinding::Existential { binder, ty, domain, predicate, .. })
            = &goal.graph.form else { return Err(F::Unsupported); };
        if binding.terms.get(*value).map(|value| &value.ty) != Some(ty) { return Err(F::Unavailable); }
        let (binder, domain, predicate) = (*binder, *domain, *predicate);
        let selected = self.observed_values(&row, *value, ProofReadPhase::CallReturn)?;
        Ok(selected.into_iter().map(|(path, value, observations)| {
            let locals = Some(ObservedProofLocals {
                witness: Some((binder, value)), arms: row.locals.as_ref().map_or_else(Vec::new, |l| l.arms.clone()),
                observations,
            });
            (RootProofRow { path, locals, ..row.clone() }, RootGoal::WitnessDomain(domain), RootGoal::WitnessPredicate(predicate))
        }).collect())
    }

    fn establish_states(&mut self, row: RootProofRow, goal: &RootGoal) -> Result<Vec<RootProofRow>, RootProofReadFailure> {
        use RootProofReadFailure as F;
        let (term, failure) = match *goal {
            RootGoal::RewrittenBool { equality, context, side, .. } => {
                let (_, pair) = row.rewrite_pair.as_ref().filter(|(i, _)| *i == equality).ok_or(F::Unavailable)?;
                let hole = &pair[match side { crate::RewriteOperand::Left => 0, crate::RewriteOperand::Right => 1 }];
                let read = self.evaluator.read_rewrite_context(self.execution, self.owner, self.activation,
                    context, &row, hole, self.ids).ok_or(F::Unavailable)?;
                if !read.pending.is_empty() || !read.terminal_paths.is_empty() || !read.contract_failures.is_empty()
                    || !read.observation_effects.is_empty() || !read.parameter_diagnostics.is_empty() || !read.narrow_discards.is_empty()
                    || !read.deferred_cycles.is_empty() || !read.conditional_returns.is_empty() || !read.calls.is_empty()
                    || read.returns.is_empty() || !row.path.uncovered_by(read.returns.iter().map(|r| &r.path)).is_empty() {
                    return Err(F::Inconclusive);
                }
                return read.returns.into_iter().map(|r| {
                    let [Value::Bool(value)] = r.outputs.as_slice() else { return Err(F::Inconclusive); };
                    if !row.path.covers(&r.path) || !r.path.refine(value, false).is_empty() { return Err(F::Inconclusive); }
                    Ok(RootProofRow { path: r.path, ..row.clone() })
                }).collect();
            }
            RootGoal::Term(term) if self.owner.binding().terms.get(term).is_some_and(|t|
                t.evaluation == crate::PreparedProofTermEvaluation::RewriteEqualityOperands) => {
                let mut cases = Vec::new();
                let mut open = false;
                self.evaluator.observe_scoped_rewrite_equality(self.execution, self.owner, self.activation, row.index, term, Some(&row), self.ids,
                    |path, pair, equal| {
                        if !row.path.covers(path) || !path.refine(equal, false).is_empty() { open = true; return; }
                        cases.push(RootProofRow { path: path.clone(), rewrite_pair: Some((term, pair.clone())), ..row.clone() });
                    })?;
                if open || cases.is_empty() || !row.path.uncovered_by(cases.iter().map(|r| &r.path)).is_empty() {
                    return Err(F::Inconclusive);
                }
                return Ok(cases);
            }
            RootGoal::Term(term) => {
                let (yes, no) = self.predicate_rows(&row, term, ProofReadPhase::CallReturn)?;
                return no.is_empty().then_some(yes).ok_or(F::Inconclusive);
            }
            RootGoal::WitnessDomain(None) if row.locals.as_ref().is_some_and(|l| l.witness.is_some()) => return Ok(vec![row]),
            RootGoal::WitnessDomain(Some(term)) => (term, F::WitnessDomainNotEstablished),
            RootGoal::WitnessPredicate(term) => (term, F::WitnessPredicateNotEstablished),
            _ => { self.establish(&row, goal)?; return Ok(vec![row]); }
        };
        let selected = row.locals.as_ref().ok_or(F::Unavailable)?;
        let mut established = Vec::new();
        for (path, value, observations) in self.observed_values(&row, term, ProofReadPhase::CallReturn)? {
            let Value::Bool(condition) = value else { return Err(F::Inconclusive); };
            if !path.refine(&condition, false).is_empty() { return Err(failure); }
            for path in path.refine(&condition, true) {
                established.push(RootProofRow { path, locals: Some(ObservedProofLocals {
                    observations: observations.clone(), ..selected.clone()
                }), ..row.clone() });
            }
        }
        if !row.path.uncovered_by(established.iter().map(|state| &state.path)).is_empty() { return Err(F::Inconclusive); }
        Ok(established)
    }

    fn partition(&mut self, row: RootProofRow, cases: &[Self::Goal]) -> Result<Vec<(usize, RootProofRow)>, RootProofReadFailure> {
        if let Some(RootGoal::Variant { term, .. }) = cases.first() {
            let ty = &self.owner.binding().terms.get(*term).ok_or(RootProofReadFailure::Unavailable)?.ty;
            let Some(crate::SemanticType::Enum { module, name }) = self.evaluator.prepared.semantic_modules()
                .resolve_bound_type(self.evaluator.prepared.project(), ty, &[]) else { return Err(RootProofReadFailure::Unsupported); };
            let expected = crate::SemanticNominalId { module, name, kind: crate::SemanticNominalKind::Enum };
            let mut selected = Vec::new();
            for (path, value, observations) in self.observed_values(&row, *term, ProofReadPhase::CallReturn)? {
                let Value::Enumeration(value) = value else { return Err(RootProofReadFailure::Inconclusive); };
                if value.owner != expected { return Err(RootProofReadFailure::Unavailable); }
                let mut arms = cases.iter().enumerate().filter_map(|(index, case)| match case {
                    RootGoal::Variant { term: t, tag, span, arity } if t == term && *tag == value.tag =>
                        Some((index, *span, *arity)), _ => None,
                });
                let Some((index, span, arity)) = arms.next() else { return Err(RootProofReadFailure::Unavailable); };
                if arms.next().is_some() || arity != value.payload.len() { return Err(RootProofReadFailure::Unavailable); }
                let mut arms = row.locals.as_ref().map_or_else(Vec::new, |l| l.arms.clone());
                arms.push((span, value.payload));
                selected.push((index, RootProofRow { path, locals: Some(ObservedProofLocals {
                    witness: row.locals.as_ref().and_then(|l| l.witness.clone()), arms, observations,
                }), ..row.clone() }));
            }
            return Ok(selected);
        }
        let [RootGoal::Term(condition), RootGoal::NegatedCase(other)] = cases
            else { return Err(RootProofReadFailure::Unsupported); };
        if condition != other { return Err(RootProofReadFailure::Unsupported); }
        // bind_rules constructs these alternatives from the same authored
        // condition. Read once on this return, never once per alternative.
        let (yes, no) = self.predicate_rows(&row, *condition, ProofReadPhase::CallReturn)?;
        Ok([yes, no].into_iter().enumerate().flat_map(|(arm, paths)| {
            paths.into_iter().map(move |row| (arm, row))
        }).collect())
    }
}

impl PreparedProofEngine for RootProofEngine<'_, '_> {
    type Activation = ActivationId;

    fn term(&self, index: usize) -> Self::Goal { RootGoal::Term(index) }
    fn not_term(&self, term: usize) -> Self::Goal { RootGoal::NegatedCase(term) }
    fn variant(&self, term: usize, arm: &PreparedProofArm) -> Self::Goal {
        if arm.access.is_some() { return RootGoal::Unsupported; }
        RootGoal::Variant { term, tag: arm.tag, span: arm.span, arity: arm.parameters.len() }
    }
    fn use_at(&self, index: usize) -> usize { index }
    fn context(&self, index: usize) -> usize { index }
    fn value(&self, index: usize) -> usize { index }

    fn applicable_returns(&mut self, row: RootProofRow, _: &PreparedProofPlan)
        -> Result<Vec<RootProofRow>, <Self as ProofEngine>::Failure>
    {
        let binding = self.owner.binding();
        restrict_proof_domain(self, binding, row).map_err(|error| match error {
            ProofDomainFailure::Engine { failure, .. } => failure,
            ProofDomainFailure::NotPrepared => RootProofReadFailure::Unavailable,
        })
    }

    fn applicable_partition(&mut self, row: RootProofRow, _: &PreparedProofPlan)
        -> Result<(Vec<RootProofRow>, Option<RootProofReadFailure>), RootProofReadFailure>
    {
        // A partial guard on one return (or quantified alternative) must not
        // hide a rule obligation on a known applicable sibling. Only a
        // genuinely unresolved observation is deferred; absent authority or
        // malformed bindings are not converted into empty domain evidence.
        let binding = self.owner.binding();
        let failure = |e| match e {
            ProofDomainFailure::Engine { failure, .. } => failure,
            ProofDomainFailure::NotPrepared => RootProofReadFailure::Unavailable,
        };
        crate::scalar::proof::partition_proof_domain(self, binding, row,
            |f| *f == RootProofReadFailure::Inconclusive)
            .map(|(known, pending)| (known, pending.map(failure))).map_err(failure)
    }

}

impl PreparedExecution<'_> {
    pub(crate) fn verify_direct_root_proof(
        &mut self, execution: &ExecutionPartition, owner: &PreparedProofInstance,
        activation: &ActivationId, ids: &mut EvaluationIds,
    ) -> Result<Option<VerifiedDerivation<std::convert::Infallible>>, PreparedProofFailure<RootProofReadFailure>>
    {
        use PreparedProofFailure as Failure;
        // The returning activation owns the namespace for fresh logical
        // binders and initial-cell observations. Matching the Prepare,
        // template and the row's activation is not enough if the caller
        // supplied an independent stream for evaluating the proof.
        if !ids.owns_activation(activation) { return Err(Failure::OpenSymbolicPartition); }
        owner.binding().plan.as_ref().ok_or(Failure::NotPrepared)?;
        let rows = self.closed_root_proof_rows(execution, owner, activation)
            .ok_or(Failure::OpenSymbolicPartition)?;
        self.verify_direct_rows(execution, owner, activation, None,
            rows.map(|index| (index, execution.returns[index].path.clone())), ids)
    }

    fn verify_direct_rows(
        &mut self, execution: &ExecutionPartition, owner: &PreparedProofInstance,
        activation: &ActivationId, drained_child: Option<&super::ObservedCall>,
        rows: impl Iterator<Item=(usize, PathCondition)>, ids: &mut EvaluationIds,
    ) -> Result<Option<VerifiedDerivation<std::convert::Infallible>>, PreparedProofFailure<RootProofReadFailure>> {
        use PreparedProofFailure as Failure;
        let binding = owner.binding();
        let plan = binding.plan.as_ref().ok_or(Failure::NotPrepared)?;
        fn direct_cases(steps: &[crate::PreparedProofStep]) -> bool {
            steps.iter().all(|step| match &step.rule {
                PreparedProofRule::Show(_) | PreparedProofRule::Witness(_) => true,
                PreparedProofRule::Match { arms, .. } => arms.iter().all(|arm| arm.access.is_none() && direct_cases(&arm.steps)),
                PreparedProofRule::If { then_steps, else_steps, .. } => direct_cases(then_steps) && direct_cases(else_steps),
                _ => false,
            })
        }
        let single_root_rewrite = drained_child.is_none() && plan.final_rewrite_after_shows().is_some();
        if !plan.decreases.is_empty() || !(direct_cases(&plan.steps) || single_root_rewrite) {
            return Err(Failure::Domain(RootProofReadFailure::Unsupported));
        }
        let mut engine = RootProofEngine { evaluator: self, execution, owner, activation, drained_child, ids };
        let rows = rows.map(|(index, path)| ObservedReturn {
            activation: activation.clone(), state: RootProofRow {
                index, path, universals: Vec::new(), locals: None, rewrite_pair: None,
            },
        });
        verify_prepared_returning(&mut engine, binding, activation, ReturnClosure::Closed, rows)
    }
}

/// Declaration identity is exact, not a display name or only a source span.
/// The authority must remain local to this live Prepare.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct ConcreteProofDeclaration {
    module: crate::SemanticModuleId,
    member: String,
    instance: crate::SemanticInstanceId,
}

impl ConcreteProofDeclaration {
    pub(crate) fn from_prepared(owner: &PreparedProofInstance) -> Option<Self> {
        Some(Self {
            module: owner.module.clone(),
            member: owner.proof.clone(),
            instance: owner.binding().instance.clone()?,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RootMeasureFailure {
    WrongObservation,
    OpenCoordinate,
}

pub(crate) type RootMeasureAuthorityFailure = crate::proof_kernel::ProofAuthorityError<
    crate::proof_kernel::InductionMeasureFailure<super::PathCondition, RootMeasureFailure>
>;

struct MeasureVectorRow {
    path: super::PathCondition,
    next: Vec<Option<Value>>,
    current: Vec<Option<Value>>,
}

fn covered_measure_rows(partition: ExecutionPartition, incoming: &super::PathCondition)
    -> (Vec<(super::PathCondition, Value)>, bool)
{
    let (rows, open) = coordinate_observations(partition, incoming, false);
    (rows.into_iter().filter_map(|(path, value)| Some((path, value?))).collect(), open)
}

/// Only descent may defer a comparison value. Citation arguments and
/// applicability still require actual values on every incoming row.
fn coordinate_observations(partition: ExecutionPartition, incoming: &super::PathCondition, allow_total_only: bool)
    -> (Vec<(super::PathCondition, Option<Value>)>, bool)
{
    let mut open = !partition.terminal_paths.is_empty()
        || !partition.observation_effects.is_empty() || !partition.parameter_diagnostics.is_empty()
        || !partition.narrow_discards.is_empty() || !partition.contract_failures.is_empty()
        || !partition.deferred_cycles.is_empty() || !partition.conditional_returns.is_empty();
    // A mutable or unresolved partition is not an observation source. In
    // particular don't use its remaining rows to manufacture a counterexample.
    if open { return (Vec::new(), true); }
    let mut rows = Vec::new();
    for (ordinal, row) in partition.pending.into_iter().enumerate() {
        if !allow_total_only || !partition.total_only_proof_coordinates.contains(&ordinal)
            || !incoming.covers(&row.path)
        { return (Vec::new(), true); }
        rows.push((row.path, None));
    }
    rows.extend(partition.returns.into_iter().filter_map(|row| {
        let Ok([value]) = <[_; 1]>::try_from(row.outputs) else { open = true; return None; };
        if !incoming.covers(&row.path) { open = true; return None; }
        Some((row.path, Some(value)))
    }));
    open |= !incoming.uncovered_by(rows.iter().map(|(path, _)| path)).is_empty();
    (rows, open)
}

impl PreparedExecution<'_> {
    /// Check only the decrease prerequisite in the current active authority.
    /// No logical self-use is issued here: the caller still owes applicability,
    /// citation arguments, and the exact conditioned conclusion and coverage.
    pub(crate) fn check_deferred_root_descent(
        &mut self, authority: &crate::proof_kernel::ProofAuthority<ConcreteProofDeclaration, ActivationId>,
        execution: &ExecutionPartition, owner: &PreparedProofInstance,
        parent: &ActivationId, child: &ActivationId, deferred_index: usize, occurrence: usize,
        ids: &mut EvaluationIds,
    ) -> Result<(), RootMeasureAuthorityFailure> {
        use crate::proof_kernel::{InductionMeasureFailure, MeasureComparison, ProofAuthorityError};
        use super::{Condition, FiniteOrder, PureOp, Relation};

        let wrong = || ProofAuthorityError::Derivation(InductionMeasureFailure::Observation(
            RootMeasureFailure::WrongObservation,
        ));
        let declaration = ConcreteProofDeclaration::from_prepared(owner).ok_or_else(wrong)?;
        let plan = owner.binding().plan.as_ref().ok_or_else(wrong)?;
        if !execution.matches_prepared(self.prepared) || !owner.matches_prepared(self.prepared) {
            return Err(wrong());
        }
        let cycle = execution.deferred_cycles.get(deferred_index)
            .filter(|cycle| cycle.activation.id() == child && cycle.occurrence == occurrence
                && cycle.caller_activation.as_ref() == Some(parent) && cycle.previous.as_ref() == Some(parent))
            .ok_or_else(wrong)?;
        let path = &cycle.activation.entry_path;
        let Some(active) = authority.active_observation_for(&declaration)
            else { return Err(ProofAuthorityError::NotVerifyingCurrentProof); };
        if active != parent { return Err(wrong()); }
        let mut rows = vec![MeasureVectorRow { path: path.clone(), next: Vec::new(), current: Vec::new() }];
        let mut open = false;
        for coordinate in 0..plan.decreases.len() {
            let SemanticLookup::Found((before, after)) = self.partition_deferred_root_decrease(
                execution, owner, parent, child, deferred_index, occurrence, coordinate, ids,
            ) else { return Err(ProofAuthorityError::Derivation(InductionMeasureFailure::Observation(
                RootMeasureFailure::OpenCoordinate,
            ))); };
            let (before, before_open) = coordinate_observations(before, path, true);
            let (after, after_open) = coordinate_observations(after, path, true);
            open |= before_open || after_open;
            let mut extended = Vec::new();
            for row in &rows {
                for (before_path, before_value) in &before {
                    let Some(prefix) = row.path.intersection(before_path) else { continue; };
                    for (after_path, after_value) in &after {
                        let Some(path) = prefix.intersection(after_path) else { continue; };
                        let mut current = row.current.clone();
                        let mut next = row.next.clone();
                        current.push(before_value.clone());
                        next.push(after_value.clone());
                        extended.push(MeasureVectorRow { path, next, current });
                    }
                }
            }
            rows = extended;
        }
        open |= !path.uncovered_by(rows.iter().map(|row| &row.path)).is_empty();
        let mut deferred = None;
        for row in rows {
            let outcome = authority.check_lexicographic_descent(
                &declaration, row.path,
                |active| {
                    if &active.observation != parent { return Err(RootMeasureFailure::WrongObservation); }
                    Ok((row.next, row.current))
                },
                |path, comparison, next, current| -> Option<Condition> {
                    let (next, current) = (next.as_ref()?, current.as_ref()?);
                    let relation = match comparison { MeasureComparison::Less => Relation::Lt, MeasureComparison::Equal => Relation::Eq };
                    let operation = if next.is_integer() && current.is_integer() {
                        PureOp::CompareIntegers(relation)
                    } else if FiniteOrder::of(next).is_some() && FiniteOrder::of(next) == FiniteOrder::of(current) {
                        PureOp::CompareScalars(relation)
                    } else { return None; };
                    let reduced = operation.transfer(path, &[next.clone(), current.clone()])?;
                    if !reduced.arithmetic_violation.is_empty() { return None; }
                    let [(compared, Value::Bool(condition))] = reduced.values.as_slice() else { return None; };
                    (compared.covers(path) && path.covers(compared)).then(|| condition.clone())
                },
                |path, condition, sense| path.refine(condition, sense),
            );
            match outcome {
                Err(error @ ProofAuthorityError::Derivation(InductionMeasureFailure::Open)) => {
                    deferred.get_or_insert(error);
                }
                Err(error) => return Err(error),
                Ok(()) => (),
            }
        }
        if let Some(error) = deferred { return Err(error); }
        if open {
            return Err(ProofAuthorityError::Derivation(InductionMeasureFailure::Observation(
                RootMeasureFailure::OpenCoordinate,
            )));
        }
        Ok(())
    }
}

/// A local returning assumption of this exact conditioned child. This is
/// never an ordinary return, proof certificate, or persisted fact.
pub(crate) struct ConditionedProofFacts {
    pub(crate) activation: ActivationId,
    pub(crate) rows: Vec<super::ReturnFacts>,
}

impl PreparedExecution<'_> {
    /// Authorize one direct authored self-use over a scheduler-owned
    /// returning seed. Nested proof cases need the rule-path driver; this
    /// slice does not scan a nested branch as if it were executed.
    pub(crate) fn authorize_deferred_root_self_use(
        &mut self,
        authority: &crate::proof_kernel::ProofAuthority<ConcreteProofDeclaration, ActivationId>,
        execution: &ExecutionPartition, owner: &PreparedProofInstance,
        deferred_index: usize, citation: usize, seed: &super::ConditionalReturnSeed,
        ids: &mut EvaluationIds,
    ) -> Result<
        ProofUse<ConditionedProofFacts, crate::proof_kernel::ProofContext<ConcreteProofDeclaration, ActivationId>>,
        RootMeasureAuthorityFailure,
    > {
        use crate::proof_kernel::{InductionMeasureFailure, ProofAuthorityError};
        let failure = |reason| ProofAuthorityError::Derivation(InductionMeasureFailure::Observation(reason));
        let wrong = || failure(RootMeasureFailure::WrongObservation);
        let open = || failure(RootMeasureFailure::OpenCoordinate);

        let declaration = ConcreteProofDeclaration::from_prepared(owner).ok_or_else(wrong)?;
        let binding = owner.binding();
        let plan = binding.plan.as_ref().ok_or_else(wrong)?;
        if !execution.matches_prepared(self.prepared) || !owner.matches_prepared(self.prepared)
            || !binding.quantified.is_empty()
        {
            return Err(wrong());
        }
        let cycle = execution.deferred_cycles.get(deferred_index)
            .filter(|cycle| seed.matches(execution, deferred_index, cycle)).ok_or_else(wrong)?;
        let parent = execution.root_call.as_ref().filter(|root|
            cycle.caller_activation.as_ref() == Some(root.activation.id())).ok_or_else(wrong)?;
        let parent_id = parent.activation.id();
        let child_id = cycle.activation.id();
        if authority.active_observation_for(&declaration) != Some(parent_id) {
            return Err(ProofAuthorityError::NotVerifyingCurrentProof);
        }
        let usage = binding.uses.get(citation).filter(|_| plan.steps.iter().any(|step|
            matches!(step.rule, PreparedProofRule::Use(ordinal) if ordinal == citation))).ok_or_else(wrong)?;
        let cited = self.prepared.proof_declarations().get(usage.declaration_ordinal)
            .filter(|cited| cited.source == usage.declaration_source && cited.name == usage.proof_name
                && cited.source == owner.source && cited.name == owner.proof).ok_or_else(wrong)?;
        if crate::SemanticModuleId::from(&cited.source) != owner.module
            || usage.arguments.len() != cycle.activation.arguments.len()
        {
            return Err(wrong());
        }

        let corridor = &cycle.activation.entry_path;
        let observations = parent.observations.merge_initial_observations(&cycle.observations).ok_or_else(open)?;
        for (&term, actual) in usage.arguments.iter().zip(&cycle.activation.arguments) {
            let SemanticLookup::Found(read) = self.partition_bound_proof_region(
                owner, term, &parent.activation.arguments, None, &[], None, corridor.clone(),
                parent.activation.entry_memory(), observations.clone(), cycle.trace.clone(), ids,
            ) else { return Err(open()); };
            let (rows, incomplete) = covered_measure_rows(read, corridor);
            if incomplete || rows.iter().any(|(path, evaluated)| !path.same_observed_value(evaluated, actual)) {
                return Err(open());
            }
        }

        self.check_deferred_root_descent(
            authority, execution, owner, parent_id, child_id,
            deferred_index, cycle.occurrence, ids,
        )?;
        if let Some(where_term) = plan.applicability {
            let SemanticLookup::Found(domain) = self.partition_bound_proof_region(
                owner, where_term, &cycle.activation.arguments, None, &[], None, corridor.clone(),
                cycle.activation.entry_memory(), cycle.observations.clone(), cycle.trace.clone(), ids,
            ) else { return Err(open()); };
            let (rows, incomplete) = covered_measure_rows(domain, corridor);
            if incomplete { return Err(open()); }
            let mut outside = false;
            for (path, result) in rows {
                let Value::Bool(condition) = result else { return Err(open()); };
                let yes = path.refine(&condition, true);
                let no = path.refine(&condition, false);
                if !path.uncovered_by(yes.iter().chain(&no)).is_empty() { return Err(open()); }
                outside |= !no.is_empty();
            }
            // This single citation must apply throughout its corridor. Only
            // a covered false arm rules it out; lack of a value is not false.
            if outside { return Err(ProofAuthorityError::OutsideApplicability); }
        }

        let seed = seed.outcome();
        let SemanticLookup::Found(read) = self.partition_bound_proof_region(
            owner, plan.conclusion, &cycle.activation.arguments, Some(&seed.outputs), &[], None, seed.path.clone(),
            &seed.memory, seed.observations.clone(), seed.trace.clone(), ids,
        ) else { return Err(open()); };
        if !read.pending.is_empty() || !read.terminal_paths.is_empty() || !read.observation_effects.is_empty()
            || !read.parameter_diagnostics.is_empty() || !read.narrow_discards.is_empty() || !read.contract_failures.is_empty()
            || !read.deferred_cycles.is_empty() || !read.conditional_returns.is_empty()
        {
            return Err(open());
        }
        let mut facts = Vec::new();
        let mut coverage = Vec::new();
        for row in read.returns {
            let [Value::Bool(condition)] = row.outputs.as_slice() else { return Err(open()); };
            if !seed.path.covers(&row.path) { return Err(open()); }
            let observations = seed.observations.merge_initial_observations(&row.observations).ok_or_else(open)?;
            for path in row.path.refine(condition, true) {
                coverage.push(path.clone());
                facts.push(super::ReturnFacts { path, observations: observations.clone() });
            }
            coverage.extend(row.path.refine(condition, false));
        }
        if !seed.path.uncovered_by(&coverage).is_empty() { return Err(open()); }

        // No proof authorization is made until the exact citation, descent,
        // child applicability and conclusion coverage checks have all passed.
        authority.induct_checked(
            &declaration, ConditionedProofFacts { activation: child_id.clone(), rows: facts },
            |active| Ok(&active.observation == parent_id),
        )
    }
}
