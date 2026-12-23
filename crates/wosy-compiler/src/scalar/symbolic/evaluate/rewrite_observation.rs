//! Paired operands of the authored rewrite equality on one returning root.
//! This is an observation, not proof that the equality holds or that values
//! can be transported to a different occurrence.
use super::*;
use crate::{PreparedProofInstance, PreparedProofTermEvaluation};
use crate::scalar::symbolic::proof_root::{RootProofReadFailure as Failure, RootProofRow};

struct Captured {
    path: PathCondition,
    pair: [Value; 2],
    equal: Condition,
}

pub(super) struct EqualityObserver {
    root: Root,
    occurrence: usize,
    captured: BTreeMap<OperandObservationId, Captured>,
}

impl RegionInputs for EqualityObserver {
    fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
        -> Option<Vec<RegionInputOutcome>> { None }

    fn wants_operand_observation(&self, root: &Root, occurrence: usize) -> bool {
        root == &self.root && occurrence == self.occurrence
    }

    fn observe_operands(&mut self, event: RegionOperandObservation<'_>) {
        if !self.wants_operand_observation(event.root, event.occurrence) { return; }
        let [a, b] = event.operands.as_slice() else { return; };
        let (left, right) = match (a.role, b.role) {
            (Role::BinaryLeft, Role::BinaryRight) => (a,b),
            (Role::BinaryRight, Role::BinaryLeft) => (b,a),
            _ => return,
        };
        use SemanticPrimitive as P;
        if !matches!(left.ty, Some(SemanticType::Primitive(P::Bool | P::I8 | P::I16 | P::I32 | P::I64 | P::I128
            | P::U8 | P::U16 | P::U32 | P::U64 | P::U128))) || left.ty != right.ty { return; }
        let (Some([left]), Some([right]), [Value::Bool(equal)]) = (left.values, right.values, event.outputs)
            else { return; };
        self.captured.insert(event.id.clone(), Captured { path: event.path.clone(),
            pair: [left.clone(), right.clone()], equal: equal.clone() });
    }
}

impl PreparedExecution<'_> {
    fn read_rewrite_region(&mut self, execution: &ExecutionPartition, owner: &PreparedProofInstance,
        activation: &ActivationId, index: usize, term: usize, domain: Option<&RootProofRow>,
        ids: &mut EvaluationIds, mode: ProofReadMode<'_, '_>) -> Option<(PathCondition, ExecutionPartition)> {
        if !self.is_check_policy_scope() || !ids.owns_activation(activation)
            || !self.closed_root_proof_rows(execution, owner, activation)?.contains(&index) { return None; }
        let returned = execution.root_return(index)?;
        let (_, path, bindings, memo) = match domain {
            Some(row) => {
                let d = row.region_domain();
                if d.0 != index || !returned.path.covers(d.1) { return None; }
                d
            }
            None => (index, &returned.path, &[][..], None),
        };
        if bindings.len() != owner.binding().quantified.len() { return None; }
        let observations = match memo {
            Some(m) => returned.observations.merge_initial_observations(m)?,
            None => returned.observations,
        };
        let args = &execution.root_call.as_ref()?.activation.arguments;
        let SemanticLookup::Found(read) = self.read_bound_proof_region(owner, term, args, Some(&returned.outputs),
            bindings, None, path.clone(), &returned.memory, observations, returned.trace, ids, mode) else { return None; };
        Some((path.clone(), read))
    }

    /// Run the authored context, not a reconstructed predicate. The caller
    /// supplies the selected value from the equality on this particular row.
    pub(in crate::scalar::symbolic) fn read_rewrite_context(
        &mut self, execution: &ExecutionPartition, owner: &PreparedProofInstance, activation: &ActivationId,
        term: usize, row: &RootProofRow, hole: &Value, ids: &mut EvaluationIds,
    ) -> Option<ExecutionPartition> {
        let [step] = owner.binding().plan.as_ref()?.steps.as_slice() else { return None; };
        if !matches!(step.rule, crate::PreparedProofRule::Rewrite { context, .. } if context == term) { return None; }
        self.read_rewrite_region(execution, owner, activation, row.region_domain().0, term, Some(row), ids,
            ProofReadMode::RewriteHole(hole)).map(|(_, read)| read)
    }

    /// Deliver no observations unless the *entire* requested returning row
    /// has a closed snapshot evaluation. Pair by receipt, not by order or
    /// a later read of the same source expression.
    #[cfg(test)]
    pub(in crate::scalar::symbolic) fn observe_root_rewrite_equality(
        &mut self, execution: &ExecutionPartition, owner: &PreparedProofInstance, activation: &ActivationId,
        row: usize, term: usize, ids: &mut EvaluationIds,
        observe: impl FnMut(&PathCondition, &[Value; 2], &Condition),
    ) -> Option<()> {
        self.observe_scoped_rewrite_equality(execution, owner, activation, row, term, None, ids, observe).ok()
    }

    pub(in crate::scalar::symbolic) fn observe_scoped_rewrite_equality(
        &mut self, execution: &ExecutionPartition, owner: &PreparedProofInstance, activation: &ActivationId,
        row: usize, term: usize, domain: Option<&RootProofRow>, ids: &mut EvaluationIds,
        mut observe: impl FnMut(&PathCondition, &[Value; 2], &Condition),
    ) -> Result<(), Failure> {
        if !self.is_check_policy_scope() || !ids.owns_activation(activation)
            || !self.closed_root_proof_rows(execution, owner, activation).ok_or(Failure::Unavailable)?.contains(&row) {
            return Err(Failure::Unavailable);
        }
        let binding = owner.binding();
        let typed = binding.terms.get(term).ok_or(Failure::Unavailable)?;
        if typed.evaluation != PreparedProofTermEvaluation::RewriteEqualityOperands { return Err(Failure::Unavailable); }
        let root = owner.address(binding.region_ordinal(term)).ok_or(Failure::Unavailable)?;
        let SemanticLookup::Found(graph) = self.graph(&root) else { return Err(Failure::Unavailable); };
        let Point::Enter(Node::Block(block)) = graph.entry() else { return Err(Failure::Unavailable); };
        let SemanticLookup::Found(outputs) = self.published_outputs(&root, block) else { return Err(Failure::Unavailable); };
        let [slot] = outputs.as_slice() else { return Err(Failure::Unavailable); };
        let Node::Expression(occurrence) = slot.producer else { return Err(Failure::Unavailable); };
        if slot.position != 0 || slot.projection != 0 || !matches!(self.operation(&root, occurrence),
            SemanticLookup::Found(op) if op.operation == Op::Binary(Bin::Equal)
                && op.ty == SemanticType::Primitive(SemanticPrimitive::Bool)) { return Err(Failure::Unavailable); }
        let mut observer = EqualityObserver { root, occurrence, captured: BTreeMap::new() };
        let (path, read) = self.read_rewrite_region(execution, owner, activation, row, term, domain, ids,
            ProofReadMode::Rewrite(&mut observer)).ok_or(Failure::Unavailable)?;
        if !read.pending.is_empty() || !read.terminal_paths.is_empty() || !read.contract_failures.is_empty()
            || !read.observation_effects.is_empty() || !read.parameter_diagnostics.is_empty() || !read.narrow_discards.is_empty()
            || !read.deferred_cycles.is_empty() || !read.conditional_returns.is_empty() || !read.calls.is_empty()
            || read.returns.is_empty() || !path.uncovered_by(read.returns.iter().map(|r| &r.path)).is_empty() {
            return Err(Failure::Inconclusive);
        }
        let mut joined = Vec::new();
        for r in &read.returns {
            let [Value::Bool(equal)] = r.outputs.as_slice() else { return Err(Failure::Unavailable); };
            let mut receipts = r.observations.operand_observations().filter_map(|id| observer.captured.get(id));
            let seen = receipts.next().ok_or(Failure::Unavailable)?;
            if receipts.next().is_some() || !path.covers(&r.path) || !seen.path.covers(&r.path)
                || equal != &seen.equal { return Err(Failure::Unavailable); }
            joined.push((&r.path, &seen.pair, equal));
        }
        for (path, values, equal) in joined { observe(path, values, equal); }
        Ok(())
    }
}
