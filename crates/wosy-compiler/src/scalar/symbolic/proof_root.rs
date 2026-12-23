//! Narrow compiler-internal driver for directly established concrete root
//! proofs. It does not issue Check results or provide reusable summaries.
//! Other proof rules remain the full driver's responsibility.

use crate::proof_kernel::{ProofEngine, ProofUse, VerifiedDerivation};
use crate::{
    verify_prepared_returning, ObservedReturn, PreparedProofArm, PreparedProofEngine,
    PreparedProofFailure, PreparedProofInstance, PreparedProofPlan, PreparedProofRule,
    ProofReadPhase, ReturnClosure, SemanticLookup,
};
use super::{ActivationId, EvaluationIds, ExecutionPartition, PreparedExecution, Value};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RootProofReadFailure {
    Unsupported,
    Unavailable,
    Inconclusive,
}

struct RootProofEngine<'a, 'p> {
    evaluator: &'a mut PreparedExecution<'p>,
    execution: &'a ExecutionPartition,
    owner: &'a PreparedProofInstance,
    activation: &'a ActivationId,
    ids: &'a mut EvaluationIds,
}

impl RootProofEngine<'_, '_> {
    fn uniform_value(&mut self, row: usize, term: usize, phase: ProofReadPhase)
        -> Result<bool, RootProofReadFailure>
    {
        use RootProofReadFailure as Failure;
        let SemanticLookup::Found(read) = self.evaluator.partition_root_proof_term(
            self.execution, self.owner, self.activation, row, term, phase, self.ids,
        ) else { return Err(Failure::Unavailable); };
        if !read.pending.is_empty() || !read.terminal_paths.is_empty() || !read.observation_effects.is_empty()
            || !read.narrow_discards.is_empty() || !read.contract_failures.is_empty()
            || !read.deferred_cycles.is_empty() || !read.conditional_returns.is_empty()
        {
            return Err(Failure::Inconclusive);
        }
        let mut seen = None;
        for returned in &read.returns {
            let [Value::Bool(value)] = returned.outputs.as_slice() else { return Err(Failure::Inconclusive); };
            let value = match (!returned.path.refine(value, true).is_empty(), !returned.path.refine(value, false).is_empty()) {
                (true, false) => true,
                (false, true) => false,
                _ => return Err(Failure::Inconclusive),
            };
            if seen.is_some_and(|previous| previous != value) { return Err(Failure::Inconclusive); }
            seen = Some(value);
        }
        seen.ok_or(Failure::Inconclusive)
    }
}

impl ProofEngine for RootProofEngine<'_, '_> {
    type Goal = Option<usize>;
    type State = usize;
    type Use = usize;
    type Rewrite = usize;
    type Witness = usize;
    // This slice consults no authorized reusable proof summaries.
    type SummaryDependency = std::convert::Infallible;
    type Failure = RootProofReadFailure;

    fn is_deferred_failure(&self, _: &Self::Failure) -> bool { true }

    fn establish(&mut self, row: &usize, term: &Self::Goal) -> Result<(), Self::Failure> {
        let term = term.ok_or(Self::Failure::Unsupported)?;
        self.uniform_value(*row, term, ProofReadPhase::CallReturn)?
            .then_some(()).ok_or(Self::Failure::Inconclusive)
    }

    fn with_established(&mut self, row: usize, _: &Self::Goal) -> usize {
        // A later term must have its own exact snapshot observation. In this
        // slice a previous Show neither mutates the row nor seeds a hypothesis.
        row
    }

    fn apply(&mut self, _: &usize, _: &usize) -> Result<ProofUse<Self::Goal, Self::SummaryDependency>, Self::Failure> {
        Err(Self::Failure::Unsupported)
    }

    fn rewrite(&mut self, _: &Self::Goal, _: &Self::Goal, _: &usize) -> Result<Self::Goal, Self::Failure> {
        Err(Self::Failure::Unsupported)
    }

    fn validate_rewrite_transport(&mut self, _: &usize, _: &Self::Goal, _: &Self::Goal)
        -> Result<std::collections::BTreeSet<Self::SummaryDependency>, Self::Failure>
    {
        Err(Self::Failure::Unsupported)
    }

    fn witness_obligations(&mut self, _: &usize, _: &Self::Goal, _: &usize)
        -> Result<(Self::Goal, Self::Goal), Self::Failure>
    {
        Err(Self::Failure::Unsupported)
    }

    fn partition(&mut self, _: usize, _: &[Self::Goal]) -> Result<Vec<(usize, usize)>, Self::Failure> {
        Err(Self::Failure::Unsupported)
    }
}

impl PreparedProofEngine for RootProofEngine<'_, '_> {
    type Activation = ActivationId;

    fn term(&self, index: usize) -> Self::Goal { Some(index) }
    fn not_term(&self, _: usize) -> Self::Goal { None }
    fn variant(&self, _: usize, _: &PreparedProofArm) -> Self::Goal { None }
    fn use_at(&self, index: usize) -> usize { index }
    fn context(&self, index: usize) -> usize { index }
    fn value(&self, index: usize) -> usize { index }

    fn applicable_returns(&mut self, row: usize, plan: &PreparedProofPlan) -> Result<Vec<usize>, Self::Failure> {
        if let Some(term) = plan.applicability {
            if !self.uniform_value(row, term, ProofReadPhase::CallEntry)? { return Ok(Vec::new()); }
        }
        Ok(vec![row])
    }
}

impl PreparedExecution<'_> {
    pub(crate) fn verify_direct_root_proof(
        &mut self, execution: &ExecutionPartition, owner: &PreparedProofInstance,
        activation: &ActivationId, ids: &mut EvaluationIds,
    ) -> Result<Option<VerifiedDerivation<std::convert::Infallible>>, PreparedProofFailure<RootProofReadFailure>>
    {
        use PreparedProofFailure as Failure;
        let binding = owner.binding();
        let plan = binding.plan.as_ref().ok_or(Failure::NotPrepared)?;
        let rows = self.closed_root_proof_rows(execution, owner, activation)
            .ok_or(Failure::OpenSymbolicPartition)?;
        if !binding.quantified.is_empty() || !plan.decreases.is_empty()
            || plan.steps.iter().any(|step| !matches!(step.rule, PreparedProofRule::Show(_)))
        {
            return Err(Failure::Domain(RootProofReadFailure::Unsupported));
        }
        let mut engine = RootProofEngine { evaluator: self, execution, owner, activation, ids };
        let rows = rows.map(|row| ObservedReturn { activation: activation.clone(), state: row });
        verify_prepared_returning(&mut engine, binding, activation, ReturnClosure::Closed, rows)
    }
}
