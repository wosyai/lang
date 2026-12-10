//! Connect prepared proof clauses to the rule kernel. No runtime execution or
//! duplicate evaluation happens here: the adapter specializes terms and
//! domains on the exact symbolic observations.

use wosy_syntax::ByteSpan;
use super::{PreparedProofArm, PreparedProofPlan, PreparedProofRule, PreparedProofStep, TypedProofForBinding};
use crate::proof_kernel::{
    verify_returning_states, ProofCase, ProofEngine, ProofFailure, ProofRule,
    ProofStep, RuleFor, VerifiedDerivation,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReturnClosure {
    Closed,
    RefinementPending,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservedReturn<A, S> {
    pub activation: A,
    pub state: S,
}

pub trait PreparedProofEngine: ProofEngine {
    type Activation: Eq;

    fn term(&self, index: usize) -> Self::Goal;
    fn not_term(&self, index: usize) -> Self::Goal;
    fn variant(&self, scrutinee: usize, arm: &PreparedProofArm) -> Self::Goal;
    fn use_at(&self, ordinal: usize) -> Self::Use;
    fn context(&self, index: usize) -> Self::Rewrite;
    fn value(&self, index: usize) -> Self::Witness;

    /// Restrict to the domain of this declaration using call-entry facts for
    /// where and universally fresh typed values for each forall. Every
    /// applicable returning partition must survive here. Only a proven
    /// impossible domain may yield no states; open refinement is not absence.
    fn applicable_returns(
        &mut self, state: Self::State, plan: &PreparedProofPlan,
    ) -> Result<Vec<Self::State>, Self::Failure>;
}

#[derive(Debug, Eq, PartialEq)]
pub enum PreparedProofFailure<F> {
    NotPrepared,
    OpenSymbolicPartition,
    DifferentActivation,
    Domain(F),
    Step(ProofFailure<F>),
}

fn bind_rules<E: PreparedProofEngine>(engine: &E, steps: &[PreparedProofStep]) -> Vec<RuleFor<E>> {
    steps.iter().map(|step| {
        let rule = match &step.rule {
            PreparedProofRule::Show(term) => ProofRule::Show(engine.term(*term)),
            PreparedProofRule::Use(ordinal) => ProofRule::Use(engine.use_at(*ordinal)),
            PreparedProofRule::Rewrite { equality, context } => ProofRule::Rewrite {
                equality: engine.term(*equality),
                occurrence: engine.context(*context),
            },
            PreparedProofRule::Witness(term) => ProofRule::Witness(engine.value(*term)),
            PreparedProofRule::If { condition, then_steps, else_steps } => ProofRule::Cases(vec![
                ProofCase { condition: engine.term(*condition), steps: bind_rules(engine, then_steps) },
                ProofCase { condition: engine.not_term(*condition), steps: bind_rules(engine, else_steps) },
            ]),
            PreparedProofRule::Match { scrutinee, arms } => ProofRule::Cases(arms.iter().map(|arm| ProofCase {
                condition: engine.variant(*scrutinee, arm),
                steps: bind_rules(engine, &arm.steps),
            }).collect()),
        };
        ProofStep { rule, span: step.span }
    }).collect()
}

/// Verify only fully accounted returning states of one exact activation. In
/// particular, a partial interpreter must not turn missing returns into a
/// vacuous proof. Refine open execution before publishing a Check result:
/// OpenSymbolicPartition is not a semantic user outcome.
pub fn verify_prepared_returning<E: PreparedProofEngine>(
    engine: &mut E,
    binding: &TypedProofForBinding,
    activation: &E::Activation,
    closure: ReturnClosure,
    returns: impl IntoIterator<Item = ObservedReturn<E::Activation, E::State>>,
) -> Result<Option<VerifiedDerivation<E::SummaryDependency>>, PreparedProofFailure<E::Failure>> {
    if closure != ReturnClosure::Closed {
        return Err(PreparedProofFailure::OpenSymbolicPartition);
    }
    let plan = binding.plan.as_ref().ok_or(PreparedProofFailure::NotPrepared)?;
    let conclusion: ByteSpan = binding.terms[plan.conclusion].span;
    let rule_steps = bind_rules(engine, &plan.steps);
    let mut applicable = Vec::new();
    for returned in returns {
        if &returned.activation != activation {
            return Err(PreparedProofFailure::DifferentActivation);
        }
        for state in engine.applicable_returns(returned.state, plan).map_err(PreparedProofFailure::Domain)? {
            applicable.push((state, engine.term(plan.conclusion)));
        }
    }
    verify_returning_states(engine, applicable, conclusion, &rule_steps).map_err(PreparedProofFailure::Step)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof_kernel::ProofUse;

    /// Driver-isolation fixture. It declares which node is known; it does
    /// not interpret source, evaluate expressions, or model runtime effects.
    struct KnownNode;

    impl ProofEngine for KnownNode {
        type Goal = usize;
        type State = usize;
        type Use = usize;
        type Rewrite = usize;
        type Witness = usize;
        type SummaryDependency = usize;
        type Failure = &'static str;

        fn establish(&mut self, state: &usize, goal: &usize) -> Result<(), Self::Failure> {
            (state == goal).then_some(()).ok_or("goal not established")
        }
        fn with_established(&mut self, state: usize, _: &usize) -> usize { state }
        fn apply(&mut self, _: &usize, _: &usize) -> Result<ProofUse<usize, usize>, Self::Failure> {
            Err("not part of this test")
        }
        fn rewrite(&mut self, _: &usize, _: &usize, _: &usize) -> Result<usize, Self::Failure> {
            Err("not part of this test")
        }
        fn validate_rewrite_transport(&mut self, _: &usize, _: &usize, _: &usize) -> Result<std::collections::BTreeSet<usize>, Self::Failure> {
            Err("not part of this test")
        }
        fn witness_obligations(&mut self, _: &usize, _: &usize, _: &usize) -> Result<(usize, usize), Self::Failure> {
            Err("not part of this test")
        }
        fn partition(&mut self, _: usize, _: &[usize]) -> Result<Vec<(usize, usize)>, Self::Failure> {
            Err("not part of this test")
        }
    }

    impl PreparedProofEngine for KnownNode {
        type Activation = &'static str;
        fn term(&self, index: usize) -> usize { index }
        fn not_term(&self, index: usize) -> usize { index }
        fn variant(&self, scrutinee: usize, _: &PreparedProofArm) -> usize { scrutinee }
        fn use_at(&self, ordinal: usize) -> usize { ordinal }
        fn context(&self, index: usize) -> usize { index }
        fn value(&self, index: usize) -> usize { index }
        fn applicable_returns(&mut self, state: usize, _: &PreparedProofPlan) -> Result<Vec<usize>, Self::Failure> {
            Ok(vec![state])
        }
    }

    fn prepare_example() -> crate::PreparedScalarProject {
        let source = wosy_syntax::SourceIdentity::new("p".into(), "pkg".into(), "example.w".into(), "r1".into());
        let text = "%%start\nu8(u8) echo = fn(value) { value };\nproof same for echo(input) -> (output) ensures (output == input) {}\n%%end";
        let parsed = crate::parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let decls = crate::derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        crate::prepare_scalar_project(
            vec![(decls, Vec::new())], vec![source],
            crate::ScalarPreparationInputs { target_layout: crate::ScalarTargetLayout::NATIVE64 },
        ).unwrap()
    }

    #[test]
    fn unknown_execution_never_turns_into_a_vacuous_proof() {
        let prepared = prepare_example();
        let binding = &prepared.typed_proof_bindings()[0];
        assert!(matches!(verify_prepared_returning(
            &mut KnownNode, binding, &"call-1", ReturnClosure::RefinementPending, [],
        ), Err(PreparedProofFailure::OpenSymbolicPartition)));
        assert!(verify_prepared_returning(
            &mut KnownNode, binding, &"call-1", ReturnClosure::Closed, [],
        ).unwrap().is_none());
    }

    #[test]
    fn other_activation_is_not_an_acceptable_return_despite_identical_goal_facts() {
        let prepared = prepare_example();
        let binding = &prepared.typed_proof_bindings()[0];
        let state = binding.plan.as_ref().unwrap().conclusion;
        assert!(matches!(verify_prepared_returning(
            &mut KnownNode, binding, &"call-1", ReturnClosure::Closed,
            [ObservedReturn { activation: "call-2", state }],
        ), Err(PreparedProofFailure::DifferentActivation)));
        assert!(verify_prepared_returning(
            &mut KnownNode, binding, &"call-1", ReturnClosure::Closed,
            [ObservedReturn { activation: "call-1", state }],
        ).unwrap().is_some());
    }
}
