//! Apply proof-header domains to symbolic observations. This layer chooses
//! entry vs return and binds the declared quantified variables; all typed
//! values and path refinement come from the shared symbolic engine.

use super::{PreparedProofPlan, TypedProofForBinding};
use crate::ScalarType;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProofReadPhase {
    CallEntry,
    CallReturn,
}

pub trait ProofDomainEngine {
    type State;
    type Failure;

    /// Complete typed binding partitions, not an assumed predicate or
    /// enumeration of numeric values. Sum types can have distinct variants.
    /// The binding's ordinal is local to this declaration.
    fn bind_universal(
        &mut self, state: Self::State, ordinal: usize, ty: &ScalarType,
    ) -> Result<Vec<Self::State>, Self::Failure>;

    /// Return every feasible state satisfying a typed Boolean. An empty
    /// result asserts the engine proved the domain impossible; unresolved
    /// refinement must instead propagate to the active evaluator.
    fn restrict(
        &mut self, state: Self::State, condition: usize, phase: ProofReadPhase,
    ) -> Result<Vec<Self::State>, Self::Failure>;

    /// A region may settle applicability on some exact successor rows
    /// before the remainder is known. The second component must be kept
    /// as deferred evidence, not converted to an impossible domain.
    fn restrict_partition(
        &mut self, state: Self::State, condition: usize, phase: ProofReadPhase,
    ) -> Result<(Vec<Self::State>, Option<Self::Failure>), Self::Failure> {
        self.restrict(state, condition, phase).map(|states| (states, None))
    }
}

#[derive(Debug, Eq, PartialEq)]
pub enum ProofDomainFailure<F> {
    NotPrepared,
    Engine { term: Option<usize>, failure: F },
}

/// Where is measured at the entry of this activation and does not narrow
/// the *program* state space. Quantifier domains are independent logical
/// binders, specialized in declaration order on each returning state.
pub fn restrict_proof_domain<E: ProofDomainEngine>(
    engine: &mut E, binding: &TypedProofForBinding, returned: E::State,
) -> Result<Vec<E::State>, ProofDomainFailure<E::Failure>> {
    let Some(plan) = &binding.plan else {
        return Err(ProofDomainFailure::NotPrepared);
    };
    restrict_plan(engine, plan, &binding.quantified, returned)
}

pub(in crate::scalar) fn partition_proof_domain<E: ProofDomainEngine>(
    engine: &mut E, binding: &TypedProofForBinding, returned: E::State,
    unresolved: impl Fn(&E::Failure) -> bool,
) -> Result<(Vec<E::State>, Option<ProofDomainFailure<E::Failure>>), ProofDomainFailure<E::Failure>> {
    let plan = binding.plan.as_ref().ok_or(ProofDomainFailure::NotPrepared)?;
    let mut deferred = None;
    let states = restrict_plan_with(engine, plan, &binding.quantified, returned, |error| {
        if matches!(&error, ProofDomainFailure::Engine { failure, .. } if unresolved(failure)) {
            if deferred.is_none() { deferred = Some(error); }
            Ok(())
        } else { Err(error) }
    })?;
    Ok((states, deferred))
}

fn restrict_plan<E: ProofDomainEngine>(
    engine: &mut E, plan: &PreparedProofPlan, quantifiers: &[ScalarType], returned: E::State,
) -> Result<Vec<E::State>, ProofDomainFailure<E::Failure>> {
    restrict_plan_with(engine, plan, quantifiers, returned, Err)
}

fn restrict_plan_with<E: ProofDomainEngine>(
    engine: &mut E, plan: &PreparedProofPlan, quantifiers: &[ScalarType], returned: E::State,
    mut on_error: impl FnMut(ProofDomainFailure<E::Failure>) -> Result<(), ProofDomainFailure<E::Failure>>,
) -> Result<Vec<E::State>, ProofDomainFailure<E::Failure>> {
    if plan.universal_domains.len() != quantifiers.len() {
        return Err(ProofDomainFailure::NotPrepared);
    }
    let mut states = if let Some(condition) = plan.applicability {
        match engine.restrict_partition(returned, condition, ProofReadPhase::CallEntry) {
            Ok((states, deferred)) => {
                if let Some(failure) = deferred {
                    on_error(ProofDomainFailure::Engine { term: Some(condition), failure })?;
                }
                states
            }
            Err(failure) => { on_error(ProofDomainFailure::Engine { term: Some(condition), failure })?; Vec::new() }
        }
    } else { vec![returned] };
    for (ordinal, (ty, condition)) in quantifiers.iter().zip(&plan.universal_domains).enumerate() {
        let mut partition = Vec::new();
        for state in states {
            let bound = match engine.bind_universal(state, ordinal, ty) {
                Ok(bound) => bound,
                Err(failure) => { on_error(ProofDomainFailure::Engine { term: None, failure })?; continue; }
            };
            for symbolic in bound {
                if let Some(condition) = *condition {
                    match engine.restrict_partition(symbolic, condition, ProofReadPhase::CallReturn) {
                        Ok((admitted, deferred)) => {
                            if let Some(failure) = deferred {
                                on_error(ProofDomainFailure::Engine { term: Some(condition), failure })?;
                            }
                            partition.extend(admitted);
                        }
                        Err(failure) => on_error(ProofDomainFailure::Engine { term: Some(condition), failure })?,
                    }
                } else {
                    partition.push(symbolic);
                }
            }
        }
        states = partition;
    }
    Ok(states)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Debug, Eq, PartialEq)]
    enum Event {
        Domain(usize, ProofReadPhase),
        Binding(usize, ScalarType),
    }

    #[derive(Default)]
    struct Probe { events: Vec<Event>, reject_entry: bool, broken_term: Option<usize>, split_binding: bool, partial_term: Option<usize> }

    impl ProofDomainEngine for Probe {
        type State = ();
        type Failure = ();

        fn bind_universal(&mut self, _: (), ordinal: usize, ty: &ScalarType) -> Result<Vec<()>, ()> {
            self.events.push(Event::Binding(ordinal, ty.clone()));
            Ok(if self.split_binding { vec![(), ()] } else { vec![()] })
        }

        fn restrict(&mut self, _: (), condition: usize, phase: ProofReadPhase) -> Result<Vec<()>, ()> {
            self.events.push(Event::Domain(condition, phase));
            if self.broken_term == Some(condition) { return Err(()); }
            if self.reject_entry && phase == ProofReadPhase::CallEntry { Ok(vec![]) }
            else { Ok(vec![()]) }
        }

        fn restrict_partition(
            &mut self, state: (), condition: usize, phase: ProofReadPhase,
        ) -> Result<(Vec<()>, Option<()>), ()> {
            self.restrict(state, condition, phase).map(|rows|
                (rows, (self.partial_term == Some(condition)).then_some(())))
        }
    }

    #[test]
    fn every_typed_binding_partition_applies_its_own_quantified_domain() {
        let plan = PreparedProofPlan {
            applicability: None, universal_domains: vec![Some(6)], conclusion: 7,
            decreases: Vec::new(), steps: Vec::new(),
        };
        let mut probe = Probe { split_binding: true, ..Probe::default() };
        assert_eq!(restrict_plan(&mut probe, &plan, &[ScalarType::Bool], ()), Ok(vec![(), ()]));
        assert_eq!(probe.events, [
            Event::Binding(0, ScalarType::Bool),
            Event::Domain(6, ProofReadPhase::CallReturn),
            Event::Domain(6, ProofReadPhase::CallReturn),
        ]);
    }

    #[test]
    fn a_partially_observed_guard_can_supply_rows_but_cannot_close_its_domain() {
        let plan = PreparedProofPlan {
            applicability: Some(5), universal_domains: vec![Some(6)], conclusion: 7,
            decreases: Vec::new(), steps: Vec::new(),
        };
        let mut probe = Probe { partial_term: Some(5), ..Probe::default() };
        let mut deferred = Vec::new();
        let observed = restrict_plan_with(&mut probe, &plan, &[ScalarType::Bool], (), |failure| {
            deferred.push(failure);
            Ok(())
        });
        assert_eq!(observed, Ok(vec![()]));
        assert_eq!(deferred, [ProofDomainFailure::Engine { term: Some(5), failure: () }]);
        assert_eq!(probe.events, [
            Event::Domain(5, ProofReadPhase::CallEntry), Event::Binding(0, ScalarType::Bool),
            Event::Domain(6, ProofReadPhase::CallReturn),
        ]);
        let mut full = Probe { partial_term: Some(5), ..Probe::default() };
        assert_eq!(restrict_plan(&mut full, &plan, &[ScalarType::Bool], ()),
            Err(ProofDomainFailure::Engine { term: Some(5), failure: () }));
    }

    #[test]
    fn domains_read_entry_before_universal_binders_and_specialize_each_in_order() {
        let plan = PreparedProofPlan {
            applicability: Some(5),
            universal_domains: vec![None, Some(6)],
            conclusion: 7,
            decreases: Vec::new(),
            steps: Vec::new(),
        };
        let mut probe = Probe::default();
        assert_eq!(restrict_plan(&mut probe, &plan, &[ScalarType::U8, ScalarType::U16], ()), Ok(vec![()]));
        assert_eq!(probe.events, [
            Event::Domain(5, ProofReadPhase::CallEntry),
            Event::Binding(0, ScalarType::U8),
            Event::Binding(1, ScalarType::U16),
            Event::Domain(6, ProofReadPhase::CallReturn),
        ]);

        let mut probe = Probe { reject_entry: true, ..Probe::default() };
        assert_eq!(restrict_plan(&mut probe, &plan, &[ScalarType::U8, ScalarType::U16], ()), Ok(vec![]));
        assert_eq!(probe.events, [Event::Domain(5, ProofReadPhase::CallEntry)]);

        let mut probe = Probe { broken_term: Some(6), ..Probe::default() };
        assert_eq!(restrict_plan(&mut probe, &plan, &[ScalarType::U8, ScalarType::U16], ()),
            Err(ProofDomainFailure::Engine { term: Some(6), failure: () }));
    }
}
