//! Demand-driven proof rule dispatch. This layer does not execute a Wosy
//! function or evaluate a Wosy expression; state operations belong to the
//! one symbolic engine used by Check.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use wosy_syntax::ByteSpan;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofRule<G, U, R, V> {
    Show(G),
    Use(U),
    Rewrite { equality: G, occurrence: R },
    Witness(V),
    /// Each arm is a disjoint case over the same input state. The symbolic
    /// engine verifies exhaustiveness instead of treating source omission as false.
    Cases(Vec<ProofCase<G, U, R, V>>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofCase<G, U, R, V> {
    pub condition: G,
    pub steps: Vec<ProofStep<G, U, R, V>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofStep<G, U, R, V> {
    pub span: ByteSpan,
    pub rule: ProofRule<G, U, R, V>,
}

/// Scoped reference to a previously verified proof in the active snapshot.
/// An induction hypothesis is a different authority and never becomes a
/// reusable summary or an inter-proof dependency.
pub enum ProofUse<G, K> {
    Verified(VerifiedApplication<G, K>),
    Induction(InductiveApplication<G>),
}

/// Only the proof authority may create reusable evidence. An adapter
/// cannot manufacture a verified step by constructing an enum variant with
/// a desired proposition.
pub struct VerifiedApplication<G, K> {
    conclusion: G,
    dependencies: BTreeSet<K>,
}

pub struct InductiveApplication<G> {
    conclusion: G,
}

impl<G> InductiveApplication<G> {
    /// Consume the local returning hypothesis; this does not publish an
    /// ordinary summary or allow the payload to outlive its proof context.
    pub(crate) fn into_returning_assumption(self) -> G { self.conclusion }
}

/// Evidence for a returning-only derivation. This is deliberately
/// distinct from an ordinary verified call: it authorizes no assumption
/// about termination or about the outputs of a different context.
#[derive(Debug)]
pub struct ReturningInduction<K> {
    context: K,
    derivation: VerifiedDerivation<K>,
}

impl<K> ReturningInduction<K> {
    pub fn context(&self) -> &K { &self.context }
    pub fn dependencies(&self) -> &BTreeSet<K> { self.derivation.dependencies() }
}

pub trait ProofEngine {
    type Goal: Clone;
    type State: Clone;
    type Use;
    type Rewrite;
    type Witness;
    type SummaryDependency: Ord;
    type Failure;

    /// Internal projection of a closed returning branch. The consumer
    /// may publish it only after the enclosing derivation succeeds.
    fn record_closed_return(&mut self, _: &Self::State) {}

    /// An overapproximation can close a universal goal without supplying
    /// an inhabitant for its domain. If proof fails, preserve that open
    /// work rather than publishing the hypothetical state as a witness.
    fn unresolved_refutation(&self, _: &Self::State) -> Option<Self::Failure> { None }

    /// Distinguish analysis still in progress from a proved refutation.
    /// A deferred rule keeps the proof open but cannot obscure an exact
    /// sibling case whose own authority is independent.
    fn is_deferred_failure(&self, _: &Self::Failure) -> bool { false }

    /// Include verified-summary receipts inherited from ordinary execution.
    /// Automatic application, like explicit use, remains subject to the
    /// authority's declaration cycle and contextual invalidation checks.
    fn record_observed_dependencies(
        &self, _state: &Self::State, _dependencies: &mut BTreeSet<Self::SummaryDependency>,
    ) {}

    /// Answer only after refining this query. Failure may retain a symbolic
    /// witness, but unresolved facts never authorize a proof.
    fn establish(&mut self, state: &Self::State, proposition: &Self::Goal)
        -> Result<(), Self::Failure>;

    /// Preserve every specialized state and observation produced by an
    /// authoritative successful evaluation. A solver that only compares
    /// existing facts need not specialize states.
    fn establish_states(&mut self, state: Self::State, proposition: &Self::Goal)
        -> Result<Vec<Self::State>, Self::Failure>
    {
        self.establish(&state, proposition)?;
        Ok(vec![state])
    }

    /// Continue a derivation on exact rows that establish the proposition.
    /// Deferred rows keep the enclosing derivation open. They never supply
    /// an assumption to the surviving rows or a reusable certificate.
    fn establish_partition(
        &mut self, state: Self::State, proposition: &Self::Goal,
    ) -> Result<(Vec<Self::State>, Option<Self::Failure>), Self::Failure> {
        self.establish_states(state, proposition).map(|states| (states, None))
    }

    /// Insert a verified proposition into the local derivation context.
    fn with_established(&mut self, state: Self::State, proposition: &Self::Goal) -> Self::State;

    /// Applying a verified contextual fact can specialize the state into
    /// several distinct feasible partitions. Keep their exact observations.
    fn with_established_states(&mut self, state: Self::State, proposition: &Self::Goal) -> Vec<Self::State> {
        vec![self.with_established(state, proposition)]
    }

    /// Use application is resolved by the same call-entry/exit observations as
    /// ordinary analysis. The backend must verify domain applicability,
    /// dependencies and (for induction) strict descent before returning a fact.
    fn apply(
        &mut self, state: &Self::State, application: &Self::Use,
    ) -> Result<ProofUse<Self::Goal, Self::SummaryDependency>, Self::Failure>;

    /// The occurrence selects exactly one hole in the *current* goal. An
    /// unmatched context is a rejection, even with a valid equality.
    fn rewrite(
        &mut self, current: &Self::Goal, established_equality: &Self::Goal,
        occurrence: &Self::Rewrite,
    ) -> Result<Self::Goal, Self::Failure>;

    /// Authorize transport of the selected goal on this exact state.
    /// Surface equality alone is not substitutivity, e.g. a context can
    /// observe the representation of two numerically equal values.
    /// Retain dependencies consulted in that check, even when its tentative
    /// paths and memory observations are discarded before continuing.
    fn validate_rewrite_transport(
        &mut self, state: &Self::State, current: &Self::Goal, rewritten: &Self::Goal,
    ) -> Result<BTreeSet<Self::SummaryDependency>, Self::Failure>;

    /// Return the remaining obligations (domain and predicate) for this
    /// witness. The kernel proves each as a separate obligation.
    fn witness_obligations(
        &mut self, state: &Self::State, current: &Self::Goal, value: &Self::Witness,
    ) -> Result<(Self::Goal, Self::Goal), Self::Failure>;

    /// Evaluate a witness once before proving both obligations. Every
    /// returned state carries the same selected value for its two goals.
    fn witness_cases(
        &mut self, state: Self::State, current: &Self::Goal, value: &Self::Witness,
    ) -> Result<Vec<(Self::State, Self::Goal, Self::Goal)>, Self::Failure> {
        let (domain, predicate) = self.witness_obligations(&state, current, value)?;
        Ok(vec![(state, domain, predicate)])
    }

    /// Return all possible partitions in source order, with the author's
    /// predicates applied to each returned state. Preserve an unmatched state
    /// as a failure instead of discarding it.
    fn partition(
        &mut self, state: Self::State, predicates: &[Self::Goal],
    ) -> Result<Vec<(usize, Self::State)>, Self::Failure>;
}

pub type RuleFor<E> = ProofStep<
    <E as ProofEngine>::Goal, <E as ProofEngine>::Use,
    <E as ProofEngine>::Rewrite, <E as ProofEngine>::Witness,
>;

#[derive(Debug, Eq, PartialEq)]
pub struct ProofFailure<F> {
    pub span: ByteSpan,
    pub reason: ProofFailureKind<F>,
}

#[derive(Debug, Eq, PartialEq)]
pub enum ProofFailureKind<F> {
    Goal(F),
    NoOutstandingGoal,
    InvalidCaseSelection,
    MissingCasePartition,
}

#[derive(Debug, Eq, PartialEq)]
pub struct VerifiedDerivation<K> {
    dependencies: BTreeSet<K>,
}

impl<K> VerifiedDerivation<K> {
    pub fn dependencies(&self) -> &BTreeSet<K> {
        &self.dependencies
    }
}

#[derive(Clone)]
enum GoalState<G> {
    Open(G),
    Established,
}

struct Branch<S, G> {
    state: S,
    goal: GoalState<G>,
}

/// Local rule failures can use their own state to identify an unresolved
/// refutation. A child already did that classification for its exact row;
/// never reinterpret a confirmed child failure against an ancestor state.
enum RuleFailure<F> {
    Local(ProofFailure<F>),
    Confirmed(ProofFailure<F>),
}
impl<F> From<ProofFailure<F>> for RuleFailure<F> {
    fn from(failure: ProofFailure<F>) -> Self { Self::Local(failure) }
}

fn record_rule_failure<E: ProofEngine>(
    engine: &E, unresolved: Option<E::Failure>, failure: ProofFailure<E::Failure>,
    pending: &mut Option<ProofFailure<E::Failure>>,
) -> Result<(), ProofFailure<E::Failure>> {
    let failure = if let Some(reason) = unresolved {
        ProofFailure { span: failure.span, reason: ProofFailureKind::Goal(reason) }
    } else if matches!(&failure.reason, ProofFailureKind::Goal(reason) if engine.is_deferred_failure(reason)) {
        failure
    } else { return Err(failure); };
    pending.get_or_insert(failure);
    Ok(())
}

fn demand_established<E: ProofEngine>(
    engine: &mut E, state: E::State, proposition: &E::Goal, span: ByteSpan,
    pending: &mut Option<ProofFailure<E::Failure>>,
) -> Result<Vec<E::State>, ProofFailure<E::Failure>> {
    let failure = |reason| ProofFailure { span, reason: ProofFailureKind::Goal(reason) };
    let (states, deferred) = engine.establish_partition(state, proposition).map_err(failure)?;
    if let Some(reason) = deferred {
        pending.get_or_insert_with(|| failure(reason));
    } else if states.is_empty() {
        return Err(missing_partition(span));
    }
    Ok(states)
}

fn run<E: ProofEngine>(
    engine: &mut E,
    branch: Branch<E::State, E::Goal>,
    steps: &[RuleFor<E>],
    dependencies: &mut BTreeSet<E::SummaryDependency>,
    pending: &mut Option<ProofFailure<E::Failure>>,
) -> Result<Vec<Branch<E::State, E::Goal>>, ProofFailure<E::Failure>> {
    let mut branches = vec![branch];
    for step in steps {
        let mut next = Vec::new();
        for Branch { state, goal } in branches {
            let unresolved = engine.unresolved_refutation(&state);
            let result = (|| -> Result<(), RuleFailure<E::Failure>> {
                let failure = |reason| ProofFailure { span: step.span, reason: ProofFailureKind::Goal(reason) };
                match &step.rule {
                    ProofRule::Show(proposition) => {
                        let states = demand_established(engine, state, proposition, step.span, pending)?;
                        for state in states {
                            let updated = engine.with_established_states(state, proposition);
                            if updated.is_empty() { return Err(missing_partition(step.span).into()); }
                            next.extend(updated.into_iter().map(|state| Branch { state, goal: goal.clone() }));
                        }
                    }
                    ProofRule::Use(application) => {
                        let conclusion = match engine.apply(&state, application).map_err(failure)? {
                            ProofUse::Verified(VerifiedApplication { conclusion, dependencies: selected }) => {
                                dependencies.extend(selected);
                                conclusion
                            }
                            ProofUse::Induction(InductiveApplication { conclusion }) => conclusion,
                        };
                        let specialized = engine.with_established_states(state, &conclusion);
                        if specialized.is_empty() { return Err(missing_partition(step.span).into()); }
                        next.extend(specialized.into_iter().map(|state| Branch { state, goal: goal.clone() }));
                    }
                    ProofRule::Rewrite { equality, occurrence } => {
                        let states = demand_established(engine, state, equality, step.span, pending)?;
                        let GoalState::Open(current) = goal else {
                            return Err(ProofFailure { span: step.span, reason: ProofFailureKind::NoOutstandingGoal }.into());
                        };
                        let rewritten = engine.rewrite(&current, equality, occurrence).map_err(failure)?;
                        for state in states {
                            dependencies.extend(engine.validate_rewrite_transport(&state, &current, &rewritten)
                                .map_err(failure)?);
                            next.push(Branch { state, goal: GoalState::Open(rewritten.clone()) });
                        }
                    }
                    ProofRule::Witness(value) => {
                        let GoalState::Open(current) = &goal else {
                            return Err(ProofFailure {
                                span: step.span,
                                reason: ProofFailureKind::NoOutstandingGoal,
                            }.into());
                        };
                        let cases = engine.witness_cases(state, current, value).map_err(failure)?;
                        if cases.is_empty() { return Err(missing_partition(step.span).into()); }
                        for (state, domain, predicate) in cases {
                            let scoped = demand_established(engine, state, &domain, step.span, pending)?;
                            for state in scoped {
                                let closes = demand_established(engine, state, &predicate, step.span, pending)?;
                                next.extend(closes.into_iter().map(|state| Branch { state, goal: GoalState::Established }));
                            }
                        }
                    }
                    ProofRule::Cases(cases) => {
                        let predicates: Vec<_> = cases.iter().map(|case| case.condition.clone()).collect();
                        let specialized = engine.partition(state, &predicates).map_err(failure)?;
                        if specialized.is_empty() {
                            // A state passed by applicable_returns was feasible.
                            // Losing it at a split is incomplete observation, not
                            // vacuity and not certification of any sibling path.
                            return Err(missing_partition(step.span).into());
                        }
                        for (index, state) in specialized {
                            let nested = match &goal {
                                GoalState::Open(current) => GoalState::Open(current.clone()),
                                GoalState::Established => GoalState::Established,
                            };
                            let case = cases.get(index).ok_or(ProofFailure {
                                span: step.span,
                                reason: ProofFailureKind::InvalidCaseSelection,
                            })?;
                            next.extend(run(engine, Branch { state, goal: nested }, &case.steps, dependencies, pending)
                                .map_err(RuleFailure::Confirmed)?);
                        }
                    }
                }
                Ok(())
            })();
            match result {
                Ok(()) => (),
                Err(RuleFailure::Local(failure)) => record_rule_failure(engine, unresolved, failure, pending)?,
                Err(RuleFailure::Confirmed(failure)) => return Err(failure),
            }
        }
        branches = next;
    }
    Ok(branches)
}

fn missing_partition<F>(span: ByteSpan) -> ProofFailure<F> {
    ProofFailure { span, reason: ProofFailureKind::MissingCasePartition }
}

/// The inputs have already been restricted to returning states for the same
/// call activation and to the applicable `where` and quantified domains.
/// No applicable returning state produces no reusable derivation.
pub fn verify_returning_states<E: ProofEngine>(
    engine: &mut E,
    returning_states: impl IntoIterator<Item = (E::State, E::Goal)>,
    goal_span: ByteSpan,
    steps: &[RuleFor<E>],
) -> Result<Option<VerifiedDerivation<E::SummaryDependency>>, ProofFailure<E::Failure>> {
    let mut dependencies = BTreeSet::new();
    let mut applicable = false;
    let mut pending_refutation = None;
    for (state, goal) in returning_states {
        engine.record_observed_dependencies(&state, &mut dependencies);
        let branches = run(engine, Branch { state, goal: GoalState::Open(goal) }, steps,
            &mut dependencies, &mut pending_refutation)?;
        for Branch { state, goal } in branches {
            let unresolved = engine.unresolved_refutation(&state);
            let closed = match goal {
                GoalState::Open(goal) => match demand_established(engine, state, &goal, goal_span,
                    &mut pending_refutation)
                {
                    Ok(closed) => closed,
                    Err(failure) => {
                        record_rule_failure(engine, unresolved, failure, &mut pending_refutation)?;
                        continue;
                    }
                },
                GoalState::Established => vec![state],
            };
            for state in closed {
                engine.record_observed_dependencies(&state, &mut dependencies);
                engine.record_closed_return(&state);
            }
            applicable = true;
        }
    }
    if let Some(failure) = pending_refutation { return Err(failure); }
    Ok(applicable.then_some(VerifiedDerivation { dependencies }))
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Facts;

    impl ProofEngine for Facts {
        type Goal = &'static str;
        type State = BTreeSet<&'static str>;
        type Use = (&'static str, bool);
        type Rewrite = (&'static str, &'static str);
        type Witness = (&'static str, &'static str);
        type SummaryDependency = &'static str;
        type Failure = &'static str;

        fn record_observed_dependencies(
            &self, state: &Self::State, dependencies: &mut BTreeSet<Self::SummaryDependency>,
        ) {
            if state.contains("automatic") { dependencies.insert("automatic"); }
        }

        fn unresolved_refutation(&self, state: &Self::State) -> Option<Self::Failure> {
            state.contains("no inhabited witness").then_some("unclosed")
        }

        fn is_deferred_failure(&self, failure: &Self::Failure) -> bool { *failure == "still open" }

        fn establish(&mut self, state: &Self::State, proposition: &Self::Goal) -> Result<(), Self::Failure> {
            state.contains(proposition).then_some(()).ok_or(*proposition)
        }

        fn establish_partition(
            &mut self, state: Self::State, proposition: &Self::Goal,
        ) -> Result<(Vec<Self::State>, Option<Self::Failure>), Self::Failure> {
            match *proposition {
                "partly known" => Ok((vec![state], Some("still open"))),
                _ => self.establish_states(state, proposition).map(|states| (states, None)),
            }
        }

        fn with_established(&mut self, mut state: Self::State, proposition: &Self::Goal) -> Self::State {
            state.insert(proposition);
            state
        }

        fn apply(&mut self, _: &Self::State, &(conclusion, verified): &Self::Use)
            -> Result<ProofUse<Self::Goal, Self::SummaryDependency>, Self::Failure>
        {
            if verified {
                Ok(ProofUse::Verified(VerifiedApplication { conclusion, dependencies: BTreeSet::from([conclusion]) }))
            } else { Err("unverified") }
        }

        fn rewrite(
            &mut self, current: &Self::Goal, _: &Self::Goal, &(selected, new): &Self::Rewrite,
        ) -> Result<Self::Goal, Self::Failure> {
            (*current == selected).then_some(new).ok_or("no matching occurrence")
        }

        fn validate_rewrite_transport(
            &mut self, state: &Self::State, _: &Self::Goal, _: &Self::Goal,
        ) -> Result<BTreeSet<Self::SummaryDependency>, Self::Failure> {
            if state.contains("distinguished") { return Err("non-substitutive equality"); }
            Ok(state.contains("rewrite-with-dependency").then_some("transport-proof").into_iter().collect())
        }

        fn witness_obligations(
            &mut self, _: &Self::State, current: &Self::Goal, value: &Self::Witness,
        ) -> Result<(Self::Goal, Self::Goal), Self::Failure> {
            (*current == "existential").then_some(*value).ok_or("not existential")
        }

        fn partition(
            &mut self, state: Self::State, predicates: &[Self::Goal],
        ) -> Result<Vec<(usize, Self::State)>, Self::Failure> {
            let cases: Vec<_> = predicates.iter().enumerate().filter(|(_, guard)| state.contains(*guard))
                .map(|(index, _)| (index, state.clone())).collect();
            if cases.len() == 1 || state.contains("two real case rows") { Ok(cases) }
            else { Err("not a partition") }
        }
    }

    const GOAL: ByteSpan = ByteSpan { start: 10, end: 20 };
    const STEP: ByteSpan = ByteSpan { start: 25, end: 30 };

    #[test]
    fn a_hypothetical_negative_does_not_hide_a_real_refutation_or_publish_success() {
        let hypothetical = BTreeSet::from(["no inhabited witness"]);
        let goal_span = ByteSpan::new(0, 1);
        assert!(matches!(verify_returning_states(&mut Facts,
            [(hypothetical.clone(), "first"), (BTreeSet::new(), "real")], goal_span, &[]),
            Err(ProofFailure { reason: ProofFailureKind::Goal("real"), .. })));
        assert!(matches!(verify_returning_states(&mut Facts,
            [(hypothetical, "first"), (BTreeSet::from(["real"]), "real")], goal_span, &[]),
            Err(ProofFailure { reason: ProofFailureKind::Goal("unclosed"), .. })));
    }

    #[test]
    fn a_deferred_nested_rule_preserves_both_real_refutation_and_no_partial_certificate() {
        let state = BTreeSet::from(["two real case rows", "left", "right", "goal"]);
        let make_cases = |right| [ProofStep { span: STEP, rule: ProofRule::Cases(vec![
            ProofCase { condition: "left", steps: vec![ProofStep { span: STEP, rule: ProofRule::Show("still open") }] },
            ProofCase { condition: "right", steps: vec![ProofStep { span: GOAL, rule: ProofRule::Show(right) }] },
        ]) }];
        assert_eq!(verify_returning_states(&mut Facts, [(state.clone(), "goal")], GOAL, &make_cases("false")),
            Err(ProofFailure { span: GOAL, reason: ProofFailureKind::Goal("false") }));
        assert_eq!(verify_returning_states(&mut Facts, [(state, "goal")], GOAL, &make_cases("goal")),
            Err(ProofFailure { span: STEP, reason: ProofFailureKind::Goal("still open") }));
    }

    #[test]
    fn known_rows_can_refute_a_later_step_without_clearing_pending_establishment() {
        let state = BTreeSet::from(["goal"]);
        let steps = |later| [
            ProofStep { span: STEP, rule: ProofRule::Show("partly known") },
            ProofStep { span: GOAL, rule: ProofRule::Show(later) },
        ];
        assert_eq!(verify_returning_states(&mut Facts, [(state.clone(), "goal")], GOAL, &steps("false")),
            Err(ProofFailure { span: GOAL, reason: ProofFailureKind::Goal("false") }));
        assert_eq!(verify_returning_states(&mut Facts, [(state, "goal")], GOAL, &steps("goal")),
            Err(ProofFailure { span: STEP, reason: ProofFailureKind::Goal("still open") }));
    }

    #[test]
    fn an_empty_body_requires_every_returning_state_to_establish_the_goal() {
        let passes = (BTreeSet::from(["bound"]), "bound");
        let fails = (BTreeSet::from(["other"]), "bound");
        assert!(verify_returning_states(&mut Facts, [], GOAL, &[]).unwrap().is_none());
        assert!(verify_returning_states(&mut Facts, [passes.clone()], GOAL, &[]).unwrap().is_some());
        assert_eq!(
            verify_returning_states(&mut Facts, [passes, fails], GOAL, &[]),
            Err(ProofFailure { span: GOAL, reason: ProofFailureKind::Goal("bound") }),
        );
    }

    #[test]
    fn an_established_equality_does_not_authorize_observably_different_rewrite() {
        let state = BTreeSet::from(["equal", "new", "distinguished"]);
        let steps = [ProofStep { span: STEP, rule: ProofRule::Rewrite { equality: "equal", occurrence: ("old", "new") } }];
        assert_eq!(verify_returning_states(&mut Facts, [(state, "old")], GOAL, &steps),
            Err(ProofFailure { span: STEP, reason: ProofFailureKind::Goal("non-substitutive equality") }));
    }

    #[test]
    fn rewrite_retains_the_transport_dependency_without_retaining_probe_state() {
        let state = BTreeSet::from(["equal", "new", "rewrite-with-dependency"]);
        let steps = [ProofStep { span: STEP, rule: ProofRule::Rewrite { equality: "equal", occurrence: ("old", "new") } }];
        let proof = verify_returning_states(&mut Facts, [(state, "old")], GOAL, &steps)
            .unwrap().unwrap();
        assert_eq!(proof.dependencies(), &BTreeSet::from(["transport-proof"]));
    }

    #[test]
    fn use_records_only_the_dependency_for_the_selected_branch() {
        let steps = [ProofStep {
            span: STEP,
            rule: ProofRule::Cases(vec![
                ProofCase { condition: "left", steps: vec![ProofStep { span: STEP, rule: ProofRule::Use(("verified", true)) }] },
                ProofCase { condition: "right", steps: vec![ProofStep { span: STEP, rule: ProofRule::Use(("unverified", false)) }] },
            ]),
        }];
        let states = [(BTreeSet::from(["left"]), "verified")];
        let derivation = verify_returning_states(&mut Facts, states, GOAL, &steps).unwrap().unwrap();
        assert_eq!(derivation.dependencies(), &BTreeSet::from(["verified"]));
        let states = [(BTreeSet::from(["right"]), "unverified")];
        assert!(verify_returning_states(&mut Facts, states, GOAL, &steps).is_err());
    }

    #[test]
    fn automatic_refinement_is_a_dependency_even_when_the_body_is_empty() {
        let applicable = (BTreeSet::from(["bound", "automatic"]), "bound");
        let certificate = verify_returning_states(&mut Facts, [applicable], GOAL, &[]).unwrap().unwrap();
        assert_eq!(certificate.dependencies(), &BTreeSet::from(["automatic"]));
    }

    #[test]
    fn supplied_witness_is_not_itself_evidence_for_its_domain_or_predicate() {
        let step = [ProofStep { span: STEP, rule: ProofRule::Witness(("domain", "predicate")) }];
        let states = [(BTreeSet::from(["predicate"]), "existential")];
        assert_eq!(
            verify_returning_states(&mut Facts, states, GOAL, &step),
            Err(ProofFailure { span: STEP, reason: ProofFailureKind::Goal("domain") }),
        );
        let states = [(BTreeSet::from(["domain", "predicate"]), "existential")];
        assert!(verify_returning_states(&mut Facts, states, GOAL, &step).unwrap().is_some());
    }
}

/// An exact analysis context, not a vector of argument values. The symbolic
/// engine supplies an identity that also distinguishes selected callable,
/// activation, memory observations, and reachable path context.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ProofContext<P, C> {
    pub declaration: P,
    pub observation: C,
}

#[derive(Debug, Eq, PartialEq)]
pub enum ProofAuthorityError<E> {
    DependencyCycle,
    NotVerifyingCurrentProof,
    UnestablishedDecrease,
    UnverifiedDependency,
    OutsideApplicability,
    Derivation(E),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProofVerificationStatus {
    NotVerified,
    NoApplicableStates,
    Verified,
}

/// Tracks in-flight declarations separately from fact summaries. It is local
/// to one Check snapshot; persistence or reuse across edits is not this
/// authority's responsibility.
pub struct ProofAuthority<P, C> {
    stack: Vec<ProofContext<P, C>>,
    active_declarations: BTreeSet<P>,
    focused: bool,
    verified: BTreeMap<ProofContext<P, C>, VerifiedDerivation<ProofContext<P, C>>>,
    dependents: BTreeMap<ProofContext<P, C>, BTreeSet<ProofContext<P, C>>>,
    empty: BTreeSet<ProofContext<P, C>>,
    declaration_edges: BTreeMap<P, BTreeMap<P, usize>>,
}

impl<P, C> Default for ProofAuthority<P, C> {
    fn default() -> Self {
        Self {
            stack: Vec::new(),
            active_declarations: BTreeSet::new(),
            focused: false,
            verified: BTreeMap::new(),
            dependents: BTreeMap::new(),
            empty: BTreeSet::new(),
            declaration_edges: BTreeMap::new(),
        }
    }
}

impl<P: Ord + Clone, C: Ord + Clone> ProofAuthority<P, C> {
    /// Retire one context and every verified derivation depending on it.
    /// Separate activations or unrelated declarations are not touched.
    pub fn invalidate(&mut self, context: &ProofContext<P, C>) {
        if self.focused { return; }
        let mut work = VecDeque::from([context.clone()]);
        while let Some(invalidated) = work.pop_front() {
            self.empty.remove(&invalidated);
            if let Some(consumers) = self.dependents.remove(&invalidated) {
                work.extend(consumers);
            }
            let Some(certificate) = self.verified.remove(&invalidated) else { continue };
            for dependency in certificate.dependencies {
                if let Some(consumers) = self.dependents.get_mut(&dependency) {
                    consumers.remove(&invalidated);
                    if consumers.is_empty() {
                        self.dependents.remove(&dependency);
                    }
                }
                if let Some(edges) = self.declaration_edges.get_mut(&invalidated.declaration) {
                    if let Some(count) = edges.get_mut(&dependency.declaration) {
                        *count -= 1;
                        if *count == 0 { edges.remove(&dependency.declaration); }
                    }
                    if edges.is_empty() {
                        self.declaration_edges.remove(&invalidated.declaration);
                    }
                }
            }
        }
    }

    fn reaches_declaration(&self, start: &P, mut target: impl FnMut(&P) -> bool) -> bool {
        let mut visited = BTreeSet::new();
        let mut work = vec![start];
        while let Some(now) = work.pop() {
            if !visited.insert(now) { continue; }
            if target(now) { return true; }
            if let Some(edges) = self.declaration_edges.get(now) {
                work.extend(edges.keys());
            }
        }
        false
    }

    fn enter(&mut self, context: &ProofContext<P, C>) {
        let inserted = self.active_declarations.insert(context.declaration.clone());
        debug_assert!(inserted);
        self.stack.push(context.clone());
    }

    fn leave(&mut self) {
        let departed = self.stack.pop().expect("active proof declaration");
        let was_active = self.active_declarations.remove(&departed.declaration);
        debug_assert!(was_active);
    }

    /// Before passing a fact into a still-running ancestor, check both its
    /// exact certificate and whether that ancestor would create a cycle by
    /// depending on it. A scheduler must retain the original state whenever
    /// the certificate may not refine it.
    pub fn allows_ordinary_dependency(&self, consumer: &P, proof: &ProofContext<P, C>) -> bool {
        self.verified.contains_key(proof)
            && !self.reaches_declaration(&proof.declaration, |declaration|
                declaration == consumer || self.active_declarations.contains(declaration))
    }

    /// Run the same authority checks in an isolated induction. No focused
    /// premise or derived conclusion can enter the ordinary registry. The
    /// caller has to use this result through a returning-only continuation
    /// of the same context, not through apply_verified.
    pub fn verify_returning_induction<E>(
        &mut self, context: ProofContext<P, C>,
        derive: impl FnOnce(&mut Self) -> Result<Option<VerifiedDerivation<ProofContext<P, C>>>, E>,
    ) -> Result<Option<ReturningInduction<ProofContext<P, C>>>, ProofAuthorityError<E>> {
        if self.active_declarations.contains(&context.declaration) {
            return Err(ProofAuthorityError::DependencyCycle);
        }
        // Share the read-only dependency registry rather than cloning it.
        // Neither verify nor invalidate can publish or retire a certificate
        // during this nested hypothetical execution.
        let previous_focus = std::mem::replace(&mut self.focused, true);
        self.enter(&context);
        let result = derive(self);
        self.leave();
        self.focused = previous_focus;
        let Some(derivation) = result.map_err(ProofAuthorityError::Derivation)? else { return Ok(None); };
        self.validate_dependencies(&context, &derivation)?;
        Ok(Some(ReturningInduction { context, derivation }))
    }

    /// Install coverage for an exact observed return after its caller
    /// has independently certified the complete return relation (and
    /// paired both its live observations). This does not itself prove the
    /// call returns. A returning-only certificate for another declaration
    /// is never interchangeable, and dependencies are checked again.
    pub(crate) fn record_exact_return_coverage(
        &mut self, context: ProofContext<P, C>, induction: Option<ReturningInduction<ProofContext<P, C>>>,
    ) -> Result<(), ProofAuthorityError<std::convert::Infallible>> {
        if induction.as_ref().is_some_and(|cert| cert.context.declaration != context.declaration) {
            return Err(ProofAuthorityError::UnverifiedDependency);
        }
        self.verify(context, |_| Ok(induction.map(|cert| cert.derivation)))
    }

    fn validate_dependencies<E>(
        &self, context: &ProofContext<P, C>, summary: &VerifiedDerivation<ProofContext<P, C>>,
    ) -> Result<(), ProofAuthorityError<E>> {
        let mut checked_declarations = BTreeSet::new();
        for dependency in &summary.dependencies {
            if checked_declarations.insert(&dependency.declaration)
                && self.reaches_declaration(&dependency.declaration, |declaration|
                    declaration == &context.declaration)
            {
                return Err(ProofAuthorityError::DependencyCycle);
            }
            if !self.verified.contains_key(dependency) {
                return Err(ProofAuthorityError::UnverifiedDependency);
            }
        }
        Ok(())
    }

    /// Supersedes any previous certificate for this context. Even when a
    /// derivation previously succeeded, a failed or vacuous new result must
    /// retire dependents of the prior proof, not silently keep old facts.
    pub fn verify<E>(
        &mut self,
        context: ProofContext<P, C>,
        derive: impl FnOnce(&mut Self) -> Result<Option<VerifiedDerivation<ProofContext<P, C>>>, E>,
    ) -> Result<(), ProofAuthorityError<E>> {
        if self.focused { return Err(ProofAuthorityError::UnverifiedDependency); }
        if self.active_declarations.contains(&context.declaration) {
            return Err(ProofAuthorityError::DependencyCycle);
        }
        self.invalidate(&context);
        self.enter(&context);
        let result = derive(self);
        self.leave();
        if let Some(summary) = result.map_err(ProofAuthorityError::Derivation)? {
            self.validate_dependencies(&context, &summary)?;
            for dependency in &summary.dependencies {
                self.dependents.entry(dependency.clone()).or_default().insert(context.clone());
                let edges = self.declaration_edges.entry(context.declaration.clone()).or_default();
                *edges.entry(dependency.declaration.clone()).or_default() += 1;
            }
            self.verified.insert(context, summary);
        } else {
            self.empty.insert(context);
        }
        Ok(())
    }

    /// A proof under verification may not use its own or any active
    /// ancestor's conclusion as an ordinary summary, even if the code
    /// previously verified a different activation with equal arguments.
    pub fn verified(
        &self,
        context: &ProofContext<P, C>,
    ) -> Result<Option<&VerifiedDerivation<ProofContext<P, C>>>, ProofAuthorityError<std::convert::Infallible>> {
        if !self.active_declarations.is_empty()
            && self.reaches_declaration(&context.declaration, |declaration|
                self.active_declarations.contains(declaration))
        {
            return Err(ProofAuthorityError::DependencyCycle);
        }
        Ok(self.verified.get(context))
    }

    pub fn status(&self, context: &ProofContext<P, C>)
        -> Result<ProofVerificationStatus, ProofAuthorityError<std::convert::Infallible>>
    {
        if self.verified(context)?.is_some() {
            Ok(ProofVerificationStatus::Verified)
        } else if self.empty.contains(context) {
            Ok(ProofVerificationStatus::NoApplicableStates)
        } else {
            Ok(ProofVerificationStatus::NotVerified)
        }
    }

    /// Apply the conclusion of an already verified proof to the selected
    /// concrete context. `instantiate` must establish the proof's entry
    /// domain for every incoming state and return a conclusion over this
    /// observation only. `None` means the domain does not cover the use.
    /// Unresolved symbolic evaluation must be returned as an error instead.
    pub fn apply_verified<G, E>(
        &self,
        context: &ProofContext<P, C>,
        instantiate: impl FnOnce(&C) -> Result<Option<G>, E>,
    ) -> Result<ProofUse<G, ProofContext<P, C>>, ProofAuthorityError<E>> {
        match self.status(context).map_err(|_| ProofAuthorityError::DependencyCycle)? {
            ProofVerificationStatus::Verified => {}
            ProofVerificationStatus::NoApplicableStates => return Err(ProofAuthorityError::OutsideApplicability),
            ProofVerificationStatus::NotVerified => return Err(ProofAuthorityError::UnverifiedDependency),
        }
        let conclusion = instantiate(&context.observation)
            .map_err(ProofAuthorityError::Derivation)?
            .ok_or(ProofAuthorityError::OutsideApplicability)?;
        Ok(ProofUse::Verified(VerifiedApplication { conclusion, dependencies: BTreeSet::from([context.clone()]) }))
    }

    /// Authorize a conclusion assembled from several exact verified
    /// contexts. The assembler must verify that their eligible partitions
    /// cover the application space and record only the contexts it used.
    pub fn apply_partitioned<G, E>(
        &self,
        contexts: BTreeSet<ProofContext<P, C>>,
        assemble: impl FnOnce() -> Result<Option<G>, E>,
    ) -> Result<ProofUse<G, ProofContext<P, C>>, ProofAuthorityError<E>> {
        if contexts.is_empty() {
            return Err(ProofAuthorityError::UnverifiedDependency);
        }
        for context in &contexts {
            match self.status(context).map_err(|_| ProofAuthorityError::DependencyCycle)? {
                ProofVerificationStatus::Verified => {}
                ProofVerificationStatus::NoApplicableStates => return Err(ProofAuthorityError::OutsideApplicability),
                ProofVerificationStatus::NotVerified => return Err(ProofAuthorityError::UnverifiedDependency),
            }
        }
        let conclusion = assemble().map_err(ProofAuthorityError::Derivation)?
            .ok_or(ProofAuthorityError::OutsideApplicability)?;
        Ok(ProofUse::Verified(VerifiedApplication { conclusion, dependencies: contexts }))
    }

    /// Checks the identity of the current induction, asks the shared symbolic
    /// engine to establish strict descent in the active path, and does not
    /// publish or cache the resulting hypothesis.
    pub fn induct<G>(
        &self, declaration: &P, conclusion: G,
        establish_strict_descent: impl FnOnce(&ProofContext<P, C>) -> bool,
    ) -> Result<ProofUse<G, ProofContext<P, C>>, ProofAuthorityError<std::convert::Infallible>> {
        self.induct_checked(declaration, conclusion, |context|
            Ok::<_, std::convert::Infallible>(establish_strict_descent(context)))
    }

    /// Apply a typed self-use using measures observed by the Check engine.
    /// The active observation determines the current measure; comparisons
    /// and refinements stay in the existing symbolic engine.
    pub fn induct_lexicographic<G, V, S, Q, E>(
        &self,
        declaration: &P,
        conclusion: G,
        incoming: S,
        measures: impl FnOnce(&ProofContext<P, C>) -> Result<(Vec<V>, Vec<V>), E>,
        compare: impl FnMut(&S, MeasureComparison, &V, &V) -> Option<Q>,
        refine: impl FnMut(&S, &Q, bool) -> Vec<S>,
    ) -> Result<ProofUse<G, ProofContext<P, C>>, ProofAuthorityError<InductionMeasureFailure<S, E>>> {
        self.check_lexicographic_descent(declaration, incoming, measures, compare, refine)?;
        Ok(ProofUse::Induction(InductiveApplication { conclusion }))
    }

    pub(crate) fn active_observation_for(&self, declaration: &P) -> Option<&C> {
        self.stack.last().filter(|active| &active.declaration == declaration)
            .map(|active| &active.observation)
    }

    /// Check the descent side condition without constructing a hypothesis.
    /// Eligibility of the conclusion and the call's proof-domain coverage
    /// belong to the separate return/citation checks.
    pub fn check_lexicographic_descent<V, S, Q, E>(
        &self,
        declaration: &P,
        incoming: S,
        measures: impl FnOnce(&ProofContext<P, C>) -> Result<(Vec<V>, Vec<V>), E>,
        compare: impl FnMut(&S, MeasureComparison, &V, &V) -> Option<Q>,
        refine: impl FnMut(&S, &Q, bool) -> Vec<S>,
    ) -> Result<(), ProofAuthorityError<InductionMeasureFailure<S, E>>> {
        let current = self.stack.last().filter(|active| &active.declaration == declaration)
            .ok_or(ProofAuthorityError::NotVerifyingCurrentProof)?;
        let observed = |error| ProofAuthorityError::Derivation(error);
        let (next, current) = measures(current)
            .map_err(|error| observed(InductionMeasureFailure::Observation(error)))?;
        match partition_lexicographic_descent(&next, &current, incoming, compare, refine)
            .map_err(|error| observed(InductionMeasureFailure::InvalidShape(error)))?
        {
            DescentPartition::Descending => Ok(()),
            DescentPartition::Nondecreasing(witness) => Err(observed(InductionMeasureFailure::Nondecreasing(witness))),
            DescentPartition::Open => Err(observed(InductionMeasureFailure::Open)),
        }
    }

    /// A pending symbolic comparison is not a counterexample or an
    /// unsuccessful induction; the engine must propagate it as work.
    pub fn induct_checked<G, E>(
        &self, declaration: &P, conclusion: G,
        establish_strict_descent: impl FnOnce(&ProofContext<P, C>) -> Result<bool, E>,
    ) -> Result<ProofUse<G, ProofContext<P, C>>, ProofAuthorityError<E>> {
        let current = self.stack.last()
            .filter(|active| &active.declaration == declaration)
            .ok_or(ProofAuthorityError::NotVerifyingCurrentProof)?;
        if !establish_strict_descent(current).map_err(ProofAuthorityError::Derivation)? {
            return Err(ProofAuthorityError::UnestablishedDecrease);
        }
        Ok(ProofUse::Induction(InductiveApplication { conclusion }))
    }
}

#[cfg(test)]
mod authority_tests {
    use super::*;

    fn key(declaration: &str, observation: u8) -> ProofContext<&str, u8> {
        ProofContext { declaration, observation }
    }

    #[test]
    fn verified_empty_domain_supplies_no_fact_and_is_not_pending_verification() {
        let mut authority = ProofAuthority::default();
        let context = key("empty", 1);
        authority.verify(context.clone(), |_| Ok::<_, ()>(None)).unwrap();
        assert_eq!(authority.status(&context), Ok(ProofVerificationStatus::NoApplicableStates));
        assert!(authority.verified(&context).unwrap().is_none());
        let result = authority.apply_verified(&context, |_| -> Result<Option<u8>, ()> {
            panic!("a vacuous proof cannot supply a conclusion");
        });
        assert!(matches!(result, Err(ProofAuthorityError::OutsideApplicability)));
        authority.invalidate(&context);
        assert_eq!(authority.status(&context), Ok(ProofVerificationStatus::NotVerified));
    }

    #[test]
    fn application_cannot_instantiate_an_unverified_or_uncovered_observation() {
        let mut authority = ProofAuthority::default();
        let established = key("bound", 1);
        authority.verify(established.clone(), |_| Ok::<_, ()>(Some(certificate()))).unwrap();
        let unrelated = key("bound", 2);

        let missing = authority.apply_verified(&unrelated, |_| -> Result<Option<u8>, ()> {
            panic!("do not instantiate a different call's conclusion");
        });
        assert!(matches!(missing, Err(ProofAuthorityError::UnverifiedDependency)));
        let outside = authority.apply_verified(&established, |_| Ok::<Option<u8>, ()>(None));
        assert!(matches!(outside, Err(ProofAuthorityError::OutsideApplicability)));
        let pending = authority.apply_verified(&established, |_| Err::<Option<u8>, _>("pending symbolic refinement"));
        assert!(matches!(pending, Err(ProofAuthorityError::Derivation("pending symbolic refinement"))));
        let applicable = authority.apply_verified(&established, |activation| Ok::<_, ()>(Some(*activation)));
        assert!(matches!(applicable, Ok(ProofUse::Verified(VerifiedApplication { conclusion: 1, dependencies })) if dependencies == BTreeSet::from([established])));
    }

    fn certificate() -> VerifiedDerivation<ProofContext<&'static str, u8>> {
        VerifiedDerivation { dependencies: BTreeSet::new() }
    }

    #[test]
    fn inactive_contexts_are_exact_and_active_proofs_can_only_use_self_by_descent() {
        let mut authority = ProofAuthority::default();
        authority.verify(key("left", 1), |_| Ok::<_, ()>(Some(certificate()))).unwrap();
        assert!(authority.verified(&key("left", 1)).unwrap().is_some());
        assert!(authority.verified(&key("left", 2)).unwrap().is_none());

        authority.verify(key("left", 2), |active| {
            assert_eq!(active.verified(&key("left", 1)), Err(ProofAuthorityError::DependencyCycle));
            assert!(matches!(active.induct(&"left", "goal", |_| false),
                Err(ProofAuthorityError::UnestablishedDecrease)));
            assert!(matches!(active.induct(&"left", "goal", |current| current.observation == 2),
                Ok(ProofUse::Induction(InductiveApplication { conclusion: "goal" }))));
            Ok::<_, ()>(None)
        }).unwrap();
        assert!(authority.verified(&key("left", 2)).unwrap().is_none());
    }

    #[test]
    fn lexicographic_authority_keeps_refutation_distinct_from_open_work() {
        let mut authority = ProofAuthority::default();
        authority.verify(key("self", 5), |active| {
            let try_measure = |declaration, next, available: bool| {
                active.induct_lexicographic(
                    declaration,
                    "hypothesis",
                    (),
                    |current| Ok::<_, ()>((vec![next], vec![current.observation])),
                    |_, op, next, current| available.then(|| match op {
                        MeasureComparison::Less => next < current,
                        MeasureComparison::Equal => next == current,
                    }),
                    |_, result, sense| (*result == sense).then_some(()).into_iter().collect(),
                )
            };
            assert!(matches!(try_measure(&"self", 4, true), Ok(ProofUse::Induction(_))));
            assert!(matches!(try_measure(&"self", 5, true),
                Err(ProofAuthorityError::Derivation(InductionMeasureFailure::Nondecreasing(())))));
            assert!(matches!(try_measure(&"self", 4, false),
                Err(ProofAuthorityError::Derivation(InductionMeasureFailure::Open))));
            assert!(matches!(try_measure(&"other", 4, true),
                Err(ProofAuthorityError::NotVerifyingCurrentProof)));
            Ok::<_, ()>(None)
        }).unwrap();
        assert!(authority.verified(&key("self", 5)).unwrap().is_none());
    }

    #[test]
    fn lexicographic_authority_checks_identity_before_reading_measures() {
        let mut authority = ProofAuthority::default();
        authority.verify(key("self", 5), |active| {
            let check = |declaration, observe| {
                active.induct_lexicographic(
                    declaration, "hypothesis", (), observe,
                    |_, _, _: &u8, _| panic!("invalid measure must not compare"),
                    |_, _: &bool, _| panic!("invalid measure must not refine"),
                )
            };
            type Observation = Result<(Vec<u8>, Vec<u8>), &'static str>;
            let unavailable: fn(&ProofContext<&str, u8>) -> Observation = |_| Err("missing entry observation");
            let malformed: fn(&ProofContext<&str, u8>) -> Observation = |_| Ok((vec![3], vec![5, 7]));
            let not_called: fn(&ProofContext<&str, u8>) -> Observation = |_| panic!("wrong proof identity");
            assert!(matches!(check(&"other", not_called),
                Err(ProofAuthorityError::NotVerifyingCurrentProof)));
            assert!(matches!(check(&"self", unavailable),
                Err(ProofAuthorityError::Derivation(InductionMeasureFailure::Observation("missing entry observation")))));
            assert!(matches!(check(&"self", malformed),
                Err(ProofAuthorityError::Derivation(InductionMeasureFailure::InvalidShape(MeasureError::ShapeMismatch)))));
            Ok::<_, ()>(None)
        }).unwrap();
    }

    #[test]
    fn mutual_cycle_is_rejected_at_the_active_declaration_not_only_at_equal_arguments() {
        let mut authority = ProofAuthority::default();
        authority.verify(key("first", 1), |first| first.verify(key("second", 2), |second| {
            assert_eq!(
                second.verify(key("first", 3), |_| Ok::<_, ()>(Some(certificate()))),
                Err(ProofAuthorityError::DependencyCycle),
            );
            Ok::<_, ()>(Some(certificate()))
        }).map(|_| Some(certificate()))).unwrap();
    }

    #[test]
    fn verified_paths_cannot_form_a_cycle_through_another_activation() {
        let mut authority = ProofAuthority::default();
        let older_a = key("a", 1);
        let b = key("b", 2);
        let newer_a = key("a", 3);
        authority.verify(older_a.clone(), |_| Ok::<_, ()>(Some(certificate()))).unwrap();
        authority.verify(b.clone(), |_| Ok::<_, ()>(Some(VerifiedDerivation {
            dependencies: BTreeSet::from([older_a]),
        }))).unwrap();
        assert!(!authority.allows_ordinary_dependency(&"a", &b));
        assert!(!authority.allows_ordinary_dependency(&"b", &b));
        assert!(authority.allows_ordinary_dependency(&"unrelated", &b));
        assert!(!authority.allows_ordinary_dependency(&"unrelated", &key("b", 4)));
        assert_eq!(
            authority.verify(newer_a, |current| {
                assert_eq!(current.verified(&b), Err(ProofAuthorityError::DependencyCycle));
                Ok::<_, ()>(Some(VerifiedDerivation { dependencies: BTreeSet::from([b]) }))
            }),
            Err(ProofAuthorityError::DependencyCycle),
        );
    }

    #[test]
    fn a_diamond_checks_each_declaration_once_and_cannot_reenter_an_older_active_proof() {
        let mut authority = ProofAuthority::default();
        for (declaration, dependencies) in [
            ("base", &[][..]), ("left", &["base"][..]), ("right", &["base"][..]),
            ("top", &["left", "right"][..]),
        ] {
            authority.verify(key(declaration, 1), |_| Ok::<_, ()>(Some(VerifiedDerivation {
                dependencies: dependencies.iter().map(|declaration| key(declaration, 1)).collect(),
            }))).unwrap();
        }
        let mut visited = BTreeSet::new();
        assert!(!authority.reaches_declaration(&"top", |declaration| {
            assert!(visited.insert(*declaration));
            false
        }));
        assert_eq!(visited, BTreeSet::from(["base", "left", "right", "top"]));
        authority.verify(key("base", 2), |outer| {
            outer.verify(key("inner", 1), |inner| {
                assert_eq!(inner.status(&key("top", 1)), Err(ProofAuthorityError::DependencyCycle));
                assert!(!inner.allows_ordinary_dependency(&"unrelated", &key("top", 1)));
                Ok::<_, ()>(None)
            })?;
            Ok::<_, ProofAuthorityError<()>>(None)
        }).unwrap();
        assert!(authority.allows_ordinary_dependency(&"unrelated", &key("top", 1)));
    }

    #[test]
    fn invalidating_a_context_retires_only_dependents_of_that_observation() {
        let mut authority = ProofAuthority::default();
        let a1 = key("a", 1);
        let a2 = key("a", 2);
        let b = key("b", 3);
        authority.verify(a1.clone(), |_| Ok::<_, ()>(Some(certificate()))).unwrap();
        authority.verify(a2.clone(), |_| Ok::<_, ()>(Some(certificate()))).unwrap();
        authority.verify(b.clone(), |_| Ok::<_, ()>(Some(VerifiedDerivation {
            dependencies: BTreeSet::from([a1.clone()]),
        }))).unwrap();
        authority.invalidate(&a1);
        assert!(authority.verified(&a1).unwrap().is_none());
        assert!(authority.verified(&b).unwrap().is_none());
        assert!(authority.verified(&a2).unwrap().is_some());
    }

    #[test]
    fn focused_induction_never_publishes_an_ordinary_verified_observation() {
        let mut authority = ProofAuthority::default();
        let current = key("recursive", 9);
        let ordinary = key("ordinary", 2);
        authority.verify(ordinary.clone(), |_| Ok::<_, ()>(Some(certificate()))).unwrap();
        let result = authority.verify_returning_induction(current.clone(), |focused| {
            assert!(matches!(focused.induct(&"recursive", "hypothesis", |active| active == &current),
                Ok(ProofUse::Induction(_))));
            focused.invalidate(&ordinary);
            assert_eq!(focused.status(&ordinary), Ok(ProofVerificationStatus::Verified));
            assert_eq!(focused.verify(key("unrelated", 3), |_| Ok::<_, ()>(Some(certificate()))),
                Err(ProofAuthorityError::UnverifiedDependency));
            Ok::<_, ()>(Some(certificate()))
        }).unwrap().unwrap();
        assert_eq!(result.context(), &current);
        assert!(result.dependencies().is_empty());
        assert_eq!(authority.status(&current), Ok(ProofVerificationStatus::NotVerified));
    }

    #[test]
    fn exact_observed_return_can_receive_only_coverage_of_its_own_proof() {
        let mut authority = ProofAuthority::default();
        let primary = key("strict", 1);
        let compressed = key("strict", 2);
        let stale = key("other", 2);
        let induction = authority.verify_returning_induction(primary.clone(), |_|
            Ok::<_, ()>(Some(certificate()))
        ).unwrap();
        assert_eq!(authority.record_exact_return_coverage(stale, induction),
            Err(ProofAuthorityError::UnverifiedDependency));
        let induction = authority.verify_returning_induction(primary.clone(), |_|
            Ok::<_, ()>(Some(certificate()))
        ).unwrap();
        authority.record_exact_return_coverage(compressed.clone(), induction).unwrap();
        assert_eq!(authority.status(&primary), Ok(ProofVerificationStatus::NotVerified));
        assert_eq!(authority.status(&compressed), Ok(ProofVerificationStatus::Verified));
    }

    #[test]
    fn failed_revalidation_removes_the_previous_result_for_that_context() {
        let mut authority = ProofAuthority::default();
        authority.verify(key("bound", 1), |_| Ok::<_, ()>(Some(certificate()))).unwrap();
        assert_eq!(authority.verify(key("bound", 1), |_| Err("failed")), Err(ProofAuthorityError::Derivation("failed")));
        assert!(authority.verified(&key("bound", 1)).unwrap().is_none());
    }
}

#[derive(Debug, Eq, PartialEq)]
pub enum MeasureError {
    Empty,
    ShapeMismatch,
}

/// Internal Check evidence; an open symbolic partition is not a refutation.
#[derive(Debug, Eq, PartialEq)]
pub enum InductionMeasureFailure<S, E> {
    Observation(E),
    InvalidShape(MeasureError),
    Nondecreasing(S),
    Open,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MeasureComparison {
    Less,
    Equal,
}

#[derive(Debug, Eq, PartialEq)]
pub enum DescentPartition<S> {
    Descending,
    Nondecreasing(S),
    Open,
}

/// Follow only the equal prefix of a lexicographic measure. Both cuts
/// are real Wosy comparisons on the current path. An unavailable
/// comparison cannot turn into a negative fact or prevent a decided
/// earlier coordinate from closing its exact portion of the domain.
pub fn partition_lexicographic_descent<V, S, G>(
    next: &[V],
    current: &[V],
    incoming: S,
    mut compare: impl FnMut(&S, MeasureComparison, &V, &V) -> Option<G>,
    mut refine: impl FnMut(&S, &G, bool) -> Vec<S>,
) -> Result<DescentPartition<S>, MeasureError> {
    if next.len() != current.len() {
        return Err(MeasureError::ShapeMismatch);
    }
    if next.is_empty() { return Err(MeasureError::Empty); }
    let mut prefix = vec![incoming];
    let mut unresolved = false;
    for (ordinal, (smaller, larger)) in next.iter().zip(current).enumerate() {
        let last = ordinal + 1 == next.len();
        let mut equal_prefix = Vec::new();
        for path in prefix {
            if let Some(less) = compare(&path, MeasureComparison::Less, smaller, larger) {
                // A strictly smaller coordinate settles the true arm.
                // Only its false arm could still require the suffix.
                for not_smaller in refine(&path, &less, false) {
                    if last { return Ok(DescentPartition::Nondecreasing(not_smaller)); }
                    if let Some(equal) = compare(&not_smaller, MeasureComparison::Equal, smaller, larger) {
                        if let Some(failed) = refine(&not_smaller, &equal, false).into_iter().next() {
                            return Ok(DescentPartition::Nondecreasing(failed));
                        }
                        equal_prefix.extend(refine(&not_smaller, &equal, true));
                    } else { unresolved = true; }
                }
            } else if let Some(equal) = compare(&path, MeasureComparison::Equal, smaller, larger) {
                // Equal is sufficient to enter the suffix regardless of
                // whether the less-than query itself is available.
                let equal = (refine(&path, &equal, true), refine(&path, &equal, false));
                if last {
                    if let Some(failed) = equal.0.into_iter().next() {
                        return Ok(DescentPartition::Nondecreasing(failed));
                    }
                } else {
                    equal_prefix.extend(equal.0);
                }
                unresolved |= !equal.1.is_empty();
            } else {
                unresolved = true;
            }
        }
        if equal_prefix.is_empty() { break; }
        prefix = equal_prefix;
    }
    Ok(if unresolved { DescentPartition::Open } else { DescentPartition::Descending })
}

#[cfg(test)]
mod measure_tests {
    use super::*;

    fn descent(next: &[u8], current: &[u8]) -> Result<DescentPartition<()>, MeasureError> {
        partition_lexicographic_descent(next, current, (), |_, comparison, left, right| Some(match comparison {
            MeasureComparison::Less => left < right,
            MeasureComparison::Equal => left == right,
        }), |_, condition, sense| (*condition == sense).then_some(()).into_iter().collect())
    }

    #[test]
    fn lexicographic_descent_requires_a_strict_coordinate_under_its_equal_prefix() {
        use DescentPartition::{Descending, Nondecreasing};
        assert_eq!(descent(&[1, 9], &[2, 0]), Ok(Descending));
        assert_eq!(descent(&[1, 6], &[1, 7]), Ok(Descending));
        assert_eq!(descent(&[3, 0], &[2, 9]), Ok(Nondecreasing(())));
        assert_eq!(descent(&[3, 0], &[3, 0]), Ok(Nondecreasing(())));
        assert_eq!(descent(&[], &[]), Err(MeasureError::Empty));
        assert_eq!(descent(&[0], &[2, 9]), Err(MeasureError::ShapeMismatch));
    }

    #[test]
    fn known_prefix_never_requires_comparing_its_unavailable_suffix() {
        let certify = |head| partition_lexicographic_descent(
            &[head, 99], &[5, 99], (), |_, comparison, left, right| {
                (*left != 99).then(|| match comparison {
                    MeasureComparison::Less => left < right,
                    MeasureComparison::Equal => left == right,
                })
            }, |_, condition, sense| (*condition == sense).then_some(()).into_iter().collect(),
        );
        assert_eq!(certify(4), Ok(DescentPartition::Descending));
        assert_eq!(certify(6), Ok(DescentPartition::Nondecreasing(())));
        assert_eq!(certify(5), Ok(DescentPartition::Open));
    }

    #[test]
    fn unresolved_paths_do_not_hide_an_exact_counterexample_in_an_equal_prefix() {
        // Slot 0 decides one input, leaves one open, and admits one into
        // the equal prefix. An open sibling must not mask the slot 1 witness.
        let certify = |suffix_less| partition_lexicographic_descent(
            &[0, 1], &[0, 0], 0b111u8, |path, comparison, slot, _| {
                match (*path, *slot, comparison) {
                    (0b111, 0, MeasureComparison::Less) => Some(0b001),
                    (0b100, 0, MeasureComparison::Equal) => Some(0b100),
                    (0b100, 1, MeasureComparison::Less) => Some(suffix_less),
                    _ => None,
                }
            }, |path, mask, sense| {
                if (*path, *mask, sense) == (0b111, 0b001, false) {
                    return vec![0b010, 0b100];
                }
                let surviving = *path & if sense { *mask } else { !*mask };
                (surviving != 0).then_some(surviving).into_iter().collect()
            });
        assert_eq!(certify(0b000), Ok(DescentPartition::Nondecreasing(0b100)));
        assert_eq!(certify(0b100), Ok(DescentPartition::Open));
    }
}
