//! Demand-driven proof rule dispatch. This layer does not execute a Wosy
//! function or evaluate a Wosy expression; state operations belong to the
//! one symbolic engine used by Check.

use std::collections::BTreeSet;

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
    Verified { conclusion: G, dependency: K },
    Induction { conclusion: G },
}

pub trait ProofEngine {
    type Goal: Clone;
    type State: Clone;
    type Use;
    type Rewrite;
    type Witness;
    type SummaryDependency: Ord;
    type Failure;

    /// Answer only after refining this query. Failure may retain a symbolic
    /// witness, but unresolved facts never authorize a proof.
    fn establish(&mut self, state: &Self::State, proposition: &Self::Goal)
        -> Result<(), Self::Failure>;

    /// Insert a verified proposition into the local derivation context.
    fn with_established(&mut self, state: Self::State, proposition: &Self::Goal) -> Self::State;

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

    /// Return the remaining obligations (domain and predicate) for this
    /// witness. The kernel proves each as a separate obligation.
    fn witness_obligations(
        &mut self, state: &Self::State, current: &Self::Goal, value: &Self::Witness,
    ) -> Result<(Self::Goal, Self::Goal), Self::Failure>;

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

enum GoalState<G> {
    Open(G),
    Established,
}

struct Branch<S, G> {
    state: S,
    goal: GoalState<G>,
}

fn run<E: ProofEngine>(
    engine: &mut E,
    branch: Branch<E::State, E::Goal>,
    steps: &[RuleFor<E>],
    dependencies: &mut BTreeSet<E::SummaryDependency>,
) -> Result<Vec<Branch<E::State, E::Goal>>, ProofFailure<E::Failure>> {
    let mut branches = vec![branch];
    for step in steps {
        let mut next = Vec::new();
        for Branch { state, goal } in branches {
            let failure = |reason| ProofFailure { span: step.span, reason: ProofFailureKind::Goal(reason) };
            match &step.rule {
                ProofRule::Show(proposition) => {
                    engine.establish(&state, proposition).map_err(failure)?;
                    next.push(Branch { state: engine.with_established(state, proposition), goal });
                }
                ProofRule::Use(application) => {
                    let conclusion = match engine.apply(&state, application).map_err(failure)? {
                        ProofUse::Verified { conclusion, dependency } => {
                            dependencies.insert(dependency);
                            conclusion
                        }
                        ProofUse::Induction { conclusion } => conclusion,
                    };
                    next.push(Branch { state: engine.with_established(state, &conclusion), goal });
                }
                ProofRule::Rewrite { equality, occurrence } => {
                    engine.establish(&state, equality).map_err(failure)?;
                    let goal = match goal {
                        GoalState::Open(current) => GoalState::Open(
                            engine.rewrite(&current, equality, occurrence).map_err(failure)?,
                        ),
                        GoalState::Established => return Err(ProofFailure {
                            span: step.span,
                            reason: ProofFailureKind::NoOutstandingGoal,
                        }),
                    };
                    next.push(Branch { state, goal });
                }
                ProofRule::Witness(value) => {
                    let GoalState::Open(current) = &goal else {
                        return Err(ProofFailure {
                            span: step.span,
                            reason: ProofFailureKind::NoOutstandingGoal,
                        });
                    };
                    let (domain, predicate) = engine.witness_obligations(&state, current, value).map_err(failure)?;
                    engine.establish(&state, &domain).map_err(failure)?;
                    engine.establish(&state, &predicate).map_err(failure)?;
                    next.push(Branch { state, goal: GoalState::Established });
                }
                ProofRule::Cases(cases) => {
                    let predicates: Vec<_> = cases.iter().map(|case| case.condition.clone()).collect();
                    for (index, state) in engine.partition(state, &predicates).map_err(failure)? {
                        let nested = match &goal {
                            GoalState::Open(current) => GoalState::Open(current.clone()),
                            GoalState::Established => GoalState::Established,
                        };
                        let case = cases.get(index).ok_or(ProofFailure {
                            span: step.span,
                            reason: ProofFailureKind::InvalidCaseSelection,
                        })?;
                        next.extend(run(engine, Branch { state, goal: nested }, &case.steps, dependencies)?);
                    }
                }
            }
        }
        branches = next;
    }
    Ok(branches)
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
    for (state, goal) in returning_states {
        for branch in run(engine, Branch { state, goal: GoalState::Open(goal) }, steps, &mut dependencies)? {
            if let GoalState::Open(goal) = branch.goal {
                engine.establish(&branch.state, &goal)
                    .map_err(|reason| ProofFailure { span: goal_span, reason: ProofFailureKind::Goal(reason) })?;
            }
            applicable = true;
        }
    }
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

        fn establish(&mut self, state: &Self::State, proposition: &Self::Goal) -> Result<(), Self::Failure> {
            state.contains(proposition).then_some(()).ok_or(*proposition)
        }

        fn with_established(&mut self, mut state: Self::State, proposition: &Self::Goal) -> Self::State {
            state.insert(proposition);
            state
        }

        fn apply(&mut self, _: &Self::State, &(conclusion, verified): &Self::Use)
            -> Result<ProofUse<Self::Goal, Self::SummaryDependency>, Self::Failure>
        {
            if verified { Ok(ProofUse::Verified { conclusion, dependency: conclusion }) } else { Err("unverified") }
        }

        fn rewrite(
            &mut self, current: &Self::Goal, _: &Self::Goal, &(selected, new): &Self::Rewrite,
        ) -> Result<Self::Goal, Self::Failure> {
            (*current == selected).then_some(new).ok_or("no matching occurrence")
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
            if cases.len() == 1 { Ok(cases) } else { Err("not a partition") }
        }
    }

    const GOAL: ByteSpan = ByteSpan { start: 10, end: 20 };
    const STEP: ByteSpan = ByteSpan { start: 25, end: 30 };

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
    Derivation(E),
}

/// Tracks in-flight declarations separately from fact summaries. It is local
/// to one Check snapshot; persistence or reuse across edits is not this
/// authority's responsibility.
pub struct ProofAuthority<P, C, K> {
    stack: Vec<ProofContext<P, C>>,
    verified: std::collections::BTreeMap<ProofContext<P, C>, VerifiedDerivation<K>>,
}

impl<P, C, K> Default for ProofAuthority<P, C, K> {
    fn default() -> Self {
        Self { stack: Vec::new(), verified: std::collections::BTreeMap::new() }
    }
}

impl<P: Ord + Clone, C: Ord + Clone, K> ProofAuthority<P, C, K> {
    /// Supersedes any previous certificate for this context. Even when a
    /// derivation previously succeeded, a failed or vacuous new result is
    /// not allowed to leave that old certificate installed.
    pub fn verify<E>(
        &mut self,
        context: ProofContext<P, C>,
        derive: impl FnOnce(&mut Self) -> Result<Option<VerifiedDerivation<K>>, E>,
    ) -> Result<(), ProofAuthorityError<E>> {
        if self.stack.iter().any(|active| active.declaration == context.declaration) {
            return Err(ProofAuthorityError::DependencyCycle);
        }
        self.verified.remove(&context);
        self.stack.push(context.clone());
        let result = derive(self);
        self.stack.pop();
        if let Some(summary) = result.map_err(ProofAuthorityError::Derivation)? {
            self.verified.insert(context, summary);
        }
        Ok(())
    }

    /// A proof under verification may not use its own or any active
    /// ancestor's conclusion as an ordinary summary, even if the code
    /// previously verified a different activation with equal arguments.
    pub fn verified(
        &self,
        context: &ProofContext<P, C>,
    ) -> Result<Option<&VerifiedDerivation<K>>, ProofAuthorityError<std::convert::Infallible>> {
        if self.stack.iter().any(|active| active.declaration == context.declaration) {
            return Err(ProofAuthorityError::DependencyCycle);
        }
        Ok(self.verified.get(context))
    }

    /// Checks the identity of the current induction, asks the shared symbolic
    /// engine to establish strict descent in the active path, and does not
    /// publish or cache the resulting hypothesis.
    pub fn induct<G>(
        &self, declaration: &P, conclusion: G,
        establish_strict_descent: impl FnOnce(&ProofContext<P, C>) -> bool,
    ) -> Result<ProofUse<G, K>, ProofAuthorityError<std::convert::Infallible>> {
        let current = self.stack.last()
            .filter(|active| &active.declaration == declaration)
            .ok_or(ProofAuthorityError::NotVerifyingCurrentProof)?;
        if !establish_strict_descent(current) {
            return Err(ProofAuthorityError::UnestablishedDecrease);
        }
        Ok(ProofUse::Induction { conclusion })
    }
}

#[cfg(test)]
mod authority_tests {
    use super::*;

    fn key(declaration: &str, observation: u8) -> ProofContext<&str, u8> {
        ProofContext { declaration, observation }
    }

    fn certificate() -> VerifiedDerivation<()> {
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
                Ok(ProofUse::Induction { conclusion: "goal" })));
            Ok::<_, ()>(None)
        }).unwrap();
        assert!(authority.verified(&key("left", 2)).unwrap().is_none());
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
    fn failed_revalidation_removes_the_previous_result_for_that_context() {
        let mut authority = ProofAuthority::default();
        authority.verify(key("bound", 1), |_| Ok::<_, ()>(Some(certificate()))).unwrap();
        assert_eq!(authority.verify(key("bound", 1), |_| Err("failed")), Err(ProofAuthorityError::Derivation("failed")));
        assert!(authority.verified(&key("bound", 1)).unwrap().is_none());
    }
}
