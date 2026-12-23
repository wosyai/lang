//! Evidence for one direct nominal root in a live Check session. Neither an
//! empty inventory nor a local derivation is a job-wide coverage decision.

pub(super) mod samples;

use super::ActivationId;
#[cfg(test)]
use super::{EvaluationIds, ExecutionPartition, PreparedExecution};
use super::proof_root::RootProofReadFailure;
use crate::proof_kernel::VerifiedDerivation;
use crate::scalar::proof::PreparedProofInstantiationError;
use crate::{PreparedProofFailure, SemanticInstanceId, SemanticLookup};
#[cfg(test)]
use crate::SemanticModuleId;
use std::convert::Infallible;
use wosy_syntax::SourceIdentity;

#[derive(Debug)]
pub(super) enum InventoryUnknown {
    WrongScope,
    UnsupportedRoot,
    UnsupportedChild,
    Companion,
    Absent,
    Unavailable,
    AmbiguousModule,
    InconsistentIndex,
}

pub(super) fn found<T>(fact: SemanticLookup<T>) -> Result<T, InventoryUnknown> {
    match fact {
        SemanticLookup::Found(value) => Ok(value),
        SemanticLookup::Absent => Err(InventoryUnknown::Absent),
        SemanticLookup::Unavailable => Err(InventoryUnknown::Unavailable),
        SemanticLookup::AmbiguousModule => Err(InventoryUnknown::AmbiguousModule),
    }
}

#[derive(Debug)]
pub(super) enum LocalObligation {
    MaterializationPending(PreparedProofInstantiationError),
    UnsupportedOwner,
    Verified(VerifiedDerivation<Infallible>),
    NoApplicableReturn,
    Pending(PreparedProofFailure<RootProofReadFailure>),
}

#[derive(Debug)]
pub(super) struct LocalDeclaration {
    pub(super) ordinal: usize,
    pub(super) source: SourceIdentity,
    pub(super) name: String,
    pub(super) outcome: LocalObligation,
}

#[derive(Debug)]
pub(super) struct DirectRootEvidence {
    pub(super) activation: ActivationId,
    /// The selector for this slice is the nominal target itself. Original
    /// stored bindings and indirect calls cannot reuse this evidence.
    pub(super) instance: SemanticInstanceId,
    pub(super) declarations: Vec<LocalDeclaration>,
}

pub(super) struct LocalChildEvidence {
    pub(super) activation: ActivationId,
    pub(super) observation: usize,
    pub(super) caller: crate::SemanticExecutionAddress,
    pub(super) site: super::ObservedCallSite,
    pub(super) selector: crate::SemanticInvocationTarget,
    pub(super) instance: SemanticInstanceId,
    pub(super) declarations: Vec<LocalDeclaration>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{RegionDemand, RegionInputOutcome, RegionInputs, RootCall, RootCoverage,
        TargetFinalPolicy, TargetMainSelection};
    use crate::proof_kernel::ProofFailureKind;
    use crate::{derive_scalar_declarations_from_cst, parse_source, prepare_scalar_project, ScalarPreparationInputs,
        ScalarTargetLayout, SemanticBodyId, SemanticExecutionAddress, SemanticFact, SemanticFlowPoint, SemanticQuery};

    #[derive(Default)]
    struct Observer(Vec<DirectRootEvidence>);
    impl RegionInputs for Observer {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn root_completed(&mut self, eval: &mut PreparedExecution<'_>, part: &ExecutionPartition,
            _: &RootCall, ids: &mut EvaluationIds)
        {
            self.0.push(eval.direct_root_evidence(part, ids).expect("direct root evidence"));
        }
    }

    #[test]
    fn a_witness_inside_a_case_uses_the_arm_payload_and_preserves_following_steps() {
        let source = SourceIdentity::new("p".into(), "pkg".into(), "choices.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            enum Choice { first(bool); second(bool); }
            bool(Choice) pick = fn(item) {
                match (item) { first(x) { x } second(x) { !x } }
            };
            proof choose for pick(item) -> (out) ensures (exists (bool w where w == out) { w == out }) {
                match (item) {
                    first(x) { core.witness(x); core.show(x == out); }
                    second(x) {
                        if (x) { core.witness(false); } else { core.witness(true); }
                        core.show(!x == out);
                    }
                }
            }
            proof wrong_domain for pick(item) -> (out) ensures (exists (bool w where w == out) { true }) {
                match (item) { first(x) { core.witness(!x); } second(x) { core.witness(!x); } }
            }
            proof wrong_predicate for pick(item) -> (out) ensures (exists (bool w) { w == out }) {
                match (item) { first(x) { core.witness(x); } second(x) { core.witness(x); } }
            }
            proof twice for pick(item) -> (out) ensures (exists (bool w) { w == out }) {
                core.witness(out); core.witness(out);
            }
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut observer = Observer::default();
        let mut eval = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = eval.check_roots(&(&source).into(), RootCoverage::Package, &mut observer)
            else { panic!("package"); };
        let [extra] = roots.additional.as_slice() else { panic!("one callable"); };
        assert_eq!(extra.contexts.len(), 2);
        let mut tags = std::collections::BTreeSet::new();
        for ctx in &extra.contexts {
            let SemanticLookup::Found(part) = &ctx.execution else { panic!("executed"); };
            let activation = &part.root_call.as_ref().unwrap().activation;
            let [super::super::Value::Enumeration(input)] = activation.arguments.as_slice() else { panic!("enum input"); };
            assert!(tags.insert(input.tag));
            let receipt = observer.0.iter().find(|r| &r.activation == activation.id()).unwrap();
            assert_eq!(receipt.declarations.len(), 4);
            for item in &receipt.declarations {
                let plan = prepared.proof_plans(item.ordinal)[0].plan.as_ref().unwrap();
                let expected = match item.name.as_str() {
                    "choose" => None,
                    "twice" => Some((plan.steps[1].span, ProofFailureKind::NoOutstandingGoal)),
                    "wrong_domain" | "wrong_predicate" => {
                        let crate::PreparedProofRule::Match { arms, .. } = &plan.steps[0].rule else { panic!("match"); };
                        let (arm, failure) = if item.name == "wrong_domain" { (&arms[0], RootProofReadFailure::WitnessDomainNotEstablished) }
                            else { (&arms[1], RootProofReadFailure::WitnessPredicateNotEstablished) };
                        (arm.tag == input.tag).then(|| (arm.steps[0].span, ProofFailureKind::Goal(failure)))
                    }
                    _ => panic!("unexpected proof"),
                };
                match (&item.outcome, expected) {
                    (LocalObligation::Verified(d), None) if d.dependencies().is_empty() => (),
                    (LocalObligation::Pending(PreparedProofFailure::Step(f)), Some((span, reason))) =>
                        assert_eq!((f.span, &f.reason), (span, &reason)),
                    other => panic!("wrong outcome for {} tag {}: {other:?}", item.name, input.tag),
                }
            }
        }
    }

    #[test]
    fn by_value_match_reads_the_selected_tags_payload_on_the_same_return() {
        let source = SourceIdentity::new("p".into(), "pkg".into(), "variants.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            enum Item { left(bool, bool); right(bool, bool); }
            bool(Item) select = fn(input) {
                match (input) { left(a,b) { a && !b } right(a,b) { !a && b } }
            };
            proof keep for select(item) -> (out) ensures (true) {
                match (item) {
                    right(a,b) { core.show(out == (!a && b)); }
                    left(a,b) { core.show(out == (a && !b)); }
                }
            }
            proof bad_left for select(item) -> (out) ensures (true) {
                match (item) { right(a,b) { core.show(out == (!a && b)); } left(a,b) { core.show(out != (a && !b)); } }
            }
            proof bad_right for select(item) -> (out) ensures (true) {
                match (item) { left(a,b) { core.show(out == (a && !b)); } right(a,b) { core.show(out != (!a && b)); } }
            }
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut observer = Observer::default();
        let mut eval = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = eval.check_roots(&(&source).into(), RootCoverage::Package, &mut observer)
            else { panic!("package"); };
        let [extra] = roots.additional.as_slice() else { panic!("one callable"); };
        assert_eq!(extra.contexts.len(), 2);
        assert_eq!(observer.0.len(), 2);
        let mut tags = std::collections::BTreeSet::new();
        for ctx in &extra.contexts {
            let SemanticLookup::Found(part) = &ctx.execution else { panic!("executed"); };
            let root = &part.root_call.as_ref().unwrap().activation;
            let [super::super::Value::Enumeration(input)] = root.arguments.as_slice() else { panic!("enum input"); };
            assert!(tags.insert(input.tag));
            let receipt = observer.0.iter().find(|r| &r.activation == root.id()).expect("receipt for input");
            assert_eq!(receipt.declarations.len(), 3);
            for item in &receipt.declarations {
                let plan = prepared.proof_plans(item.ordinal)[0].plan.as_ref().unwrap();
                let crate::PreparedProofRule::Match { arms, .. } = &plan.steps[0].rule else { panic!("match"); };
                match (item.name.as_str(), &item.outcome) {
                    ("keep", LocalObligation::Verified(d)) if d.dependencies().is_empty() => (),
                    ("bad_left" | "bad_right", LocalObligation::Verified(d))
                        if arms[0].tag == input.tag && d.dependencies().is_empty() => (),
                    ("bad_left" | "bad_right", LocalObligation::Pending(PreparedProofFailure::Step(f)))
                        if arms[1].tag == input.tag => {
                        assert_eq!(f.span, arms[1].steps[0].span);
                        assert_eq!(f.reason, ProofFailureKind::Goal(RootProofReadFailure::Inconclusive));
                    }
                    _ => panic!("unexpected match result: {item:?}"),
                }
            }
        }
    }

    #[test]
    fn an_unused_callable_checks_both_authored_if_arms_on_its_symbolic_return() {
        let source = SourceIdentity::new("p".into(), "pkg".into(), "cases.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool(bool) echo = fn(input) { input };
            proof keep for echo(flag) -> (out) ensures (flag == out) {
                if (flag) { core.show(out); } else { core.show(!out); }
            }
            proof bad_then for echo(flag) -> (out) ensures (flag == out) {
                if (flag) { core.show(!out); } else { core.show(!out); }
            }
            proof bad_else for echo(flag) -> (out) ensures (flag == out) {
                if (flag) { core.show(out); } else { core.show(out); }
            }
            proof partial for echo(flag) -> (out) ensures (flag == out) {
                if (core.div_trunc<u8>(1,0) == 0) { core.show(true); } else { core.show(true); }
            }
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut observer = Observer::default();
        let mut eval = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = eval.check_roots(&(&source).into(), RootCoverage::Package, &mut observer)
            else { panic!("package"); };
        let [additional] = roots.additional.as_slice() else { panic!("unused function"); };
        let [ctx] = additional.contexts.as_slice() else { panic!("one symbolic bool context"); };
        let SemanticLookup::Found(part) = &ctx.execution else { panic!("executed root"); };
        let root = part.root_call.as_ref().unwrap();
        let [evidence] = observer.0.as_slice() else { panic!("one root receipt"); };
        assert_eq!(&evidence.activation, root.activation.id());
        assert_eq!(evidence.declarations.len(), 4);
        for item in &evidence.declarations {
            let plan = prepared.proof_plans(item.ordinal)[0].plan.as_ref().unwrap();
            let [split] = plan.steps.as_slice() else { panic!("authored if"); };
            let crate::PreparedProofRule::If { then_steps, else_steps, .. } = &split.rule else { panic!("not if"); };
            let span = match (item.name.as_str(), &item.outcome) {
                ("keep", LocalObligation::Verified(d)) if d.dependencies().is_empty() => continue,
                ("bad_then", _) => then_steps[0].span,
                ("bad_else", _) => else_steps[0].span,
                ("partial", _) => split.span,
                _ => panic!("unexpected obligation {item:?}"),
            };
            assert!(matches!(&item.outcome, LocalObligation::Pending(PreparedProofFailure::Step(f))
                if f.span == span && f.reason == ProofFailureKind::Goal(RootProofReadFailure::Inconclusive)),
                "{item:?}");
        }
    }

    #[derive(Default)]
    struct LeafCollector(Vec<LocalChildEvidence>);
    impl RegionInputs for LeafCollector {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn call_completed(&mut self, eval: &mut PreparedExecution<'_>, part: &ExecutionPartition,
            done: &super::super::CallCompletion, ids: &mut EvaluationIds) -> Vec<super::super::ReturnRefinement> {
            self.0.push(eval.drained_leaf_evidence(part, done, ids).expect("direct completed leaf"));
            vec![]
        }
    }

    #[test]
    fn completed_child_retains_the_established_slice_of_its_own_header() {
        use super::super::{Term, Value};
        let source = SourceIdentity::new("p".into(), "fixture".into(), "child-header.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            u8(bool) leaf = fn(flag) { flag; 1 };
            u8(bool) relay = fn(flag) { leaf(flag) };
            proof wrong for leaf(flag) -> (out)
                where (if (flag) { true } else { core.div_trunc<u8>(1,0) == 1 })
                ensures (exists (u8 w) { w == 0 }) { core.witness(out); }
            proof matching for leaf(flag) -> (out)
                where (if (flag) { true } else { core.div_trunc<u8>(1,0) == 1 })
                ensures (exists (u8 w) { w == out }) { core.witness(out); }
            proof excluded for leaf(flag) -> (out)
                where (if (flag) { false } else { core.div_trunc<u8>(1,0) == 1 })
                ensures (false) {}
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let mut eval = PreparedExecution::new(&prepared);
        let mut observer = LeafCollector::default();
        let SemanticLookup::Found(roots) = eval.check_roots(&(&source).into(), RootCoverage::Package, &mut observer)
            else { panic!("executed package"); };
        let [leaf] = observer.0.as_slice() else { panic!("one relay call"); };
        let relay = roots.additional.iter().find(|r| r.template.function.name == "relay").unwrap();
        let [ctx] = relay.contexts.as_slice() else { panic!("bool context"); };
        let SemanticLookup::Found(run) = &ctx.execution else { panic!("relay ran"); };
        let (_, call) = run.observed_call(&leaf.activation).unwrap();
        assert_eq!(call.parent_activation.as_ref(), Some(run.root_call.as_ref().unwrap().activation.id()));
        let done = run.completed_call(leaf.observation, &leaf.activation).unwrap();
        let [row] = done.return_rows.as_slice() else { panic!("one actual child return"); };

        assert!(matches!(run.call_returns[*row].outputs.as_slice(), [Value::Integer(n)] if n == &Term::constant(1)));
        assert_eq!(leaf.declarations.len(), 3);
        for item in &leaf.declarations {
            assert_eq!(item.source, source);
            match item.name.as_str() {
                "wrong" => {
                    let step = &prepared.proof_plans(item.ordinal)[0].plan.as_ref().unwrap().steps[0];
                    assert!(matches!(&item.outcome, LocalObligation::Pending(PreparedProofFailure::Step(s))
                        if s.span == step.span && s.reason == ProofFailureKind::Goal(RootProofReadFailure::WitnessPredicateNotEstablished)), "{item:?}");
                }
                "matching" | "excluded" => assert!(matches!(&item.outcome,
                    LocalObligation::Pending(PreparedProofFailure::Domain(RootProofReadFailure::Inconclusive))), "{item:?}"),
                _ => panic!("{item:?}"),
            }
        }
    }

    #[test]
    fn completed_overload_calls_use_the_selected_eager_arm() {
        use super::super::{Term, Value};
        let source = SourceIdentity::new("p".into(), "fixture".into(), "family-calls.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            choose = overload {
                u8(u8) => fn(v) { v };
                u16(u16) => fn(v) { v; 9 };
            };
            proof law for choose(v) -> (out) ensures (out == v) {}
            u8 narrow_arg = 7;
            u16 wide_arg = 7;
            u8 first = choose(narrow_arg);
            u16 second = choose(wide_arg);
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let mut eval = PreparedExecution::new(&prepared);
        let mut observer = LeafCollector::default();
        let SemanticLookup::Found(roots) = eval.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut observer)
            else { panic!("startup roots"); };
        let SemanticLookup::Found(startup) = roots.main else { panic!("executed startup"); };
        let [first, second] = observer.0.as_slice() else { panic!("both authored calls"); };
        assert_ne!(first.activation, second.activation);
        assert_ne!(first.instance, second.instance);
        assert_ne!(first.site, second.site);
        for (receipt, ty, expected) in [(first, crate::ScalarType::U8, 7), (second, crate::ScalarType::U16, 9)] {
            assert_eq!(receipt.selector, crate::SemanticInvocationTarget::Instance(receipt.instance.clone()));
            let binding = prepared.proof_plans(0).iter()
                .find(|p| p.instance.as_ref() == Some(&receipt.instance)).expect("selected family arm");
            assert_eq!(binding.inputs.as_slice(), &[ty]);
            let [item] = receipt.declarations.as_slice() else { panic!("one family law"); };
            assert_eq!((&item.source, item.ordinal, item.name.as_str()), (&source, 0, "law"));
            let done = startup.completed_call(receipt.observation, &receipt.activation).unwrap();
            let [row] = done.return_rows.as_slice() else { panic!("one actual return"); };
            let returned = &startup.call_returns[*row];
            assert_eq!(returned.activation, receipt.activation);
            assert!(matches!(returned.outputs.as_slice(), [Value::Integer(n)] if n == &Term::constant(expected)));
            if expected == 7 {
                assert!(matches!(&item.outcome, LocalObligation::Verified(d) if d.dependencies().is_empty()), "{item:?}");
            } else {
                let conclusion = binding.plan.as_ref().unwrap().conclusion;
                assert!(matches!(&item.outcome, LocalObligation::Pending(PreparedProofFailure::Step(s))
                    if s.span == binding.terms[conclusion].span &&
                    s.reason == ProofFailureKind::Goal(RootProofReadFailure::Inconclusive)), "{item:?}");
            }
        }
    }

    #[test]
    fn child_inventory_distinguishes_observed_empty_expired_and_four_authored_outcomes() {
        use super::super::{CallCompletion, ReturnRefinement};
        #[derive(Default)]
        struct Collector { seen: Vec<LocalChildEvidence>, stream: Option<EvaluationIds> }
        impl RegionInputs for Collector {
            fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
                -> Option<Vec<RegionInputOutcome>> { None }
            fn call_completed(&mut self, eval: &mut PreparedExecution<'_>, part: &ExecutionPartition,
                done: &CallCompletion, ids: &mut EvaluationIds) -> Vec<ReturnRefinement>
            {
                self.seen.push(eval.drained_leaf_evidence(part, done, ids).expect("ordinary direct leaf"));
                self.stream = Some(ids.share_source());
                vec![]
            }
        }
        let source = SourceIdentity::new("p".into(), "fixture".into(), "leaf-inventory.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool() helper = fn { true };
            proof law for helper() -> (out) ensures (out) {}
            proof opposite for helper() -> (out) ensures (out) { core.show(!out); }
            proof outside for helper() -> (out) where (false) ensures (!out) {}
            proof partial for helper() -> (out) where (core.div_trunc<u8>(1,0) == 1) ensures (out) {}
            bool() plain = fn { false };
            bool first = helper();
            bool second = plain();
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let module = SemanticModuleId::from(&source);
        let mut eval = PreparedExecution::new(&prepared);
        let mut observer = Collector::default();
        let SemanticLookup::Found(roots) = eval.check_roots(&module, RootCoverage::MainFlowOnly, &mut observer)
            else { panic!("startup"); };
        let SemanticLookup::Found(startup) = roots.main else { panic!("observed startup"); };
        let [helper, plain] = observer.seen.as_slice() else { panic!("two actual calls"); };
        assert_eq!((helper.instance.template.function.name.as_str(), plain.instance.template.function.name.as_str()),
            ("helper", "plain"));
        assert_ne!(helper.activation, plain.activation);
        for evidence in [helper, plain] {
            let (index, call) = startup.observed_call(&evidence.activation).unwrap();
            assert_eq!((index, &call.caller, call.site, &call.selector),
                (evidence.observation, &evidence.caller, evidence.site, &evidence.selector));
        }
        assert_eq!(helper.declarations.len(), 4);
        for item in &helper.declarations {
            assert_eq!((&item.name, &item.source),
                (&prepared.proof_declarations()[item.ordinal].name, &source));
            match (item.name.as_str(), &item.outcome) {
                ("law", LocalObligation::Verified(d)) if d.dependencies().is_empty() => (),
                ("opposite", LocalObligation::Pending(PreparedProofFailure::Step(step)))
                    if step.reason == ProofFailureKind::Goal(RootProofReadFailure::Inconclusive) => (),
                ("partial", LocalObligation::Pending(PreparedProofFailure::Domain(RootProofReadFailure::Inconclusive))) => (),
                ("outside", LocalObligation::NoApplicableReturn) => (),
                _ => panic!("unexpected local declaration: {item:?}"),
            }
        }
        assert!(plain.declarations.is_empty());
        let done = startup.completed_call(plain.observation, &plain.activation).unwrap();
        let mut ids = observer.stream.unwrap();
        assert!(ids.owns_activation(&plain.activation));
        assert!(matches!(eval.drained_leaf_evidence(&startup, done, &mut ids), Err(InventoryUnknown::UnsupportedChild)));
        let reads = eval.finish();
        for (member, count) in [("helper", 4), ("plain", 0)] {
            let key = SemanticQuery::ProofAttachments { module: module.clone(), member: member.into() };
            assert!(reads.reads().any(|(query, fact)| *query == key &&
                matches!(fact, SemanticLookup::Found(SemanticFact::ProofAttachments(rows)) if rows.len() == count)));
        }
    }

    #[test]
    fn drained_leaf_observes_two_real_declarations_only_during_its_ordinary_completion() {
        use super::super::{CallCompletion, ReturnRefinement};
        struct ChildObserver {
            owners: [std::sync::Arc<crate::PreparedProofInstance>; 2],
            seen: Option<ActivationId>,
            stream: Option<EvaluationIds>,
        }
        impl RegionInputs for ChildObserver {
            fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
                -> Option<Vec<RegionInputOutcome>> { None }
            fn call_completed(&mut self, eval: &mut PreparedExecution<'_>, part: &ExecutionPartition,
                done: &CallCompletion, ids: &mut EvaluationIds) -> Vec<ReturnRefinement>
            {
                let (_, call) = part.observed_call(&done.activation).unwrap();
                if call.activation.target.nominal() != self.owners[0].binding().instance.as_ref() { return vec![]; }
                assert!(self.seen.replace(done.activation.clone()).is_none());
                self.stream = Some(ids.share_source());
                assert!(matches!(eval.verify_drained_leaf_proof(part, done, &self.owners[0], ids),
                    Ok(Some(ref d)) if d.dependencies().is_empty()));
                assert!(matches!(eval.verify_drained_leaf_proof(part, done, &self.owners[1], ids),
                    Err(PreparedProofFailure::Step(ref s))
                        if s.reason == ProofFailureKind::Goal(RootProofReadFailure::Inconclusive)));
                vec![]
            }
        }
        let source = SourceIdentity::new("p".into(), "fixture".into(), "ordinary-leaf.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool() helper = fn { true };
            proof law for helper() -> (out) ensures (out) {}
            proof opposite for helper() -> (out) ensures (out) { core.show(!out); }
            bool initialized = helper();
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let module = SemanticModuleId::from(&source);
        let member = SemanticBodyId { module: module.clone(), name: "helper".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&member).result else { panic!("helper"); };
        let helper = body.template_id().unwrap().instance(vec![]).unwrap();
        let owners = ["law", "opposite"].map(|name| {
            let ordinal = prepared.proof_declarations().iter().position(|decl| decl.name == name).unwrap();
            prepared.materialize_proof_instance(ordinal, &helper).unwrap()
        });
        let mut observer = ChildObserver { owners, seen: None, stream: None };
        let mut eval = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = eval.check_roots(&module, RootCoverage::MainFlowOnly, &mut observer)
            else { panic!("ordinary startup"); };
        let SemanticLookup::Found(startup) = roots.main else { panic!("startup ran"); };
        let id = observer.seen.unwrap();
        let (index, _) = startup.observed_call(&id).unwrap();
        let done = startup.completed_call(index, &id).unwrap();
        let mut same_stream = observer.stream.unwrap();
        assert!(same_stream.owns_activation(&id));
        assert!(matches!(eval.verify_drained_leaf_proof(&startup, done, &observer.owners[0], &mut same_stream),
            Err(PreparedProofFailure::OpenSymbolicPartition)));
    }

    #[test]
    fn package_root_and_startup_call_have_distinct_live_proof_authorities() {
        use super::super::{CallCompletion, ReturnRefinement};
        use crate::SemanticInvocationTarget;
        struct PackageObserver {
            helper: SemanticInstanceId,
            extra: SemanticInstanceId,
            startup_calls: Vec<(usize, ActivationId, SemanticInvocationTarget, Vec<usize>)>,
            additional: Vec<DirectRootEvidence>,
        }
        impl RegionInputs for PackageObserver {
            fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
                -> Option<Vec<RegionInputOutcome>> { None }
            fn call_completed(&mut self, eval: &mut PreparedExecution<'_>, part: &ExecutionPartition,
                done: &CallCompletion, ids: &mut EvaluationIds) -> Vec<ReturnRefinement>
            {
                let (index, call) = part.observed_call(&done.activation).expect("real observed call");
                if call.activation.target.nominal() == Some(&self.helper) {
                    assert_eq!(index, done.observation);
                    assert!(ids.owns_activation(&done.activation));
                    assert!(call.parent_activation.is_none() && part.root_call.is_none());
                    assert!(!done.open && done.terminating == 0 && done.return_rows.len() == 1);
                    for &row in &done.return_rows { assert_eq!(part.call_returns[row].activation, done.activation); }
                    let rows = found(eval.proof_attachment_facts(&self.helper.template.function)).expect("helper attachments");
                    assert_eq!(rows.len(), 1);
                    assert!(matches!(eval.direct_root_evidence(part, ids), Err(InventoryUnknown::UnsupportedRoot)));
                    self.startup_calls.push((index, done.activation.clone(), call.selector.clone(), done.return_rows.clone()));
                }
                vec![]
            }
            fn root_completed(&mut self, eval: &mut PreparedExecution<'_>, part: &ExecutionPartition,
                root: &RootCall, ids: &mut EvaluationIds)
            {
                if root.activation.target.nominal() == Some(&self.extra) && root.selector.is_none() {
                    self.additional.push(eval.direct_root_evidence(part, ids).expect("additional nominal root"));
                }
            }
        }
        let source = SourceIdentity::new("p".into(), "fixture".into(), "package-inventory.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool() helper = fn { true };
            proof helperLaw for helper() -> (out) ensures (out) {}
            bool initialized = helper();
            bool() entry = fn { initialized };
            bool() extra = fn { true };
            proof extraLaw for extra() -> (out) ensures (out) {}
            unit(bool) policy = fn(outcome) {
                core.require(outcome, {.stdout = ""; .stderr = "failed"; .code = 1; .files = [];});
            };
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let module = SemanticModuleId::from(&source);
        let select = |name: &str| {
            let id = SemanticBodyId { module: module.clone(), name: name.into() };
            let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed {name}"); };
            body.template_id().unwrap().instance(vec![]).unwrap()
        };
        let (entry, policy) = (select("entry"), select("policy"));
        let mut observer = PackageObserver { helper: select("helper"), extra: select("extra"),
            startup_calls: vec![], additional: vec![] };
        let mut eval = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = eval.flow(&SemanticExecutionAddress::Callable(policy.template.clone()))
            else { panic!("policy flow"); };
        let require_ordinal = flow.edges.iter().find_map(|edge| match edge.from {
            SemanticFlowPoint::AnalysisGate { occurrence, .. } => Some(occurrence), _ => None,
        }).expect("authored final require");
        let SemanticLookup::Found(run) = eval.run_selected_check(&module, RootCoverage::Package, "Fixture",
            TargetMainSelection::Lowered { entry: &entry, final_policy: Some(TargetFinalPolicy {
                instance: &policy, require_ordinal,
            }) }, &mut observer).expect("check") else { panic!("selected package"); };
        let SemanticLookup::Found(startup) = &run.roots.main else { panic!("startup"); };
        let [(index, activation, selector, rows)] = observer.startup_calls.as_slice() else { panic!("one startup helper"); };
        let completion = startup.completed_call(*index, activation).expect("same startup observation");
        assert_eq!((&startup.calls[*index].selector, &completion.return_rows), (selector, rows));
        assert!(run.roots.additional.iter().all(|candidate| candidate.template != observer.helper.template));
        let additional = run.roots.additional.iter().find(|candidate| candidate.template == observer.extra.template)
            .expect("unused callable must be analyzed independently");
        let [ctx] = additional.contexts.as_slice() else { panic!("one extra context"); };
        assert!(ctx.startup_outcome.is_some_and(|row| startup.returns.get(row).is_some()));
        let SemanticLookup::Found(part) = &ctx.execution else { panic!("extra ran"); };
        let [local] = observer.additional.as_slice() else { panic!("one extra receipt"); };
        assert_eq!(&local.activation, part.root_call.as_ref().unwrap().activation.id());
        assert_ne!(&local.activation, activation);
        let [law] = local.declarations.as_slice() else { panic!("exact extra proof"); };
        assert_eq!((&local.instance, &law.source, law.name.as_str()), (&observer.extra, &source, "extraLaw"));
        assert!(matches!(&law.outcome, LocalObligation::Verified(_)));
        for name in ["helper", "extra"] {
            let key = SemanticQuery::ProofAttachments { module: module.clone(), member: name.into() };
            assert!(run.reads.reads().any(|(query, fact)| *query == key &&
                matches!(fact, SemanticLookup::Found(SemanticFact::ProofAttachments(rows)) if rows.len() == 1)));
        }
        assert!(run.verdict.is_none() && observer.check_diagnostics().is_empty());
    }

    #[test]
    fn selected_root_inventory_tracks_both_real_members_and_preserves_local_obligations() {
        let source = SourceIdentity::new("p".into(), "fixture".into(), "inventory.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool() entry = fn { true };
            proof law for entry() -> (out) ensures (out) {}
            proof opposite for entry() -> (out) ensures (out) { core.show(!out); }
            proof outside for entry() -> (out) where (false) ensures (!out) {}
            proof partial for entry() -> (out) where (core.div_trunc<u8>(1,0) == 1) ensures (out) {}
            unit(bool) policy = fn(outcome) {
                core.require(outcome, {.stdout = ""; .stderr = "failed"; .code = 1; .files = [];});
            };
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let module = SemanticModuleId::from(&source);
        let select = |name: &str| {
            let id = SemanticBodyId { module: module.clone(), name: name.into() };
            let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed {name}"); };
            body.template_id().unwrap().instance(vec![]).unwrap()
        };
        let entry = select("entry");
        let policy = select("policy");
        let mut eval = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = eval.flow(&SemanticExecutionAddress::Callable(policy.template.clone()))
            else { panic!("policy flow"); };
        let require_ordinal = flow.edges.iter().find_map(|edge| match edge.from {
            SemanticFlowPoint::AnalysisGate { occurrence, .. } => Some(occurrence), _ => None,
        }).expect("authored final require");
        let mut observer = Observer::default();
        // A genuine ordinary runtime observation of the same unattached member,
        // before the selected driver switches this evaluator's query lens.
        let mut runtime_ids = EvaluationIds::default();
        let SemanticLookup::Found(runtime) = eval.partition_template_domains(
            super::super::evaluate::EvalPurpose::RuntimeObservation, &policy.template, None,
            &mut runtime_ids, &mut observer,
        ) else { panic!("runtime policy contexts"); };
        assert!(!runtime.is_empty() && runtime.iter().all(|part| part.root_call.is_some()));
        let SemanticLookup::Found(run) = eval.run_selected_check(&module, RootCoverage::MainFlowOnly, "Fixture",
            TargetMainSelection::Lowered { entry: &entry, final_policy: Some(TargetFinalPolicy {
                instance: &policy, require_ordinal,
            }) }, &mut observer).expect("check") else { panic!("selected target"); };
        let target = run.roots.target_main.as_ref().unwrap();
        for (member, contexts, count) in [(&entry, &target.entry, 4), (&policy, &target.completion, 0)] {
            let [ctx] = contexts.as_slice() else { panic!("one target context"); };
            let SemanticLookup::Found(part) = &ctx.execution else { panic!("target executed"); };
            let root = part.root_call.as_ref().unwrap();
            let mut matching = observer.0.iter().filter(|e| e.instance == *member && &e.activation == root.activation.id());
            let evidence = matching.next().expect("receipt at the actual activation");
            assert!(matching.next().is_none());
            let query = SemanticQuery::ProofAttachments { module: module.clone(), member: member.template.function.name.clone() };
            let fact = run.reads.reads().find(|(key, _)| **key == query).map(|(_, fact)| fact);
            let Some(SemanticLookup::Found(SemanticFact::ProofAttachments(rows))) = fact else { panic!("missing receipt"); };
            assert_eq!(rows.len(), count);
            assert_eq!(evidence.declarations.len(), count);
            for item in &evidence.declarations {
                let declaration = &prepared.proof_declarations()[item.ordinal];
                assert_eq!((&item.source, &item.name), (&source, &declaration.name));
                match (item.name.as_str(), &item.outcome) {
                    ("law", LocalObligation::Verified(proof)) => assert!(proof.dependencies().is_empty()),
                    ("outside", LocalObligation::NoApplicableReturn) => (),
                    ("partial", LocalObligation::Pending(PreparedProofFailure::Domain(RootProofReadFailure::Inconclusive))) => (),
                    ("opposite", LocalObligation::Pending(PreparedProofFailure::Step(failure))) => {
                        assert_eq!(failure.reason, ProofFailureKind::Goal(RootProofReadFailure::Inconclusive));
                        let plan = prepared.proof_plans(item.ordinal)[0].plan.as_ref().unwrap();
                        assert_eq!(failure.span, plan.steps[0].span);
                    }
                    _ => panic!("unexpected local observation: {item:?}"),
                }
            }
        }
        assert!(run.roots.is_closed() && run.verdict.is_none() && observer.check_diagnostics().is_empty());
        // Same actual allocator as the runtime activation; the purpose alone
        // excludes it. Conversely the genuine Check policy with the runtime
        // allocator must not yield a second Found([]) receipt either.
        for part in &runtime {
            assert!(matches!(eval.direct_root_evidence(part, &mut runtime_ids), Err(InventoryUnknown::WrongScope)));
        }
        for context in &target.completion {
            let SemanticLookup::Found(part) = &context.execution else { panic!("executed Check policy"); };
            assert!(matches!(eval.direct_root_evidence(part, &mut runtime_ids), Err(InventoryUnknown::WrongScope)));
        }
        let SemanticLookup::Found(startup) = &run.roots.main else { panic!("real startup"); };
        assert!(matches!(eval.direct_root_evidence(startup, &mut EvaluationIds::default()), Err(InventoryUnknown::UnsupportedRoot)));
        // A missing module has no authenticated member inventory, in contrast
        // to the final policy's recorded Found([]). No other Prepare/session.
        let mut missing = entry.template.function.clone();
        missing.module.path = "not-loaded.w".into();
        assert!(matches!(found(eval.proof_attachment_facts(&missing)), Err(InventoryUnknown::Absent)));
    }
}
