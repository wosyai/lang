//! Evidence for one direct nominal root in a live Check session. Neither an
//! empty inventory nor a local derivation is a job-wide coverage decision.

use super::{ActivationId, EvaluationIds, ExecutionPartition, PreparedExecution};
use super::proof_root::RootProofReadFailure;
use crate::proof_kernel::VerifiedDerivation;
use crate::scalar::proof::{PreparedProofInstantiationError, SemanticProofAttachment};
use crate::{PreparedProofFailure, SemanticInstanceId, SemanticLookup, SemanticModuleId};
use std::collections::BTreeSet;
use std::convert::Infallible;
use wosy_syntax::SourceIdentity;

#[derive(Debug)]
pub(super) enum InventoryUnknown {
    WrongScope,
    UnsupportedRoot,
    Companion,
    Absent,
    Unavailable,
    AmbiguousModule,
    InconsistentIndex,
}

fn found<T>(fact: SemanticLookup<T>) -> Result<T, InventoryUnknown> {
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

impl PreparedExecution<'_> {
    pub(super) fn direct_root_evidence(&mut self, part: &ExecutionPartition, ids: &mut EvaluationIds)
        -> Result<DirectRootEvidence, InventoryUnknown>
    {
        let prepared = self.prepared;
        if !self.is_check_policy_scope() || !part.matches_prepared(prepared) || !part.has_direct_check_purpose() {
            return Err(InventoryUnknown::WrongScope);
        }
        let root = part.root_call.as_ref().ok_or(InventoryUnknown::UnsupportedRoot)?;
        if !ids.owns_activation(root.activation.id()) { return Err(InventoryUnknown::WrongScope); }
        if root.selector.is_some() { return Err(InventoryUnknown::UnsupportedRoot); }
        let instance = root.activation.target.nominal().ok_or(InventoryUnknown::UnsupportedRoot)?;
        let member = &instance.template.function;
        if prepared.check_integer_policies().and_then(|scope| scope.lookup(&member.module)).is_some() {
            return Err(InventoryUnknown::Companion);
        }
        let module = found(prepared.semantic_modules().module(prepared.project(), &member.module))?;
        if prepared.is_runtime_policy_companion(&module.source) { return Err(InventoryUnknown::Companion); }
        if !found(self.callable_templates(member.clone()))?.contains(&instance.template)
            || instance.template.instance(instance.type_arguments.clone()).as_ref() != Some(instance)
        {
            return Err(InventoryUnknown::UnsupportedRoot);
        }
        let facts = found(self.proof_attachment_facts(member))?;
        let indexed = prepared.proof_attachments(&member.module, &member.name);
        // Only a successful tracked read for the exact existing member makes
        // a missing entry in Prepare's sparse index meaningful.
        let ordinals = match indexed.as_deref() {
            Some(rows) if rows.len() == facts.len() => rows,
            None if facts.is_empty() => &[],
            _ => return Err(InventoryUnknown::InconsistentIndex),
        };
        let mut declarations = Vec::with_capacity(facts.len());
        let mut seen = BTreeSet::new();
        for (&ordinal, fact) in ordinals.iter().zip(&facts) {
            let declaration = prepared.proof_declarations().get(ordinal).ok_or(InventoryUnknown::InconsistentIndex)?;
            let selector = prepared.proof_binding_selector(ordinal).ok_or(InventoryUnknown::InconsistentIndex)?;
            if selector.module != module.source || selector.member != member.name || !seen.insert(ordinal)
                || SemanticProofAttachment::from_prepared(declaration, selector) != *fact
            {
                return Err(InventoryUnknown::InconsistentIndex);
            }
            let outcome = if selector.external.is_some() {
                LocalObligation::UnsupportedOwner
            } else {
                match prepared.materialize_proof_instance(ordinal, instance) {
                    Err(reason) => LocalObligation::MaterializationPending(reason),
                    Ok(owner) if owner.matches_prepared(prepared) && owner.source == declaration.source
                        && owner.module == SemanticModuleId::from(&declaration.source)
                        && owner.proof == declaration.name && owner.binding().instance.as_ref() == Some(instance)
                        && owner.binding().module == selector.module && owner.binding().member == selector.member
                        && owner.binding().external == selector.external =>
                        match self.verify_direct_root_proof(part, &owner, root.activation.id(), ids) {
                            Ok(Some(proof)) => LocalObligation::Verified(proof),
                            Ok(None) => LocalObligation::NoApplicableReturn,
                            Err(reason) => LocalObligation::Pending(reason),
                        },
                    Ok(_) => LocalObligation::UnsupportedOwner,
                }
            };
            declarations.push(LocalDeclaration {
                ordinal, source: declaration.source.clone(), name: declaration.name.clone(), outcome,
            });
        }
        Ok(DirectRootEvidence { activation: root.activation.id().clone(), instance: instance.clone(), declarations })
    }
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
