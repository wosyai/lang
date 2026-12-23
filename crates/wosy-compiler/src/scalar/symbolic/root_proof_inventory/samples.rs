//! Local observations only. An unobserved site is not an empty proof inventory.
use super::{DirectRootEvidence, InventoryUnknown, LocalChildEvidence};
use super::super::{ActivationId, ActivationTarget, CallCompletion, EvaluationIds, ExecutionPartition,
    ObservedCall, ObservedCallSite, PreparedExecution, RootCall};
use crate::{SemanticExecutionAddress, SemanticInvocationTarget};
use std::collections::{btree_map::Entry, BTreeMap};

#[derive(PartialEq)]
struct CallSite {
    index: usize, caller: SemanticExecutionAddress, parent: Option<ActivationId>,
    site: ObservedCallSite, selector: SemanticInvocationTarget, target: ActivationTarget,
}
impl CallSite {
    fn at(index: usize, call: &ObservedCall) -> Self {
        Self { index, caller: call.caller.clone(), parent: call.parent_activation.clone(),
            site: call.site, selector: call.selector.clone(), target: call.activation.target.clone() }
    }
}

type RootSite = (ActivationTarget, Option<SemanticInvocationTarget>);
struct First<K, T> {
    site: K, result: Result<T, InventoryUnknown>, duplicate: bool,
}
fn record<K, T>(table: &mut BTreeMap<ActivationId, First<K, T>>, id: &ActivationId,
    site: K, observe: impl FnOnce() -> Result<T, InventoryUnknown>) {
    match table.entry(id.clone()) {
        Entry::Vacant(slot) => { slot.insert(First { site, result: observe(), duplicate: false }); }
        Entry::Occupied(mut slot) => slot.get_mut().duplicate = true,
    }
}

#[derive(Default)]
pub(in crate::scalar::symbolic) struct LocalSamples {
    roots: BTreeMap<ActivationId, First<RootSite, DirectRootEvidence>>,
    calls: BTreeMap<ActivationId, First<Option<CallSite>, LocalChildEvidence>>,
}
impl LocalSamples {
    pub(in crate::scalar::symbolic) fn observe_root(&mut self, eval: &mut PreparedExecution<'_>,
        part: &ExecutionPartition, root: &RootCall, ids: &mut EvaluationIds) {
        let site = (root.activation.target.clone(), root.selector.clone());
        record(&mut self.roots, root.activation.id(), site, || {
            if !part.root_call.as_ref().is_some_and(|actual| std::ptr::eq(actual, root)) {
                return Err(InventoryUnknown::UnsupportedRoot);
            }
            eval.direct_root_evidence(part, ids)
        });
    }

    pub(in crate::scalar::symbolic) fn observe_call(&mut self, eval: &mut PreparedExecution<'_>,
        part: &ExecutionPartition, done: &CallCompletion, ids: &mut EvaluationIds) {
        let site = part.observed_call(&done.activation).and_then(|(index, call)|
            (index == done.observation).then(|| CallSite::at(index, call)));
        record(&mut self.calls, &done.activation, site, || eval.drained_leaf_evidence(part, done, ids));
    }

    /// Consume the callback side; later lookups cannot verify, replay, or attach a CheckRun.
    pub(in crate::scalar::symbolic) fn finish(self) -> RecordedSites { RecordedSites(self) }
}

pub(in crate::scalar::symbolic) struct RecordedSites(LocalSamples);
pub(in crate::scalar::symbolic) enum Sample<'a, T> {
    Unobserved, DifferentSite, Duplicate(&'a Result<T, InventoryUnknown>), Observed(&'a Result<T, InventoryUnknown>),
}
fn lookup<'a, K: PartialEq, T>(table: &'a BTreeMap<ActivationId, First<K, T>>,
    id: &ActivationId, site: &K) -> Sample<'a, T> {
    match table.get(id) {
        None => Sample::Unobserved,
        Some(row) if &row.site != site => Sample::DifferentSite,
        Some(row) if row.duplicate => Sample::Duplicate(&row.result),
        Some(row) => Sample::Observed(&row.result),
    }
}
impl RecordedSites {
    /// None is a container without a RootCall, not a verified empty inventory.
    pub(in crate::scalar::symbolic) fn root(&self, part: &ExecutionPartition)
        -> Option<Sample<'_, DirectRootEvidence>> {
        let root = part.root_call.as_ref()?;
        Some(lookup(&self.0.roots, root.activation.id(), &(root.activation.target.clone(), root.selector.clone())))
    }
    pub(in crate::scalar::symbolic) fn calls<'a>(&'a self, part: &'a ExecutionPartition)
        -> impl Iterator<Item=(&'a ObservedCall, Sample<'a, LocalChildEvidence>)> + 'a {
        part.calls.iter().enumerate().map(move |(index, call)|
            (call, lookup(&self.0.calls, call.activation.id(), &Some(CallSite::at(index, call)))))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar::symbolic::{PreparedSourceSite, RegionDemand, RegionInputOutcome, RegionInputs,
        ReturnRefinement, RootCoverage, TargetFinalPolicy, TargetMainSelection, Value};
    use crate::{derive_scalar_declarations_from_cst, parse_source, prepare_scalar_project, ScalarPreparationInputs,
        ScalarTargetLayout, SemanticBodyId, SemanticFact, SemanticFlowPoint, SemanticLookup, SemanticModuleId, SemanticQuery};
    use std::sync::Arc;
    use wosy_syntax::SourceIdentity;

    #[test]
    fn a_host_keeps_its_artifact_response_while_sampling_distinct_calls_to_one_declaration() {
        #[derive(Default)]
        struct Host { samples: LocalSamples, artifact: Option<Arc<str>> }
        impl RegionInputs for Host {
            fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
                -> Option<Vec<RegionInputOutcome>> { None }
            fn set_target_artifact_scope(&mut self, artifact: Option<&str>) { self.artifact = artifact.map(Arc::from); }
            fn current_artifact(&mut self, _: PreparedSourceSite<'_>) -> Option<Arc<str>> { self.artifact.clone() }
            fn root_completed(&mut self, eval: &mut PreparedExecution<'_>, part: &ExecutionPartition,
                root: &RootCall, ids: &mut EvaluationIds) {
                self.samples.observe_root(eval, part, root, ids);
            }
            fn call_completed(&mut self, eval: &mut PreparedExecution<'_>, part: &ExecutionPartition,
                done: &CallCompletion, ids: &mut EvaluationIds) -> Vec<ReturnRefinement> {
                // The host elects not to sample one real invocation. Its presence in
                // the finished partition still matters; it must not become Found([]).
                let (_, call) = part.observed_call(&done.activation).expect("actual completion");
                if !call.activation.target.nominal().is_some_and(|i| i.template.function.name == "not_sampled") {
                    self.samples.observe_call(eval, part, done, ids);
                }
                vec![]
            }
        }
        let source = SourceIdentity::new("p".into(), "fixture".into(), "passive-samples.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool() helper = fn { true };
            proof law for helper() -> (out) ensures (out) {}
            bool first = helper();
            bool second = helper();
            bool() not_sampled = fn { true };
            bool() wrapper = fn { not_sampled() };
            bool nested = wrapper();
            bool() extra = fn { true };
            proof extraLaw for extra() -> (out) ensures (out) {}
            artifact_id() entry = fn { core.this_artifact_id() };
            unit(artifact_id) policy = fn(outcome) {
                core.require(outcome == core.this_artifact_id(), {.stdout = ""; .stderr = "wrong artifact"; .code = 1; .files = [];});
            };
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("Prepare: {:?}", error.diagnostics));
        let module = SemanticModuleId::from(&source);
        let select = |name: &str| {
            let id = SemanticBodyId { module: module.clone(), name: name.into() };
            let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed {name}"); };
            body.template_id().unwrap().instance(vec![]).unwrap()
        };
        let (entry, policy, extra) = (select("entry"), select("policy"), select("extra"));
        let mut eval = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = eval.flow(&SemanticExecutionAddress::Callable(policy.template.clone()))
            else { panic!("policy flow"); };
        let require_ordinal = flow.edges.iter().find_map(|edge| match edge.from {
            SemanticFlowPoint::AnalysisGate { occurrence, .. } => Some(occurrence), _ => None,
        }).expect("authored final require");
        let mut host = Host::default();
        let SemanticLookup::Found(run) = eval.run_selected_check(&module, RootCoverage::Package, "SelectedArtifact",
            TargetMainSelection::Lowered { entry: &entry, final_policy: Some(TargetFinalPolicy {
                instance: &policy, require_ordinal,
            }) }, &mut host).expect("check") else { panic!("package"); };
        assert!(host.artifact.is_none() && host.check_diagnostics().is_empty() && run.verdict.is_none());
        let samples = host.samples.finish();
        let SemanticLookup::Found(startup) = &run.roots.main else { panic!("startup"); };
        assert!(samples.root(startup).is_none());
        let mut helpers = vec![];
        let (mut unobserved, mut rejected) = (false, false);
        for (call, sample) in samples.calls(startup) {
            match (call.activation.target.nominal().map(|i| i.template.function.name.as_str()), sample) {
                (Some("helper"), Sample::Observed(Ok(e))) => {
                    let [law] = e.declarations.as_slice() else { panic!("one law"); };
                    assert!(matches!(law.outcome, super::super::LocalObligation::Verified(_)));
                    assert_eq!((law.name.as_str(), &law.source, &e.activation), ("law", &source, call.activation.id()));
                    helpers.push((law.ordinal, e.activation.clone(), e.site, e.observation));
                }
                (Some("not_sampled"), Sample::Unobserved) => unobserved = true,
                (Some("wrapper"), Sample::Observed(Err(InventoryUnknown::UnsupportedChild))) => rejected = true,
                _ => panic!("unexpected startup call/sample: {:?}", call.activation.target),
            }
        }
        let [a,b] = helpers.as_slice() else { panic!("two actual helper calls"); };
        assert!(unobserved && rejected && a.0 == b.0 && a.1 != b.1 && a.2 != b.2 && a.3 != b.3);
        assert_eq!(prepared.proof_declarations()[a.0].name, "law");
        let target = run.roots.target_main.as_ref().expect("selected main");
        let [context] = target.entry.as_slice() else { panic!("one entry"); };
        let SemanticLookup::Found(part) = &context.execution else { panic!("entry ran"); };
        let [row] = part.returns.as_slice() else { panic!("returned actual artifact"); };
        assert!(matches!(&row.outputs[..], [Value::ArtifactId(name)] if name.as_ref() == "SelectedArtifact"));
        assert!(matches!(samples.root(part), Some(Sample::Observed(Ok(e))) if e.instance == entry));
        let [context] = target.completion.as_slice() else { panic!("one policy"); };
        let SemanticLookup::Found(part) = &context.execution else { panic!("policy ran"); };
        assert!(part.contract_failures.is_empty() && !part.returns.is_empty());
        assert!(matches!(samples.root(part), Some(Sample::Observed(Ok(e))) if e.instance == policy));
        let additional = run.roots.additional.iter().find(|r| r.template == extra.template).expect("unused callable");
        let [context] = additional.contexts.as_slice() else { panic!("one extra context"); };
        let SemanticLookup::Found(part) = &context.execution else { panic!("extra ran"); };
        assert!(matches!(samples.root(part), Some(Sample::Observed(Ok(e)))
            if e.instance == extra && matches!(e.declarations.as_slice(), [d]
                if d.name == "extraLaw" && matches!(d.outcome, super::super::LocalObligation::Verified(_)))));
        let key = SemanticQuery::ProofAttachments { module, member: "helper".into() };
        assert!(run.reads.reads().any(|(k, f)| *k == key &&
            matches!(f, SemanticLookup::Found(SemanticFact::ProofAttachments(rows)) if rows.len() == 1)));
    }
}
