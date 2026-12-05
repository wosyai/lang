//! Product dispatcher for the leased, diagnostic-only Build projection.
use super::{
    retention_plan::SourceLease, rooted_comptime::SiteScope,
    source_reconciliation::reconcile_on_worker, BaseCstAdmissionLimits,
    storage_worker::{QueryCancellation, QueryWorker},
    PreparedBaseDeclarations, Result, RootedBuildAnalysis, RootedClosedComptimeProjection,
    RootedClosedComptimeRequest, RootedDirectFunctionComptimeProjection, RootedDirectStartupComptimeProjection,
    RootedForwardedPairStartupComptimeProjection, SourceStore,
    RootedLlvmIdentity,
    RootedLlvmProjection, RootedPreparedProject,
    SavedBuildDiagnostic, SavedBuildDiagnosticView, SourcePinPage, SourcePinPageCursor, SourceReconciliation,
    SourceStorageWorker,
};
use std::{num::NonZeroUsize, sync::Arc};
use std::time::{Duration, Instant};
use wosy_compiler::{derive_direct_pair_startup_comptime_plan, derive_direct_startup_comptime_plan, Diagnostic};
use wosy_project::packages::InstalledGitBase;
use wosy_protocol::{
    BaseCstProposal, BaseCstProposalBinding, BaseDeclarationConnectionId, BuildDiagnosticRequest, BuildDiagnosticResponse,
    BuildSourceSelection, Delta, NodeId, OrdinaryLlvmBuilderWitness, SourcePinIntent, BUILD_DIAGNOSTIC_VERSION,
};

/// Bound to one published source selected by a trusted local adapter. No
/// index, compiler artifact or raw node access can be requested by the client.
pub struct BuildDiagnosticSession<'a> {
    worker: &'a SourceStorageWorker,
    lease: Arc<SourceLease>,
}

/// Borrowed exact committed source owner. Dropping the parent session
/// releases authority; this is neither a pending source nor a tool result.
#[cfg(target_os = "linux")]
pub struct SelectedPairComptimeOwner<'a> {
    lease: &'a SourceLease,
    store: &'a SourceStore,
    configuration_inputs: NodeId,
    plan: super::RootedPairCallGraphComptimePlan,
    execution_seal: wosy_project::packages::PreparedComptimeExecutionSeal,
}

#[cfg(target_os = "linux")]
pub enum SelectedPairComptimePreparation<'a> {
    Ready(SelectedPairComptimeOwner<'a>),
    Refused(super::RootedClosedComptimeRefusal),
}

/// Validated ordinary LLVM from the exact local selected scope. The
/// client still holds source/watch and configured artifact publication cuts.
#[cfg(target_os = "linux")]
pub struct SelectedPairComptimeEmission {
    pub source_root: NodeId,
    pub result_root: wosy_protocol::ComptimeResultRoot,
    pub partition: wosy_compiler::LlvmPartition,
}

/// A newly executed and validated complete result set borrowed from its
/// exact selected lease. Compilation is delayed so the client can check
/// the existing local compiler partition receipt. This does not authorize
/// skipping tool execution or accepting a cached result set.
#[cfg(target_os = "linux")]
pub struct SelectedComptimeContinuation<'a> {
    lease: &'a SourceLease,
    independent_export_inputs: Option<(NodeId, [u8; 32])>,
    result_members: NodeId,
    member_evidence: Option<Vec<super::source_proposal::OwnedComptimeMemberEvidence>>,
    observed_evaluators: Vec<wosy_project::ObservedArtifactEvaluator>,
    source_root: NodeId,
    result_root: wosy_protocol::ComptimeResultRoot,
    compiler_image: NodeId,
    emit: Box<dyn FnOnce() -> Result<wosy_compiler::LlvmPartition> + 'a>,
}

#[cfg(target_os = "linux")]
impl SelectedComptimeContinuation<'_> {
    pub fn source_root(&self) -> NodeId { self.source_root }
    pub fn result_root(&self) -> wosy_protocol::ComptimeResultRoot { self.result_root }
    pub fn compiler_image(&self) -> NodeId { self.compiler_image }
    pub fn take_observed_evaluators(&mut self) -> Vec<wosy_project::ObservedArtifactEvaluator> {
        std::mem::take(&mut self.observed_evaluators)
    }
    /// Exact authored CST, authenticated selected typed emitter inputs,
    /// and currently executed result members. Only the restricted
    /// dependency-free explicit export emitter can issue this projection.
    pub fn independent_export_inputs(&self) -> Option<(NodeId, [u8; 32], NodeId)> {
        self.independent_export_inputs.map(|(authored, emitter)| (authored, emitter, self.result_members))
    }

    /// These freshly verified members are not a cache-hit or publication receipt.
    pub fn member_evidence(&self) -> Option<&[super::source_proposal::OwnedComptimeMemberEvidence]> {
        self.lease.finish_current(|| self.member_evidence.as_deref()).flatten()
    }

    /// Verify the identical compiled result set from its typed evidence.
    /// This does not permit using persisted terminals instead of running tools.
    pub(crate) fn verify_member_evidence(&self, target: &str, profile: &str) -> Result<bool> {
        use wosy_protocol::{ComptimeResultRoot, ComptimeValue};
        let Some(evidence) = self.member_evidence() else { return Ok(false); };
        if evidence.is_empty() || evidence.len() != self.observed_evaluators.len() {
            return Err("incomplete selected comptime member evidence".into());
        }
        let results = evidence.iter().zip(&self.observed_evaluators).map(|(member, observed)| {
            let inputs = member.inputs();
            if inputs.target != target || inputs.profile != profile || inputs.compiler_image != self.compiler_image
                || inputs.fragment_ir.0 != observed.fragment_ir
                || blake3::hash(member.stdout()).as_bytes() != &observed.terminal
            {
                return Err("comptime terminal evidence belongs to a different selected input".into());
            }
            let key = inputs.clone().key()?;
            let result = key.identify_result(member.resolved_type(), &ComptimeValue::Scalar(member.value().clone()))?;
            if key.identity().0 != observed.key || result.identity().0 != observed.result {
                return Err("comptime terminal evidence differs from its evaluator receipt".into());
            }
            Ok(result)
        }).collect::<Result<Vec<_>>>()?;
        let (root, members) = ComptimeResultRoot::identify_with_members(self.source_root, target, profile, results)?;
        if root != self.result_root || members != self.result_members {
            return Err("selected comptime member roster differs from its rooted result".into());
        }
        Ok(self.is_live())
    }

    pub fn is_live(&self) -> bool { self.lease.finish_current(|| ()).is_some() }
    pub fn emit(self) -> Result<Option<SelectedPairComptimeEmission>> {
        if !self.is_live() { return Ok(None); }
        let partition = (self.emit)()?;
        Ok(self.lease.finish_current(|| SelectedPairComptimeEmission {
            source_root: self.source_root, result_root: self.result_root, partition,
        }))
    }
}

#[cfg(target_os = "linux")]
impl SelectedPairComptimeOwner<'_> {
    /// Rooted diagnostic census of exact historical records, not a reuse probe.
    pub fn retained_evidence_count(&self) -> Result<Option<usize>> {
        self.store.retained_typed_comptime_count(self.lease)
    }

    /// Keep an exact historical record only after the caller has reobserved
    /// its selected source and watches. A previous record never substitutes
    /// for the just-completed execution.
    pub async fn retain_owned_evidence(&self, generation: i64, ready: &SelectedComptimeContinuation<'_>)
        -> Result<Option<bool>> {
        let Some(plan) = self.plan() else { return Ok(None); };
        if !std::ptr::eq(self.lease, ready.lease) || plan.source_root() != ready.source_root() {
            return Err("typed comptime evidence belongs to a different source lease".into());
        }
        let Some(evidence) = ready.member_evidence() else { return Ok(None); };
        let members: Vec<_> = evidence.iter().map(|member|
            (member.inputs(), member.resolved_type(), member.value(), member.stdout())).collect();
        let data = serde_json::to_vec(&(1u16, generation, plan.authored_cst(), plan.target(),
            plan.profile(), self.configuration_inputs, ready.result_root.identity(), ready.result_members,
            members, &ready.observed_evaluators))?;
        self.store.retain_exact_typed_comptime(self.lease, data).await
    }

    pub fn configuration_inputs(&self) -> NodeId { self.configuration_inputs }
    pub fn execution_seal(&self) -> &wosy_project::packages::PreparedComptimeExecutionSeal { &self.execution_seal }
    pub fn plan(&self) -> Option<&super::RootedPairCallGraphComptimePlan> {
        self.lease.finish_current(|| &self.plan)
    }

    /// Use the same owned execution intake as a pending proposal. Do not
    /// turn a committed source into a synthetic base/pending pair.
    pub fn emit_owned_result(
        &self, acknowledged_generation: i64,
        executed: &wosy_project::packages::OwnedLocalComptimeExecution,
    ) -> Result<Option<SelectedPairComptimeEmission>> {
        match self.prepare_owned_result(acknowledged_generation, executed)? {
            Some(ready) => ready.emit(),
            None => Ok(None),
        }
    }

    pub fn retained_pair_results(&self, observed: &wosy_project::packages::OwnedLocalComptimeInputs)
        -> Result<Option<SelectedComptimeContinuation<'_>>> {
        let Some(plan) = self.plan() else { return Ok(None); };
        let output = plan.wasip1_output().ok_or("selected pair is not ordinary WASIp1")?;
        let tools = observed.declarations().tools();
        if observed.project() != std::path::Path::new(&plan.evidence().site().source.project)
            || observed.site() != plan.id() || tools.target() != plan.target() || tools.profile() != plan.profile()
            || observed.configuration_identity() != self.configuration_inputs.0 || !observed.declarations().parameters().is_empty() {
            return Err("observed evaluator inputs differ from the selected pair".into());
        }
        let shapes = super::source_proposal::pair_evaluator_shapes(plan).ok_or("incomplete selected pair evaluator roster")?;
        let inputs = super::source_proposal::concrete_comptime_input_roster(plan.authored_cst(), plan.id(), plan.compiler_image(),
            plan.target(), plan.profile(), observed, &shapes)?;
        let keys = inputs.iter().map(|input| input.clone().key().map(|key| key.identity()))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let Some(records) = self.store.read_comptime_members(self.lease, &keys)? else { return Ok(None); };
        let Some(decoded) = super::source_proposal::replay_concrete_members(plan.source_root(), plan.target(), plan.profile(),
            plan.id(), output.evaluators(), output.max_stdout(), inputs, records)? else { return Ok(None); };
        self.continue_pair(plan, decoded)
    }

    pub async fn retain_owned_pair_results(&self, generation: i64, execution: &wosy_project::packages::OwnedLocalComptimeExecution)
        -> Result<Option<SelectedComptimeContinuation<'_>>> {
        let Some(plan) = self.plan() else { return Ok(None); };
        let project = std::path::Path::new(&plan.evidence().site().source.project);
        let decoded = super::source_proposal::decode_owned_pair_results(
            plan, project, self.configuration_inputs, generation, &self.execution_seal, execution,
        )?;
        for (observation, receipt) in decoded.observed_evaluators.iter().zip(execution.pairs()) {
            let data = super::source_proposal::CachedComptimeMember::encode(observation, receipt)?;
            if self.store.retain_exact_typed_comptime(self.lease, data).await?.is_none() { return Ok(None); }
        }
        self.continue_pair(plan, decoded)
    }

    pub fn prepare_owned_result(
        &self, acknowledged_generation: i64,
        executed: &wosy_project::packages::OwnedLocalComptimeExecution,
    ) -> Result<Option<SelectedComptimeContinuation<'_>>> {
        let Some(plan) = self.plan() else { return Ok(None); };
        let project = std::path::Path::new(&plan.evidence().site().source.project);
        let decoded = super::source_proposal::decode_owned_pair_results(
            plan, project, self.configuration_inputs, acknowledged_generation, &self.execution_seal, executed,
        )?;
        self.continue_pair(plan, decoded)
    }

    fn continue_pair<'a>(&'a self, plan: &'a super::RootedPairCallGraphComptimePlan,
        decoded: super::source_proposal::PairDecodedResults,
    ) -> Result<Option<SelectedComptimeContinuation<'a>>> {
        let output = plan.wasip1_output().ok_or("selected paired plan is not ordinary WASIp1")?;
        let continuation = self.lease.finish_current(|| SelectedComptimeContinuation {
            lease: self.lease, source_root: plan.source_root(), result_root: decoded.root, compiler_image: plan.compiler_image(),
            independent_export_inputs: None,
            result_members: decoded.members,
            member_evidence: Some(decoded.evidence),
            observed_evaluators: decoded.observed_evaluators,
            emit: Box::new(move || output.emit_ordinary_startup(&decoded.values)
                .map_err(|error| format!("ordinary comptime continuation rejected: {error:?}").into())),
        });
        match continuation {
            Some(ready) if ready.verify_member_evidence(plan.target(), plan.profile())? => Ok(Some(ready)),
            _ => Ok(None),
        }
    }

}

#[cfg(target_os = "linux")]
pub enum SelectedComptimePreparation<'a> {
    Pair(SelectedPairComptimeOwner<'a>),
    Ordered(SelectedOrderedComptimeOwner<'a>),
    Exports(SelectedExportedComptimeOwner<'a>),
    ProjectTyped,
    NoSites,
    Refused(super::RootedClosedComptimeRefusal),
}

#[cfg(target_os = "linux")]
pub struct SelectedExportedComptimeOwner<'a> {
    lease: &'a SourceLease,
    store: &'a SourceStore,
    configuration_inputs: NodeId,
    plan: super::RootedExportedComptime,
    execution_seal: wosy_project::packages::PreparedComptimeExecutionSeal,
}

#[cfg(target_os = "linux")]
impl SelectedExportedComptimeOwner<'_> {
    pub fn configuration_inputs(&self) -> NodeId { self.configuration_inputs }
    pub fn execution_seal(&self) -> &wosy_project::packages::PreparedComptimeExecutionSeal { &self.execution_seal }
    pub fn plan(&self) -> Option<&super::RootedExportedComptime> {
        self.lease.finish_current(|| &self.plan)
    }
    pub fn retained_results(&self, observed: &wosy_project::packages::OwnedLocalComptimeInputs)
        -> Result<Option<SelectedComptimeContinuation<'_>>> {
        let Some(plan) = self.plan() else { return Ok(None); };
        let inputs = super::source_proposal::rooted_export_input_roster(plan, self.configuration_inputs, observed)?;
        let keys = inputs.iter().map(|input| input.clone().key().map(|key| key.identity()))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let Some(records) = self.store.read_comptime_members(self.lease, &keys)? else { return Ok(None); };
        let Some(decoded) = super::source_proposal::replay_concrete_members(plan.source_root(), plan.target(),
            plan.profile(), plan.id(), plan.evaluators(), wosy_compiler::OrderedClosedWasip1::MAX_STDOUT, inputs, records)?
            else { return Ok(None); };
        self.continue_export_results(plan, decoded)
    }

    pub async fn retain_owned_results(&self, generation: i64, executed: &wosy_project::packages::OwnedLocalComptimeExecution)
        -> Result<Option<SelectedComptimeContinuation<'_>>> {
        let Some(plan) = self.plan() else { return Ok(None); };
        let decoded = super::source_proposal::decode_owned_exported_results(
            plan, self.configuration_inputs, generation, &self.execution_seal, executed,
        )?;
        for (observation, receipt) in decoded.observed_evaluators.iter().zip(executed.pairs()) {
            let data = super::source_proposal::CachedComptimeMember::encode(observation, receipt)?;
            if self.store.retain_exact_typed_comptime(self.lease, data).await?.is_none() { return Ok(None); }
        }
        self.continue_export_results(plan, decoded)
    }

    pub fn prepare_owned_results(
        &self, generation: i64, executed: &wosy_project::packages::OwnedLocalComptimeExecution,
    ) -> Result<Option<SelectedComptimeContinuation<'_>>> {
        let Some(plan) = self.plan() else { return Ok(None); };
        let decoded = super::source_proposal::decode_owned_exported_results(
            plan, self.configuration_inputs, generation, &self.execution_seal, executed,
        )?;
        self.continue_export_results(plan, decoded)
    }

    fn continue_export_results<'a>(&'a self, plan: &'a super::RootedExportedComptime,
        decoded: super::source_proposal::PairDecodedResults,
    ) -> Result<Option<SelectedComptimeContinuation<'a>>> {
        let independent_export_inputs = plan.evaluator.selected_compiler_inputs().ok().map(|material| {
            let partition = blake3::derive_key("Wosy typed selected comptime export emitter inputs v1", &material);
            (plan.authored_cst(), partition)
        });
        Ok(self.lease.finish_current(|| SelectedComptimeContinuation {
            lease: self.lease, source_root: plan.source_root(), result_root: decoded.root, compiler_image: plan.compiler_image(),
            independent_export_inputs,
            result_members: decoded.members,
            member_evidence: Some(decoded.evidence),
            observed_evaluators: decoded.observed_evaluators,
            emit: Box::new(move || plan.evaluator.emit(&decoded.values)
                .map_err(|error| format!("selected comptime export continuation rejected: {error:?}").into())),
        }))
    }

}

#[cfg(target_os = "linux")]
pub struct SelectedOrderedComptimeOwner<'a> {
    lease: &'a SourceLease,
    store: &'a super::SourceStore,
    configuration_inputs: NodeId,
    plan: super::RootedOrderedComptime,
    execution_seal: wosy_project::packages::PreparedComptimeExecutionSeal,
}

#[cfg(target_os = "linux")]
impl SelectedOrderedComptimeOwner<'_> {
    pub fn configuration_inputs(&self) -> NodeId { self.configuration_inputs }
    pub fn execution_seal(&self) -> &wosy_project::packages::PreparedComptimeExecutionSeal { &self.execution_seal }
    pub fn plan(&self) -> Option<&super::RootedOrderedComptime> {
        self.lease.finish_current(|| &self.plan)
    }

    fn exact_inputs(&self, plan: &super::RootedOrderedComptime, observed: &[wosy_project::packages::OwnedLocalComptimeInputs])
        -> Result<Vec<wosy_protocol::ComptimeKey>> {
        if observed.len() != plan.evaluators().len() { return Err("incomplete ordered evaluator observation".into()); }
        plan.evaluators().iter().zip(observed).map(|(evaluator, input)| {
            let tools = input.declarations().tools();
            if input.project() != std::path::Path::new(&evaluator.source_span().source.project)
                || input.site() != evaluator.id() || input.configuration_identity() != self.configuration_inputs.0
                || tools.target() != plan.target() || tools.profile() != plan.profile() || !input.declarations().parameters().is_empty()
            {
                return Err("ordered evaluator observation differs from the exact selected site".into());
            }
            super::source_proposal::ordered_closed_input_key(plan, evaluator, input)
        }).collect()
    }

    pub fn ordered_hits(&self, observed: &[wosy_project::packages::OwnedLocalComptimeInputs]) -> Result<Option<Vec<bool>>> {
        let Some(plan) = self.plan() else { return Ok(None); };
        let keys = self.exact_inputs(plan, observed)?.into_iter().map(|key| key.identity()).collect::<Vec<_>>();
        Ok(self.store.read_comptime_members(self.lease, &keys)?.map(|records| {
            keys.iter().map(|key| records.contains_key(key)).collect()
        }))
    }

    pub async fn retain_ordered_results(
        &self, generation: i64, observed: &[wosy_project::packages::OwnedLocalComptimeInputs],
        executed: &[Option<wosy_project::packages::OwnedLocalComptimeExecution>],
    ) -> Result<Option<SelectedComptimeContinuation<'_>>> {
        let Some(plan) = self.plan() else { return Ok(None); };
        if executed.len() != observed.len() { return Err("incomplete ordered evaluation".into()); }
        let keys = self.exact_inputs(plan, observed)?;
        let ids = keys.iter().map(|key| key.identity()).collect::<Vec<_>>();
        let Some(mut retained) = self.store.read_comptime_members(self.lease, &ids)? else { return Ok(None); };
        let mut results = Vec::with_capacity(keys.len());
        for ((key, evaluator), execution) in keys.into_iter().zip(plan.evaluators()).zip(executed) {
            let result = match execution {
                Some(execution) => {
                    let result = super::source_proposal::decode_ordered_closed_result(
                        plan, evaluator, self.configuration_inputs, generation, &self.execution_seal, execution,
                    )?;
                    if result.2.key != key.identity().0 { return Ok(None); }
                    let [receipt] = execution.pairs() else { return Err("expected one exact evaluator receipt".into()); };
                    let data = super::source_proposal::CachedComptimeMember::encode(&result.2, receipt)?;
                    if self.store.retain_exact_typed_comptime(self.lease, data).await?.is_none() { return Ok(None); }
                    result
                }
                None => {
                    let Some(record) = retained.remove(&key.identity()) else { return Ok(None); };
                    record.replay_ordered(key, evaluator)?
                }
            };
            results.push(result);
        }
        self.continue_ordered(plan, results)
    }

    pub fn prepare_owned_results(
        &self, generation: i64, executions: &[wosy_project::packages::OwnedLocalComptimeExecution],
    ) -> Result<Option<SelectedComptimeContinuation<'_>>> {
        let Some(plan) = self.plan() else { return Ok(None); };
        if plan.evaluators().len() != executions.len() {
            return Err("selected comptime set is incomplete".into());
        }
        let results = plan.evaluators().iter().zip(executions).map(|(evaluator, execution)| {
            super::source_proposal::decode_ordered_closed_result(
                plan, evaluator, self.configuration_inputs, generation, &self.execution_seal, execution,
            )
        }).collect::<Result<Vec<_>>>()?;
        self.continue_ordered(plan, results)
    }

    fn continue_ordered<'a>(&'a self, plan: &'a super::RootedOrderedComptime,
        results: Vec<(wosy_protocol::ComptimeResult, wosy_compiler::ScalarExpression, wosy_project::ObservedArtifactEvaluator)>,
    ) -> Result<Option<SelectedComptimeContinuation<'a>>> {
        let mut identities = Vec::with_capacity(results.len());
        let mut values = Vec::with_capacity(results.len());
        let mut observations = Vec::with_capacity(results.len());
        for (identity, value, observation) in results {
            identities.push(identity);
            values.push(value);
            observations.push(observation);
        }
        let (result_root, result_members) = wosy_protocol::ComptimeResultRoot::identify_with_members(
            plan.source_root(), plan.target(), plan.profile(), identities,
        )?;
        Ok(self.lease.finish_current(|| SelectedComptimeContinuation {
            lease: self.lease, source_root: plan.source_root(), result_root, compiler_image: plan.compiler_image(),
            independent_export_inputs: None,
            result_members,
            member_evidence: None,
            observed_evaluators: observations,
            emit: Box::new(move || plan.evaluator.emit_with_values(values)
                .map_err(|error| format!("ordered comptime continuation rejected: {error:?}").into())),
        }))
    }
}

pub enum BuildSourceOpening<'a> {
    ReplayRequired { root: NodeId },
    Opened { session: BuildDiagnosticSession<'a>, restored: Option<SourceReconciliation> },
}

impl Drop for BuildDiagnosticSession<'_> {
    // A queued operation or passive owner may still hold the Arc, but only
    // this connection owns continued lease authority.
    fn drop(&mut self) { self.lease.release(); }
}

impl SourceStorageWorker {
    /// Open a process-local session for a root the adapter already selected.
    /// TTL is host policy, not a field supplied with a compiler request.
    pub async fn open_build_diagnostics(
        &self, selected: BuildSourceSelection, lifetime: Duration,
    ) -> Result<Option<BuildDiagnosticSession<'_>>> {
        self.open_build_diagnostics_before(selected, lifetime, None).await
    }

    /// Open a process-owned selected comptime session. The only current caller
    /// holds the local store custody; no wire operation opens this session.
    pub async fn open_process_comptime(
        &self, selected: BuildSourceSelection,
    ) -> Result<Option<BuildDiagnosticSession<'_>>> {
        let slot = self.try_slot()?;
        let lease = self.spawn_reserved(slot, move |store| store.lease_process_build_source(selected)).await??;
        Ok(lease.map(|lease| BuildDiagnosticSession { worker: self, lease: Arc::new(lease) }))
    }

    /// Accept the normal selected-source lease only after verifying the
    /// witnessed subset of one direct installed Git base. This is a local
    /// adapter operation, not a wire action or whole-workspace claim.
    pub async fn open_installed_git_build_scope(
        &self, selected: BuildSourceSelection, base: InstalledGitBase, limits: BaseCstAdmissionLimits,
        lifetime: Duration,
    ) -> Result<Option<BuildDiagnosticSession<'_>>> {
        let slot = self.try_slot()?;
        let lease = self.spawn_reserved(slot, move |store| {
            if base.project().to_str() != Some(selected.project.as_str()) {
                return Err(super::InstalledGitScopeRejection::Ownership.into());
            }
            store.lease_build_source_inspect(selected, lifetime, None, None, |tx, top, config| {
                super::installed_git_scope::verify(tx, top, config, &base, limits)
            })
        }).await??;
        Ok(lease.map(|lease| BuildDiagnosticSession { worker: self, lease: Arc::new(lease) }))
    }

    pub(super) async fn open_build_diagnostics_before(
        &self, selected: BuildSourceSelection, lifetime: Duration, start_deadline: Option<Instant>,
    ) -> Result<Option<BuildDiagnosticSession<'_>>> {
        let slot = self.try_slot()?;
        let lease = self.spawn_reserved(slot, move |store| store.lease_build_source_before(selected, lifetime, start_deadline))
            .await??;
        Ok(lease.map(|lease| BuildDiagnosticSession { worker: self, lease: Arc::new(lease) }))
    }

    /// Open the ordinary rooted lease, requesting replay only if the trusted
    /// adapter's acknowledged source is absent. The adapter owns its SQLite
    /// read, selects whether to replay, and is responsible for a fresh scope
    /// if selection advances. No lease is created before a recovered commit.
    /// A valid cache restoration may survive a later lease refusal or the
    /// observer dropping the request; neither grants a session to it.
    pub async fn open_recoverable_build_diagnostics(
        &self, selected: BuildSourceSelection, replay: Option<Delta>, limits: BaseCstAdmissionLimits,
        lifetime: Duration,
    ) -> Result<BuildSourceOpening<'_>> {
        self.open_recoverable_build_diagnostics_before(selected, replay, limits, lifetime, None, None).await
    }

    pub(super) async fn open_recoverable_build_diagnostics_before(
        &self, selected: BuildSourceSelection, replay: Option<Delta>, limits: BaseCstAdmissionLimits,
        lifetime: Duration, start_deadline: Option<Instant>, hard_deadline: Option<Instant>,
    ) -> Result<BuildSourceOpening<'_>> {
        let slot = self.try_slot()?;
        let root = selected.root;
        let cutoff = start_deadline.into_iter().chain(hard_deadline).min();
        let (_observer, cancellation) = QueryCancellation::observe_before(cutoff);
        let outcome = self.spawn_reserved_query(slot, Some(cancellation), move |worker| async move {
            let selected = Arc::new(selected);
            let initial = Arc::clone(&selected);
            if let Some(lease) = worker.phase(None, move |store| {
                store.lease_build_source_with_cutoff(initial.as_ref().clone(), lifetime, start_deadline, hard_deadline)
            }).await? {
                return Ok::<_, super::Error>(Some((lease, None)));
            }
            let Some(replay) = replay else { return Ok(None) };
            let restoration = reconcile_on_worker(&worker, Arc::clone(&selected), Some(replay), limits).await?;
            let restored = match restoration {
                SourceReconciliation::Known { .. } => None,
                restored @ SourceReconciliation::Restored { .. } => Some(restored),
                SourceReconciliation::ReplayRequired { .. } => return Err("acknowledged replay was not admitted".into()),
            };
            let lease = worker.phase(None, move |store| {
                store.lease_build_source_with_cutoff(selected.as_ref().clone(), lifetime, start_deadline, hard_deadline)
            }).await?.ok_or("restored source is no longer available for a lease")?;
            Ok(Some((lease, restored)))
        }).await??;
        Ok(match outcome {
            None => BuildSourceOpening::ReplayRequired { root },
            Some((lease, restored)) => BuildSourceOpening::Opened {
                session: BuildDiagnosticSession { worker: self, lease: Arc::new(lease) }, restored,
            },
        })
    }
}

impl BuildDiagnosticSession<'_> {
    /// Reserve the existing requested diagnostic projection under this
    /// live lease. Admission is not permission to schedule from a disk
    /// row, and does not run Build or a configured tool.
    #[doc(hidden)]
    pub async fn begin_diagnostic_job(&self, profile: String) -> Result<Option<super::LeasedDiagnosticJob>> {
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        let (_observer, cancellation) = QueryCancellation::observe_before(lease.hard_deadline());
        self.worker.spawn_reserved_query(slot, Some(cancellation), move |worker| async move {
            use super::diagnostic_jobs::DiagnosticJobAdmission;
            Ok(match worker.admit_diagnostic_job(lease, profile).await? {
                DiagnosticJobAdmission::Started(job) => Some(job),
                _ => None,
            })
        }).await?
    }

    /// Remove exactly this operation's running marker. A job from another
    /// session or a previous daemon lifetime cannot release a new owner.
    #[doc(hidden)]
    pub async fn release_diagnostic_job(&self, job: super::LeasedDiagnosticJob) -> Result<bool> {
        if !job.belongs_to(&self.lease) { return Ok(false); }
        let slot = self.worker.try_slot()?;
        self.worker.spawn_reserved_query(slot, None, move |worker| async move {
            job.release(&worker).await
        }).await?
    }

    pub(super) async fn stage_semantic_snapshot(
        &self, scope: wosy_protocol::SemanticSnapshotScope, build: super::RootedLlvmPartition,
        check: super::semantic_snapshot::CompleteCheck,
    ) -> Result<Option<super::semantic_snapshot::SnapshotPlan>> {
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        self.worker.spawn_reserved(slot, move |store| {
            store.stage_common_snapshot(&lease, scope, build, check)
        }).await?
    }


    pub(super) fn with_live<T>(&self, apply: impl FnOnce() -> T) -> Option<T> {
        self.lease.finish_current(apply)
    }

    /// An expired or released lease cannot be renewed.
    pub fn renew(&self) -> bool { self.lease.renew() }

    pub(super) fn deadline(&self) -> Option<Instant> { self.lease.deadline() }

    pub(super) fn hard_deadline(&self) -> Option<Instant> { self.lease.hard_deadline() }

    pub(super) fn connection_id(&self) -> BaseDeclarationConnectionId {
        BaseDeclarationConnectionId(self.lease.ordinal())
    }

    /// Drop the client session; already started reads retain their own roots.
    pub fn release(self) {}

    /// Page through committed base-source pins of this leased workspace.
    /// No socket request, CLI routing or new retention authority.
    pub async fn source_pin_page(
        &self, cursor: Option<SourcePinPageCursor>, page_rows: NonZeroUsize,
        limits: BaseCstAdmissionLimits,
    ) -> Result<SourcePinPage> {
        if cursor.as_ref().is_some_and(|cursor| !cursor.is_for(&self.lease)) {
            return Err("source pin cursor belongs to another opened session".into());
        }
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        self.worker.spawn_reserved(slot, move |store| {
            store.leased_source_pin_page(&lease, cursor, page_rows, limits)
        }).await?
    }

    /// Match one bounded local intent page against committed mirror rows.
    /// A result is true only for the exact reflected intent in this read
    /// cut, in input order. It does not reconcile or confirm durability.
    pub async fn observe_source_pin_intents(
        &self, intents: Vec<SourcePinIntent>, limits: BaseCstAdmissionLimits,
    ) -> Result<Vec<bool>> {
        if intents.len() > super::pins::MAX_LIST_ROWS {
            return Err("source pin observation exceeds the page window".into());
        }
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        self.worker.spawn_reserved(slot, move |store| {
            store.observe_leased_pin_intents(&lease, &intents, limits)
        }).await?
    }

    pub(super) async fn project_base_declarations(
        &self, binding: BaseCstProposalBinding, proposal: BaseCstProposal,
        limits: BaseCstAdmissionLimits, declaration_bytes: usize,
    ) -> Result<PreparedBaseDeclarations> {
        self.worker.prepare_base_cst_with_lease(binding, proposal, limits, declaration_bytes,
            super::source_proposal::AdmissionLease::Connection(Arc::clone(&self.lease))).await
    }

    /// Examine one candidate with this local session's published-source lease.
    /// No framed action or live workspace configuration participates.
    pub async fn project_closed_comptime(
        &self, request: RootedClosedComptimeRequest,
    ) -> Result<RootedClosedComptimeProjection> {
        self.project_closed_comptime_in(request, SiteScope::AuthoredFile).await
    }

    /// Project just the first authored initialization of the actual target
    /// entry. A valid program reaching implicit main enters this binding
    /// before any authored predecessor. No general reachability or result
    /// authority, and no new framed or native command.
    pub async fn project_first_entry_comptime(
        &self, request: RootedClosedComptimeRequest,
    ) -> Result<RootedClosedComptimeProjection> {
        self.project_closed_comptime_in(request, SiteScope::FirstTargetInitializer).await
    }

    /// Derive one direct evaluator and its typed literal inputs from the
    /// actual leased singleton target entry. No framed action or runner.
    pub async fn project_direct_function_comptime(
        &self, request: RootedClosedComptimeRequest,
    ) -> Result<RootedDirectFunctionComptimeProjection> {
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        self.worker.spawn_reserved(slot, move |store| {
            store.project_direct_function_comptime_for_lease(&lease, request)
        }).await?
    }

    /// Derive a bounded startup plan from the exact local singleton lease.
    /// The byte cap is aggregate LLVM egress, not total compiler memory.
    pub async fn project_direct_startup_comptime(
        &self, request: RootedClosedComptimeRequest,
    ) -> Result<RootedDirectStartupComptimeProjection> {
        self.project_startup_comptime_using(request, |store, lease, request| {
            store.project_direct_startup_comptime_for_lease(lease, request, derive_direct_startup_comptime_plan)
        }).await
    }

    /// The same local leased plan projection for two literal formals. Unequal
    /// typed tuples remain distinct even when their evaluator LLVM is equal.
    pub async fn project_direct_pair_startup_comptime(
        &self, request: RootedClosedComptimeRequest,
    ) -> Result<RootedDirectStartupComptimeProjection<2>> {
        self.project_startup_comptime_using(request, |store, lease, request| {
            store.project_direct_startup_comptime_for_lease(lease, request, derive_direct_pair_startup_comptime_plan)
        }).await
    }

    /// Inspect the verified one-hop forwarding plan on the local singleton
    /// lease, using the same aggregate text budget as direct startup.
    pub async fn project_forwarded_pair_startup_comptime(
        &self, request: RootedClosedComptimeRequest,
    ) -> Result<RootedForwardedPairStartupComptimeProjection> {
        self.project_startup_comptime_using(request, SourceStore::project_forwarded_pair_startup_comptime_for_lease).await
    }

    /// Prepare the exact already-committed singleton, including first Build.
    /// No synthetic predecessor, inherited tool result, or runtime execution.
    #[cfg(target_os = "linux")]
    pub async fn prepare_selected_pair_wasip1(
        &self, request: RootedClosedComptimeRequest, max_stdout: usize,
    ) -> Result<SelectedPairComptimePreparation<'_>> {
        let answer = self.project_startup_comptime_using(request, move |store, lease, request| {
            store.project_selected_pair_wasip1_for_lease(lease, request, max_stdout, false)
        }).await?;
        self.selected_pair_owner(answer)
    }

    /// Discover exactly one authored site in the authenticated selected
    /// singleton, without interpreting source text in the CLI.
    #[cfg(target_os = "linux")]
    pub async fn prepare_unique_selected_pair_wasip1(
        &self, profile: String, limits: BaseCstAdmissionLimits, output_bytes: usize, max_stdout: usize,
    ) -> Result<SelectedPairComptimePreparation<'_>> {
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        let answer = self.worker.spawn_reserved(slot, move |store| {
            store.project_unique_selected_pair_for_lease(&lease, profile, limits, output_bytes, max_stdout)
        }).await??;
        self.selected_pair_owner(answer)
    }

    #[cfg(target_os = "linux")]
    pub async fn prepare_selected_wasip1_comptime(
        &self, profile: String, limits: BaseCstAdmissionLimits, output_bytes: usize,
    ) -> Result<SelectedComptimePreparation<'_>> {
        use super::rooted_comptime::RootedSelectedComptime;
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        let answer = self.worker.spawn_reserved(slot, move |store| {
            store.project_selected_wasip1_for_lease(&lease, profile, limits, output_bytes)
        }).await??;
        Ok(match answer {
            Err(reason) => SelectedComptimePreparation::Refused(reason),
            Ok((configuration_inputs, plan)) => {
                self.lease.finish_current(|| ()).ok_or("selected comptime source lease expired")?;
                let execution_seal = wosy_project::packages::PreparedComptimeExecutionSeal::fresh();
                match plan {
                    RootedSelectedComptime::ProjectTyped => SelectedComptimePreparation::ProjectTyped,
                    RootedSelectedComptime::NoSites => SelectedComptimePreparation::NoSites,
                    RootedSelectedComptime::Pair(plan) => SelectedComptimePreparation::Pair(SelectedPairComptimeOwner {
                        lease: self.lease.as_ref(), store: self.worker.owned_source_store(), configuration_inputs, plan, execution_seal,
                    }),
                    RootedSelectedComptime::Ordered(plan) => SelectedComptimePreparation::Ordered(SelectedOrderedComptimeOwner {
                        lease: self.lease.as_ref(), store: self.worker.owned_source_store(), configuration_inputs, plan, execution_seal,
                    }),
                    RootedSelectedComptime::Exports(plan) => SelectedComptimePreparation::Exports(SelectedExportedComptimeOwner {
                        lease: self.lease.as_ref(), store: self.worker.owned_source_store(), configuration_inputs, plan, execution_seal,
                    }),
                }
            }
        })
    }

    #[cfg(target_os = "linux")]
    fn selected_pair_owner(&self, answer: std::result::Result<(NodeId, super::RootedPairCallGraphComptimePlan),
        super::RootedClosedComptimeRefusal>) -> Result<SelectedPairComptimePreparation<'_>> {
        Ok(match answer {
            Err(reason) => SelectedPairComptimePreparation::Refused(reason),
            Ok((configuration_inputs, plan)) => {
                self.lease.finish_current(|| ()).ok_or("selected comptime source lease expired")?;
                SelectedPairComptimePreparation::Ready(SelectedPairComptimeOwner {
                    lease: self.lease.as_ref(), store: self.worker.owned_source_store(), configuration_inputs, plan,
                    execution_seal: wosy_project::packages::PreparedComptimeExecutionSeal::fresh(),
                })
            }
        })
    }

    async fn project_startup_comptime_using<T: Send + 'static>(
        &self, request: RootedClosedComptimeRequest,
        project: impl FnOnce(&SourceStore, &SourceLease, RootedClosedComptimeRequest) -> Result<T> + Send + 'static,
    ) -> Result<T> {
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        self.worker.spawn_reserved(slot, move |store| project(store, &lease, request)).await?
    }

    async fn project_closed_comptime_in(
        &self, request: RootedClosedComptimeRequest, scope: SiteScope,
    ) -> Result<RootedClosedComptimeProjection> {
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        self.worker.spawn_reserved(slot, move |store| {
            store.project_closed_comptime_for_lease(&lease, request, scope)
        }).await?
    }

    pub async fn dispatch(&self, request: BuildDiagnosticRequest) -> Result<BuildDiagnosticResponse<Diagnostic>> {
        let (_observer, cancellation) = QueryCancellation::observe_before(self.hard_deadline());
        self.dispatch_analysis(request, Some(cancellation)).await
    }

    /// Project one exact additional authored root artifact. Its scope is
    /// the selected published target/profile, not another package or any
    /// caller-supplied builder. No external builder runs here.
    pub async fn project_named_root_artifact(
        &self, profile: String, artifact: String, limits: BaseCstAdmissionLimits, output_bytes: usize,
    ) -> Result<super::RootedNamedArtifactProjection> {
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        self.worker.spawn_reserved(slot, move |store| {
            store.project_named_ll_for_lease(&lease, profile, artifact, limits, output_bytes)
        }).await?
    }

    /// Explicit local projection through a separate fresh ordinary Build
    /// analysis. The diagnostic-only framed command cannot request this.
    pub async fn project_ordinary_llvm(
        &self, profile: String, source_limits: BaseCstAdmissionLimits, output_bytes: usize,
    ) -> Result<RootedLlvmProjection> {
        self.project_llvm(profile, source_limits, output_bytes, RootedLlvmIdentity::Authored).await
    }

    /// Explicit local projection; Executable uses verified executable CST
    /// identity and the worker's Tokio time driver for shared-flight waiting.
    /// The ordinary CLI, exported labels and wire stay unchanged.
    pub async fn project_llvm(
        &self, profile: String, source_limits: BaseCstAdmissionLimits, output_bytes: usize,
        identity: RootedLlvmIdentity,
    ) -> Result<RootedLlvmProjection> {
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        if identity == RootedLlvmIdentity::Executable {
            let (_observer, cancellation) = QueryCancellation::observe();
            return self.worker.spawn_reserved_query(slot, Some(cancellation), move |worker| {
                super::rooted_llvm::project_executable_on_worker(worker, lease, profile, source_limits, output_bytes)
            }).await?;
        }
        self.worker.spawn_reserved(slot, move |store| {
            store.project_ll_for_lease(&lease, profile, source_limits, output_bytes, identity)
        }).await?
    }

    pub(super) async fn project_ordinary_llvm_framed(
        &self, profile: String, limits: BaseCstAdmissionLimits, output_bytes: usize, builder_inputs: bool, executable: bool,
    ) -> Result<(RootedLlvmProjection, Option<OrdinaryLlvmBuilderWitness>)> {
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        let (_observer, cancellation) = QueryCancellation::observe_before(self.hard_deadline());
        self.worker.spawn_reserved_query(slot, Some(cancellation.clone()), move |worker| async move {
            worker.phase(None, move |store| store.project_framed_ll(&lease, profile, limits,
                output_bytes, builder_inputs, executable, || QueryCancellation::check(Some(&cancellation)))).await
        }).await?
    }

    pub(super) async fn dispatch_framed(&self, request: BuildDiagnosticRequest) -> Result<BuildDiagnosticResponse<Diagnostic>> {
        self.dispatch(request).await
    }

    /// Save the actual ordinary Build diagnostic outcome for this exact
    /// leased revision. An archive is historical evidence, never a reusable
    /// Build/Check verdict, artifact or caller-supplied diagnostic.
    pub async fn save_build_diagnostic(
        &self, profile: &str, name: &str, limits: BaseCstAdmissionLimits, max_report_bytes: usize,
    ) -> Result<SavedBuildDiagnostic> {
        super::saved_diagnostics::validate_name(name)?;
        super::saved_diagnostics::validate_profile(profile, max_report_bytes)?;
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        let (_observer, cancellation) = QueryCancellation::observe_before(self.hard_deadline());
        let (profile, name) = (profile.to_owned(), name.to_owned());
        self.worker.spawn_reserved_query(slot, Some(cancellation), move |worker| async move {
            super::saved_diagnostics::save(&worker, lease, &name, profile, limits, max_report_bytes).await
        }).await?
    }

    /// Read a named historical diagnostic belonging to this lease's
    /// workspace, using the archive's exact authored revision.
    pub async fn saved_build_diagnostic(
        &self, name: &str, limits: BaseCstAdmissionLimits, max_report_bytes: usize,
    ) -> Result<Option<SavedBuildDiagnostic>> {
        self.read_saved_build_diagnostic(name, limits, max_report_bytes, false).await
            .map(|view| view.map(SavedBuildDiagnosticView::into_report))
    }

    /// Read the same archive with its bounded, verified authored label
    /// sources. A historical root need not be (or become) an active snapshot.
    pub async fn saved_build_diagnostic_view(
        &self, name: &str, limits: BaseCstAdmissionLimits, max_report_bytes: usize,
    ) -> Result<Option<SavedBuildDiagnosticView>> {
        self.read_saved_build_diagnostic(name, limits, max_report_bytes, true).await
    }

    async fn read_saved_build_diagnostic(
        &self, name: &str, limits: BaseCstAdmissionLimits, max_report_bytes: usize,
        include_authored: bool,
    ) -> Result<Option<SavedBuildDiagnosticView>> {
        super::saved_diagnostics::validate_name(name)?;
        let slot = self.worker.try_slot()?;
        let name = name.to_owned();
        let lease = Arc::clone(&self.lease);
        self.worker.spawn_reserved(slot, move |store| {
            super::saved_diagnostics::read(store, &lease, &name, limits, max_report_bytes, include_authored)
        }).await?
    }

    async fn dispatch_analysis(
        &self, request: BuildDiagnosticRequest, cancellation: Option<QueryCancellation>,
    ) -> Result<BuildDiagnosticResponse<Diagnostic>> {
        let BuildDiagnosticRequest::BuildDiagnostics { version, profile } = request;
        if version != BUILD_DIAGNOSTIC_VERSION { return Err(BuildRequestRejection::Version.into()); }
        if let Some(signal) = &cancellation { signal.check_cutoff()?; }
        let slot = self.worker.try_slot()?;
        let lease = Arc::clone(&self.lease);
        self.worker.spawn_reserved_query(slot, cancellation, move |worker| async move {
            use super::diagnostic_jobs::DiagnosticJobAdmission;
            let job = match worker.admit_diagnostic_job(Arc::clone(&lease), profile.clone()).await? {
                DiagnosticJobAdmission::Started(job) => Some(job),
                DiagnosticJobAdmission::NotRecordable => None,
                DiagnosticJobAdmission::Duplicate => return Err(super::StorageAdmissionError::Busy.into()),
                DiagnosticJobAdmission::Expired => return Err(BuildRequestRejection::Expired.into()),
            };
            let analysis = analyze_leased(&worker, &lease, &profile).await;
            if let Some(job) = job {
                let released = job.release(&worker).await;
                if analysis.is_ok() { released?; }
            }
            let analysis = analysis?;
            worker.check_active()?;
            lease.finish_current(|| BuildDiagnosticResponse::BuildDiagnostics {
                version, source_root: analysis.source_root, profile,
                preparation: analysis.preparation, receipt: analysis.key.digest(),
                phase: analysis.phase, origin: analysis.origin, diagnostics: analysis.diagnostics,
            }).ok_or_else(|| BuildRequestRejection::Expired.into())
        }).await?
    }
}

async fn analyze_leased(worker: &QueryWorker, lease: &SourceLease, profile: &str) -> Result<RootedBuildAnalysis> {
    prepare_leased(worker, lease, profile).await?.build_analysis_with(Some(worker)).await
}

async fn prepare_leased<'a>(
    worker: &'a QueryWorker, lease: &SourceLease, profile: &str,
) -> Result<RootedPreparedProject<'a>> {
    let grant = lease.grant();
    let snapshot = worker.phase(None, move |store| {
        store.leased_source_snapshot(grant)?.map(|source| source.configured()).transpose()
    }).await?;
    let Some(snapshot) = snapshot else { return Err(BuildRequestRejection::Expired.into()); };
    // SurrealKV commits can schedule blocking work; await on the async task.
    worker.store.prepare_configured(snapshot, profile, Some(worker), Some(lease)).await
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BuildAnalysisOrigin, SourceStore, StorageAdmissionError};
    use wosy_protocol::NodeId;
    use std::future::{poll_fn, Future};
    use std::num::NonZeroUsize;
    use std::path::PathBuf;
    use std::sync::{mpsc, Arc};
    use std::task::Poll;

    #[test]
    #[ignore = "requires two published revisions of a small legitimate workspace"]
    fn leased_resolution_reuses_only_compiler_owned_exact_positive_state() {
        use wosy_compiler::{analyze_scalar_build, ScalarProject};
        let project = PathBuf::from(std::env::var_os("WOSY_RESOLUTION_PROJECT").unwrap());
        let store_path = PathBuf::from(std::env::var_os("WOSY_RESOLUTION_STORE").unwrap());
        let root = |field| NodeId::parse_hex(&std::env::var(field).unwrap()).unwrap();
        let first = root("WOSY_RESOLUTION_FIRST");
        let second = root("WOSY_RESOLUTION_ANNOTATED");
        assert_ne!(first, second);
        let fresh: Vec<_> = std::env::var("WOSY_RESOLUTION_PRESSURE").unwrap().split(',')
            .map(|hex| NodeId::parse_hex(hex).unwrap()).collect();
        assert_eq!(fresh.len(), 5);
        let oversized = root("WOSY_RESOLUTION_OVERSIZED");
        let runtime = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
        runtime.block_on(async {
            for reopen in [false, true] {
                let store = Arc::new(SourceStore::open(&store_path, 8 << 20).unwrap());
                let one = NonZeroUsize::new(1).unwrap();
                let worker = SourceStorageWorker::new(Arc::clone(&store), tokio::runtime::Handle::current(), one, one, one).unwrap();
                let selection = |root| BuildSourceSelection { root, project: project.to_str().unwrap().into(), target: "app".into() };
                let open = |root| worker.open_build_diagnostics(selection(root), Duration::from_secs(60));

                async fn query(session: &BuildDiagnosticSession<'_>, profile: &'static str)
                    -> Result<(bool, bool, ScalarProject, Vec<Diagnostic>, Duration)> {
                    let slot = session.worker.try_slot()?;
                    let lease = Arc::clone(&session.lease);
                    let (_observer, signal) = QueryCancellation::observe_before(session.hard_deadline());
                    session.worker.spawn_reserved_query(slot, Some(signal), move |worker| async move {
                        let view = prepare_leased(&worker, &lease, profile).await?;
                        let prepared = view.prepared().ok_or("expected a positively prepared compiler project")?;
                        Ok((view.report.reused_live_resolution, view.report.reused_live_preparation,
                            prepared.project().clone(), analyze_scalar_build(prepared).diagnostics().to_vec(),
                            view.report.compiler_preparation + view.report.materialized_bodies))
                    }).await?
                }

                let a = open(first).await.unwrap().unwrap();
                let b = open(second).await.unwrap().unwrap();
                for profile in ["dev", "native"] {
                    let (hit, live, project, diagnostics, cold_time) = query(&a, profile).await.unwrap();
                    assert!(!hit && !live && diagnostics.is_empty());
                    let (hit, live, same, repeated, warm_time) = query(&a, profile).await.unwrap();
                    assert!(hit && !live);
                    assert_eq!((same, repeated), (project.clone(), diagnostics.clone()));
                    let plain = store.rooted_prepared_project(first, profile).await.unwrap().unwrap();
                    assert!(!plain.report.reused_live_resolution);
                    let ordinary = plain.prepared().unwrap();
                    assert_eq!(ordinary.project(), &project);
                    assert_eq!(analyze_scalar_build(ordinary).diagnostics(), diagnostics);
                    drop(plain);
                    let (hit, live, changed, rederived, _) = query(&b, profile).await.unwrap();
                    // The exact authored root changed. Its executable semantics
                    // match, but no previous-root positive was consulted.
                    assert!(!hit && !live);
                    assert_eq!((changed, rederived), (project, diagnostics));
                    let another = open(first).await.unwrap().unwrap();
                    let (hit, live, _, _, _) = query(&another, profile).await.unwrap();
                    assert!(hit && !live);
                    another.lease.release();
                    let error = query(&another, profile).await.unwrap_err();
                    assert!(matches!(error.downcast_ref::<BuildRequestRejection>(), Some(BuildRequestRejection::Expired)));
                    println!("{profile} reopen={reopen}: fresh={}µs handoff={}µs",
                        cold_time.as_micros(), warm_time.as_micros());
                }
                for &root in &fresh {
                    let extra = open(root).await.unwrap().unwrap();
                    let (hit, live, _, diagnostics, _) = query(&extra, "dev").await.unwrap();
                    assert!(!hit && !live && diagnostics.is_empty());
                }
                // Initial slots were A.dev, B.dev, A.native, B.native.
                // Five later inserts evict only A.dev despite its warm reads.
                assert!(query(&a, "native").await.unwrap().0);
                assert!(!query(&a, "dev").await.unwrap().0);
                let big = open(oversized).await.unwrap().unwrap();
                for _ in 0..2 {
                    let (hit, live, _, diagnostics, _) = query(&big, "dev").await.unwrap();
                    assert!(!hit && !live && diagnostics.is_empty());
                }
                big.release();
                let slot = a.worker.try_slot().unwrap();
                let (observer, signal) = QueryCancellation::observe();
                drop(observer);
                let open_lease = Arc::clone(&a.lease);
                let stopped = a.worker.spawn_reserved_query(slot, Some(signal), move |worker| async move {
                    // A detached observer cannot warm-access another valid
                    // session's already-retained project preparation.
                    prepare_leased(&worker, &open_lease, "native").await.map(|_| ())
                }).await.unwrap();
                assert!(stopped.is_err());
                assert!(query(&a, "native").await.unwrap().0);
                println!("genuine eighth/ninth FIFO, oversize bypass and observer refusal; reopen={reopen}");
                a.release();
                b.release();
                drop(worker);
                Arc::into_inner(store).ok_or("worker still held").unwrap().close().await.unwrap();
            }
        });
    }

    #[test]
    #[ignore = "requires a disposable store with a published source root"]
    fn cancelled_queued_session_does_not_publish_and_shares_worker_capacity() {
        let path = PathBuf::from(std::env::var_os("WOSY_TEST_IMAGE_STORE").unwrap());
        let root = NodeId::parse_hex(&std::env::var("WOSY_TEST_IMAGE_ROOT").unwrap()).unwrap();
        let runtime = tokio::runtime::Builder::new_current_thread().max_blocking_threads(1).build().unwrap();
        let handle = runtime.handle().clone();
        runtime.block_on(async {
            let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
            let bound = |value| NonZeroUsize::new(value).unwrap();
            let worker = SourceStorageWorker::new(
                Arc::clone(&store), handle.clone(), bound(1), bound(1), bound(20_000),
            ).unwrap();
            let workspace = path.parent().unwrap().join("project").canonicalize().unwrap();
            let selected = BuildSourceSelection { root, project: workspace.to_str().unwrap().into(), target: "app".into() };
            assert!(worker.open_build_diagnostics(BuildSourceSelection { root: NodeId([91; 32]), ..selected.clone() },
                Duration::from_secs(60)).await.unwrap().is_none());
            let open = || worker.open_build_diagnostics(selected.clone(), Duration::from_secs(60));
            let session = open().await.unwrap().unwrap();
            let request = || BuildDiagnosticRequest::BuildDiagnostics {
                version: BUILD_DIAGNOSTIC_VERSION, profile: "dev".into(),
            };
            let bad_version = session.dispatch(BuildDiagnosticRequest::BuildDiagnostics {
                version: BUILD_DIAGNOSTIC_VERSION + 1, profile: "dev".into(),
            }).await.unwrap_err();
            assert_eq!(bad_version.to_string(), "unsupported Build diagnostic protocol version");

            // Hold the actual blocking worker while a request waits for the
            // sole admitted slot. This is a fixture barrier, not a second queue.
            let (entered, waiting) = tokio::sync::oneshot::channel();
            let (release, blocked) = mpsc::channel();
            let barrier = handle.spawn_blocking(move || {
                entered.send(()).unwrap();
                blocked.recv().unwrap();
            });
            waiting.await.unwrap();
            let mut pending = Box::pin(session.dispatch(request()));
            assert!(poll_fn(|cx| Poll::Ready(pending.as_mut().poll(cx).is_pending())).await);
            assert!(matches!(worker.try_inspect(root, &[], &[]), Err(StorageAdmissionError::Busy)));
            drop(pending);
            session.release();
            assert!(matches!(worker.try_inspect(root, &[], &[]), Err(StorageAdmissionError::Busy)));
            release.send(()).unwrap();
            barrier.await.unwrap();
            let fresh = loop {
                match open().await {
                    Ok(Some(session)) => break session,
                    Err(error) if error.downcast_ref::<StorageAdmissionError>() == Some(&StorageAdmissionError::Busy) => {
                        tokio::task::yield_now().await;
                    }
                    _ => panic!("expected a new lease after queue drain"),
                }
            };
            assert!(fresh.dispatch(BuildDiagnosticRequest::BuildDiagnostics {
                version: BUILD_DIAGNOSTIC_VERSION, profile: "not-configured".into(),
            }).await.is_err());
            let response = fresh.dispatch(request()).await.unwrap();
            let BuildDiagnosticResponse::BuildDiagnostics { source_root, origin, .. } = response;
            assert_eq!((source_root, origin), (root, BuildAnalysisOrigin::Derived));
            fresh.release();
            drop(worker);
            Arc::try_unwrap(store).ok().expect("owned store").close().await.unwrap();
        });
    }
}

#[derive(Debug)]
pub(super) enum BuildRequestRejection {
    Version,
    Expired,
}

impl std::fmt::Display for BuildRequestRejection {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Version => "unsupported Build diagnostic protocol version",
            Self::Expired => "Build diagnostic session lease expired",
        })
    }
}

impl std::error::Error for BuildRequestRejection {}
