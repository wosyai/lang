//! Composition of registered source/target resolution, canonical Build and
//! the real Comptime and Check producers. No local checker or default proof
//! verdict lives in this transport adapter.
use crate::{
    canonical_check::{CheckAttempt, FinishedCheck}, comptime::{ComptimeValue, ExpectedInvocation},
    graph::{CasStore, Error, GraphStore, LeaseGrant, Node, NodeId},
    prepare::{PreparationRequest, PreparedRevision, ResolvedConfiguration, ResolvedRouting, RoutingError, SourceCatalog},
    project_route::{BuildEnvironment, CommandPlan}, projection::ReadyProjection,
    session::{AcceptedDraftBatch, CompilerProducers, ComptimeDraft, DraftProgress, DraftReadScope, DeriveAttempt, ProjectionResult, SelectedComptime}, source_metadata::LanguageAuthority,
};
use serde::Serialize;
use std::{collections::BTreeMap, io, path::{Path, PathBuf}, sync::Arc, time::{SystemTime, UNIX_EPOCH}};
use wosy_protocol::{CheckOptions, Diagnostic, Outcome, Projection};

pub struct Checked<W> {
    pub outcome: Outcome,
    pub diagnostics: Vec<Diagnostic>,
    pub witness: W,
    pub analysis_inputs: Vec<NodeId>,
    pub evidence: Vec<Node>,
}

pub struct BuildInputs {
    pub mounted: Node,
    pub patches: Vec<NodeId>,
    pub auxiliary: Vec<Node>,
    pub parameters: BTreeMap<String, String>,
    pub reachable_artifacts: std::collections::BTreeSet<String>,
}

/// Each adapter must be supplied by the compiler implementation. An
/// unfinished Check is deliberately not a rejected or accepted projection.
pub trait Engines {
    type Witness: Serialize;

    fn producer_version(&self, projection: Projection) -> Option<[u8; 32]>;
    fn lowered_compiler_rules(&self) -> [u8; 32];
    fn comptime(&mut self, store: &GraphStore, command: &CommandPlan, prepared: &PreparedRevision)
        -> Result<SelectedComptime, Error>;
    fn draft_comptime(&mut self, store: Arc<GraphStore>, command: Arc<CommandPlan>,
        draft: Arc<ComptimeDraft>, scope: DraftReadScope)
        -> impl std::future::Future<Output = Result<SelectedComptime, Error>>;
    fn validate_draft_comptime(&mut self, store: &GraphStore, command: &CommandPlan,
        draft: &ComptimeDraft, invocation: &ExpectedInvocation, schema: &Node, value: &ComptimeValue) -> Result<(), Error>;
    fn finish_draft(&mut self, store: Arc<GraphStore>, command: Arc<CommandPlan>,
        draft: Arc<ComptimeDraft>, accepted: AcceptedDraftBatch, grant: LeaseGrant, scope: DraftReadScope)
        -> impl std::future::Future<Output = Result<DraftProgress, Error>>;
    fn validate_comptime(&mut self, store: &GraphStore, command: &CommandPlan,
        prepared: &PreparedRevision, invocation: &ExpectedInvocation, schema: &Node, value: &ComptimeValue) -> Result<(), Error>;
    fn build_inputs(&mut self, store: &GraphStore, command: &CommandPlan, prepared: &PreparedRevision, ready: &ReadyProjection)
        -> Result<BuildInputs, Error>;
    fn build_evidence(
        &mut self, store: &GraphStore, command: &CommandPlan, prepared: &PreparedRevision,
        result: &wosy_compiler::ScalarBuildValidation<'_>,
    ) -> Result<crate::canonical_build::BuildEvidence, Error>;
    /// Only report false with actual evidence that no authored output needs
    /// original source. A source-aware result is never shared across a change
    /// to the annotation/position plane.
    fn observes_authored_source(&mut self, store: &GraphStore, command: &CommandPlan,
        prepared: &PreparedRevision, coverage: CheckOptions) -> Result<bool, Error>;
    fn check(&mut self, store: &GraphStore, command: &CommandPlan, prepared: &PreparedRevision,
        ready: &ReadyProjection, coverage: CheckOptions, source: Option<&LanguageAuthority>)
        -> impl std::future::Future<Output = Result<Option<Checked<Self::Witness>>, Error>>;
}

pub struct ProjectSession<E> {
    workspace: PathBuf,
    plan: Option<Arc<CommandPlan>>,
    cas: Arc<CasStore>,
    engines: E,
    language: LanguageAuthority,
    maximum_ir_bytes: u64,
    maximum_witness_bytes: u64,
}

impl<E> ProjectSession<E> {
    /// The caller supplies the registry-authorized workspace root, never a
    /// path from an OpenWorkspace or compilation frame.
    pub fn new(workspace: &Path, cas: Arc<CasStore>, engines: E, language: LanguageAuthority, maximum_ir_bytes: u64,
        maximum_witness_bytes: u64) -> Result<Self, Error> {
        if !workspace.is_absolute() || maximum_ir_bytes == 0 || maximum_witness_bytes == 0 {
            return Err(Error::Invalid("invalid registered compiler workspace or output limits"));
        }
        Ok(Self { workspace: workspace.to_path_buf(), plan: None, cas, engines, language, maximum_ir_bytes, maximum_witness_bytes })
    }
}

impl<E: Engines> CompilerProducers for ProjectSession<E> {
    fn configuration(&mut self, request: &PreparationRequest) -> Result<ResolvedConfiguration, Error> {
        let plan = CommandPlan::load(&self.workspace, request)?;
        let configuration = plan.configuration()?;
        self.plan = Some(Arc::new(plan));
        Ok(configuration)
    }

    fn route(&mut self, accepted: &mut SourceCatalog<'_, '_>) -> Result<ResolvedRouting, RoutingError> {
        self.plan.as_ref().ok_or(Error::Invalid("no authenticated compiler project plan"))?.route(accepted)
    }

    fn select_comptime(&mut self, store: &GraphStore, prepared: &PreparedRevision) -> Result<SelectedComptime, Error> {
        let plan = self.plan.as_ref().ok_or(Error::Invalid("no authenticated compiler project plan"))?;
        self.engines.comptime(store, plan, prepared)
    }

    async fn select_draft_comptime(
        &mut self, store: Arc<GraphStore>, draft: Arc<ComptimeDraft>, scope: DraftReadScope,
    ) -> Result<SelectedComptime, Error> {
        let plan = self.plan.as_ref().ok_or(Error::Invalid("no authenticated compiler project plan"))?;
        self.engines.draft_comptime(store, plan.clone(), draft, scope).await
    }

    fn validate_draft_comptime(&mut self, store: &GraphStore, draft: &ComptimeDraft,
        invocation: &ExpectedInvocation, schema: &Node, value: &ComptimeValue) -> Result<(), Error> {
        let plan = self.plan.as_ref().ok_or(Error::Invalid("no authenticated compiler project plan"))?;
        self.engines.validate_draft_comptime(store, plan, draft, invocation, schema, value)
    }

    async fn finish_draft(
        &mut self, store: Arc<GraphStore>, draft: Arc<ComptimeDraft>, accepted: AcceptedDraftBatch,
        grant: LeaseGrant, scope: DraftReadScope,
    ) -> Result<DraftProgress, Error> {
        let plan = self.plan.as_ref().ok_or(Error::Invalid("no authenticated compiler project plan"))?;
        self.engines.finish_draft(store, plan.clone(), draft, accepted, grant, scope).await
    }

    fn admit_watches<'a>(
        &self, selected: impl IntoIterator<Item = &'a crate::comptime::FragmentAnchor>,
        reports: Vec<wosy_protocol::comptime_key::WatchReport>,
    ) -> Result<BTreeMap<wosy_protocol::ComptimeDeclaration, crate::comptime::WatchEvidence>, Error> {
        self.plan.as_ref().ok_or(Error::Invalid("no authenticated compiler project plan"))?
            .admit_comptime_watch_round(selected, reports)
    }

    fn validate_comptime(&mut self, store: &GraphStore, prepared: &PreparedRevision, requested: &ExpectedInvocation,
        schema: &Node, value: &ComptimeValue) -> Result<(), Error> {
        let plan = self.plan.as_ref().ok_or(Error::Invalid("no authenticated compiler project plan"))?;
        self.engines.validate_comptime(store, plan, prepared, requested, schema, value)
    }

    fn projection_version(&self, projection: Projection) -> Option<[u8; 32]> {
        let producer = self.engines.producer_version(projection)?;
        if !matches!(projection, Projection::Check(_)) { return Some(producer); }
        let mut hash = blake3::Hasher::new_derive_key("Wosy Check producer and authored language metadata v1");
        hash.update(&producer);
        hash.update(self.language.version().as_bytes());
        Some(*hash.finalize().as_bytes())
    }

    fn observes_authored_source(&mut self, store: &GraphStore, prepared: &PreparedRevision,
        coverage: CheckOptions,
    ) -> Result<bool, Error> {
        let plan = self.plan.as_ref().ok_or(Error::Invalid("no authenticated compiler project plan"))?;
        self.engines.observes_authored_source(store, plan, prepared, coverage)
    }

    async fn derive(
        &mut self, store: &GraphStore, attempt: DeriveAttempt, prepared: PreparedRevision, ready: &ReadyProjection,
    ) -> Result<ProjectionResult, Error> {
        let plan = self.plan.take().ok_or(Error::Invalid("no authenticated compiler project plan"))?;
        let producer = self.projection_version(ready.projection)
            .ok_or(Error::Invalid("no real producer registered for requested projection"))?;
        match ready.projection {
            Projection::Build => {
                let inputs = self.engines.build_inputs(store, &plan, &prepared, ready)?;
                plan.complete_build(store, &self.cas, &prepared, ready, attempt, producer, BuildEnvironment {
                    compiler_rules: self.engines.lowered_compiler_rules(), build_inputs: inputs.mounted,
                    auxiliary_nodes: inputs.auxiliary, patches: inputs.patches, effective_parameters: inputs.parameters,
                    reachable_artifacts: inputs.reachable_artifacts,
                    maximum_ir_bytes: self.maximum_ir_bytes, clock: &now_unix_millis,
                }, |validation| self.engines.build_evidence(store, &plan, &prepared, validation)).await
            }
            Projection::Check(coverage) => {
                let closed = self.engines.check(store, &plan, &prepared, ready, coverage,
                    ready.check_metadata.map(|_| &self.language)).await?
                    .ok_or(Error::Invalid("Check producer returned without a finalized result"))?;
                crate::canonical_check::publish(store, &self.cas, CheckAttempt {
                    ready, retention: attempt.retention, claim: attempt.claim, producer, now_unix_millis: &now_unix_millis,
                }, FinishedCheck {
                    coverage, outcome: closed.outcome, diagnostics: closed.diagnostics, authored_witness: &closed.witness,
                    witness_byte_limit: self.maximum_witness_bytes, analysis_inputs: closed.analysis_inputs, evidence: closed.evidence,
                }).await
            }
            Projection::Parse => Err(Error::Invalid("Parse does not accept a projection worker")),
        }
    }
}

pub(crate) fn now_unix_millis() -> Result<u64, Error> {
    let elapsed = SystemTime::now().duration_since(UNIX_EPOCH).map_err(io::Error::other)?;
    Ok(u64::try_from(elapsed.as_millis()).map_err(io::Error::other)?)
}
