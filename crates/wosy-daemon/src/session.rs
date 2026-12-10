//! Command session for the actual compiler path. The authenticated host
//! supplies the resolution and producers; the wire never provides facts,
//! compiler verdicts, current operands, or resolved project inputs.
use crate::{
    comptime::{accept_with_source, bind_retained_values, ComptimeInputs, ComptimeValue, EvaluatorCode, ExpectedInvocation, FragmentAnchor, WatchEvidence},
    graph::{EdgeKind, Error, GraphStore, JobClaim, JobStatus, LeaseGrant, Node, Retainer, RootKind, SnapshotId},
    projection::{admit_projection, restore_projection, ReadyProjection, RestoredProjection, BuildRecord, CheckRecord, Producer},
    prepare::{prepare_revision, PreparationRequest, PreparationResponse, PreparationScope, PreparedRevision, ResolvedConfiguration, ResolvedRouting, RoutingError, SourceCatalog},
};
use std::collections::{BTreeMap, BTreeSet};
use wosy_protocol::{Artifact, ComptimeDeclaration, ComptimeFragment, Diagnostic, Outcome, Projection, Request, Response, RootLease};

/// Descriptor supplied by the real compiler emitter. Do not allocate
/// evaluator wire bytes before authorizing and ranking the prior graph.
pub struct SelectedEvaluator {
    pub authored: std::sync::Arc<FragmentAnchor>,
    pub code: std::sync::Arc<EvaluatorCode>,
    pub inputs: ComptimeInputs,
}

pub struct SelectedComptime {
    pub invocations: Vec<SelectedEvaluator>,
    /// Current ABI, captured values, rules and other typed input nodes.
    /// No client result becomes an input until the acceptance transaction.
    pub evidence: Vec<Node>,
}

impl SelectedComptime {
    #[cfg(test)]
    pub(crate) async fn schedule(
        self, prior: Option<&crate::graph::GraphRead<'_>>,
    ) -> Result<(Vec<ExpectedInvocation>, Vec<ComptimeFragment>, Vec<Node>), Error> {
        self.schedule_with(async |expected| {
            if let Some(prior) = prior { bind_retained_values(prior, expected).await?; }
            Ok(())
        }).await
    }

    async fn schedule_with(
        self, rank: impl AsyncFnOnce(&mut [ExpectedInvocation]) -> Result<(), Error>,
    ) -> Result<(Vec<ExpectedInvocation>, Vec<ComptimeFragment>, Vec<Node>), Error> {
        let mut staged = BTreeMap::new();
        for node in self.evidence {
            let id = node.id()?;
            staged.entry(id).or_insert(node);
        }
        let mut expected = Vec::with_capacity(self.invocations.len());
        let mut code = BTreeMap::new();
        let mut authored = BTreeMap::new();
        let mut binding = Vec::with_capacity(self.invocations.len());
        let mut distinct = BTreeSet::new();
        for row in self.invocations {
            row.code.validate_selection(&row.authored, &row.inputs)?;
            if row.inputs.watch_fingerprints.is_none() {
                return Err(Error::Invalid("comptime selection lacks client watch observations"));
            }
            row.inputs.validate_commands(&staged)?;
            let parameters = staged.get(&row.inputs.compile_parameters)
                .ok_or(Error::Invalid("comptime selection lacks current compile-time parameter values"))?;
            row.inputs.parameter_values(parameters)?;
            let source_id = row.authored.node().id()?;
            let code_id = row.code.id();
            if !distinct.insert((source_id, row.inputs.specialize)) {
                return Err(Error::Invalid("Prepare selected one comptime invocation more than once"));
            }
            authored.entry(source_id).or_insert(row.authored);
            code.entry(code_id).or_insert(row.code);
            expected.push(ExpectedInvocation { fragment: source_id.wire(), inputs: row.inputs, retained: None });
            binding.push((source_id, code_id));
        }
        rank(&mut expected).await?;
        let mut missing = Vec::new();
        let mut cold = BTreeMap::new();
        for (row, (source, evaluator)) in expected.iter().zip(binding) {
            if row.retained.is_some() { continue; }
            match cold.entry(row.inputs.key()?) {
                std::collections::btree_map::Entry::Vacant(first) => {
                    first.insert(&row.inputs);
                    missing.push(code[&evaluator].request(
                        &authored[&source], &row.inputs, &staged[&row.inputs.compile_parameters],
                    )?);
                }
                std::collections::btree_map::Entry::Occupied(prior) if *prior.get() == &row.inputs => {}
                std::collections::btree_map::Entry::Occupied(_) =>
                    return Err(Error::Invalid("equal comptime keys name different typed inputs")),
            }
        }
        for (id, evaluator) in code {
            staged.entry(id).or_insert_with(|| std::sync::Arc::try_unwrap(evaluator)
                .map_or_else(|read| read.node().clone(), EvaluatorCode::into_node));
        }
        for (id, source) in authored {
            staged.entry(id).or_insert_with(|| std::sync::Arc::try_unwrap(source)
                .map_or_else(|read| read.node().clone(), FragmentAnchor::into_node));
        }
        Ok((expected, missing, staged.into_values().collect()))
    }
}

pub struct ProjectionResult {
    pub root: SnapshotId,
    pub outcome: Outcome,
    pub diagnostics: Vec<Diagnostic>,
    pub artifacts: Vec<Artifact>,
    pub witness: Option<wosy_protocol::Identity>,
}

pub struct ComptimeDraft {
    pub snapshot: SnapshotId,
    pub planning: Box<wosy_compiler::ScalarComptimePreparation>,
    pub occurrence_context: crate::graph::RevisionEvent,
}

/// Draft discovery may read its retained source and type facts, using
/// the daemon-authenticated principal and the current request time.
#[derive(Clone, Copy)]
pub struct DraftReadScope {
    pub principal: Retainer,
    pub now: u64,
    pub previous: Option<wosy_protocol::Identity>,
}

pub use crate::graph::AcceptedDraftBatch;

/// Only the compiler can declare closure. If evaluating one selected
/// input exposes another demand, return the same typed draft and the
/// cumulative selection (old bindings plus newly reached invocations).
pub enum DraftProgress {
    Final(PreparedRevision),
    Next { draft: std::sync::Arc<ComptimeDraft>, reached: SelectedComptime },
}

enum PreparationStage {
    Ready(PreparedRevision),
    Draft(std::sync::Arc<ComptimeDraft>),
}

impl PreparationStage {
    fn snapshot(&self) -> SnapshotId {
        match self { Self::Ready(ready) => ready.snapshot, Self::Draft(draft) => draft.snapshot }
    }
}

pub struct DeriveAttempt {
    pub retention: LeaseGrant,
    pub claim: JobClaim,
}

pub trait CompilerProducers {
    fn configuration(&mut self, request: &PreparationRequest) -> Result<ResolvedConfiguration, Error>;

    fn route(&mut self, accepted: &mut SourceCatalog<'_, '_>) -> Result<ResolvedRouting, RoutingError>;

    fn select_comptime(&mut self, store: &GraphStore, prepared: &PreparedRevision) -> Result<SelectedComptime, Error>;

    /// The same compiler owns demand discovery and emits the reached
    /// evaluator fragments from its typed draft. No separate analyzer.
    fn select_draft_comptime(&mut self, store: std::sync::Arc<GraphStore>, draft: std::sync::Arc<ComptimeDraft>,
        scope: DraftReadScope)
        -> impl std::future::Future<Output = Result<SelectedComptime, Error>>;

    fn validate_draft_comptime(&mut self, store: &GraphStore, draft: &ComptimeDraft,
        requested: &ExpectedInvocation, schema: &Node, value: &ComptimeValue) -> Result<(), Error>;

    fn finish_draft(
        &mut self, store: std::sync::Arc<GraphStore>, draft: std::sync::Arc<ComptimeDraft>,
        accepted: AcceptedDraftBatch, grant: LeaseGrant, scope: DraftReadScope,
    ) -> impl std::future::Future<Output = Result<DraftProgress, Error>>;

    fn admit_watches<'a>(
        &self, selected: impl IntoIterator<Item = &'a FragmentAnchor>,
        reports: Vec<wosy_protocol::comptime_key::WatchReport>,
    ) -> Result<BTreeMap<ComptimeDeclaration, WatchEvidence>, Error>;

    /// Validate the compiler's concrete type and canonical value encoding
    /// before any evaluator output becomes an immutable compiler input.
    fn validate_comptime(
        &mut self, store: &GraphStore, prepared: &PreparedRevision, requested: &ExpectedInvocation,
        schema: &Node, value: &ComptimeValue,
    ) -> Result<(), Error>;

    /// The selected engine supplies its real build/proof schema version.
    /// Parse has no derived compiler projection job.
    fn projection_version(&self, projection: Projection) -> Option<[u8; 32]>;
    fn observes_authored_source(&mut self, store: &GraphStore, prepared: &PreparedRevision,
        coverage: wosy_protocol::CheckOptions) -> Result<bool, Error>;

    fn derive(
        &mut self,
        store: &GraphStore,
        attempt: DeriveAttempt,
        prepared: PreparedRevision,
        ready: &ReadyProjection,
    ) -> impl std::future::Future<Output = Result<ProjectionResult, Error>>;
}

struct Pending {
    prepared: PreparationStage,
    invocations: Vec<ExpectedInvocation>,
    evidence: Vec<Node>,
    result_schema_slots: BTreeMap<crate::graph::NodeId, usize>,
    prior: Option<wosy_protocol::Identity>,
    lease: RootLease,
    sources: BTreeMap<[u8; 32], crate::graph::NodeId>,
    projection: Projection,
}

struct PendingWatches {
    prepared: PreparationStage,
    selected: SelectedComptime,
    prior: Option<wosy_protocol::Identity>,
    challenge: wosy_protocol::comptime_key::WatchChallenge,
    lease: RootLease,
    projection: Projection,
}

pub struct Session<P> {
    store: std::sync::Arc<GraphStore>,
    producers: P,
    principal: Retainer,
    pending: Option<Pending>,
    pending_watches: Option<PendingWatches>,
}

impl<P: CompilerProducers> Session<P> {
    pub fn new(store: std::sync::Arc<GraphStore>, principal: Retainer, producers: P) -> Self {
        Self { store, principal, producers, pending: None, pending_watches: None }
    }

    pub(crate) fn has_preparation(&self) -> bool { self.pending.is_some() || self.pending_watches.is_some() }

    pub(crate) async fn read_partition(
        &self, cas: &crate::graph::CasStore, now: u64, selected: crate::partition::Selection,
    ) -> Result<Response, Error> {
        crate::partition::read(&self.store, cas, self.principal, now, selected).await
    }


    pub(crate) async fn read_witness(
        &self, cas: &crate::graph::CasStore, now: u64, selected: crate::witness::Selection,
    ) -> Result<Response, Error> {
        crate::witness::read(&self.store, cas, self.principal, now, selected).await
    }

    pub async fn retain(
        &self,
        request: Request,
        cas: &crate::graph::CasStore,
        now: u64,
        granted_expiration: u64,
    ) -> Result<Response, Error> {
        match request {
            Request::Renew { root, lease } => {
                let found = self.store.renew_selected(self.principal, crate::graph::LeaseId(lease.0),
                    root, now, granted_expiration).await?;
                Ok(if found { Response::Retained } else { Response::MissingBase })
            }
            Request::Pin { root, name } => {
                if !crate::graph::retention::explicit_pin_name(&name) {
                    return Err(Error::Invalid("invalid explicit pin name"));
                }
                let found = self.store.pin_selected(self.principal, &name, root, cas, now).await?;
                Ok(if found { Response::Retained } else { Response::MissingBase })
            }
            Request::Unpin { name } => {
                if !crate::graph::retention::explicit_pin_name(&name) {
                    return Err(Error::Invalid("invalid explicit pin name"));
                }
                self.store.unpin(self.principal, &name).await?;
                Ok(Response::Retained)
            }
            Request::SetAutomaticPin { slot, previous, root } => {
                use crate::graph::retention::PinUpdate;
                Ok(match self.store.set_automatic_pin(self.principal, &slot, previous, root, cas, now).await? {
                    PinUpdate::Retained => Response::Retained,
                    PinUpdate::Missing => Response::MissingBase,
                    PinUpdate::Changed(current) => Response::PinChanged { current: current.map(SnapshotId::wire) },
                })
            }
            Request::ListPins => Ok(Response::Pins(self.store.pins(self.principal)?.into_iter()
                .map(|(name, root)| (name, root.wire())).collect())),
            _ => Err(Error::Invalid("retention handler cannot perform a compilation command")),
        }
    }

    pub async fn compile(
        &mut self,
        scope: PreparationScope,
        request: Request,
    ) -> Result<Response, Error> {
        let grants = [scope.source, scope.prepared, scope.derive_inputs, scope.result];
        let distinct: BTreeSet<_> = grants.iter().map(|grant| grant.lease.0).collect();
        if distinct.len() != grants.len() || grants.iter().any(|grant|
            grant.principal != self.principal || grant.expires_unix_millis <= scope.now_unix_millis)
        {
            return Err(Error::Invalid("session requires distinct active leases of the authenticated workspace"));
        }
        match request {
            Request::PublishSyntax { base, revision, lowered } => {
                let previous = if let Some(base) = base {
                    let Some((_, selected)) = self.store.read_authorized(
                        base, self.principal, scope.now_unix_millis,
                    ).await? else { return Ok(Response::MissingBase); };
                    Some(selected)
                } else {
                    None
                };
                let source = crate::source_revision::SourcePublication::prepare(
                    previous.as_ref(), &revision, &lowered, scope.schema, [], [],
                )?;
                drop(previous);
                let snapshot = source.publish_for_session(&self.store, scope.result).await?;
                Ok(Response::Published {
                    snapshot: snapshot.wire(), lease: wire_lease(scope.result),
                    projection: Projection::Parse, outcome: Outcome::Accepted,
                    diagnostics: Vec::new(), artifacts: Vec::new(), witness: None,
                })
            }
            Request::Prepare { base, revision, lowered, projection } => {
                if self.has_preparation() {
                    return Err(Error::Invalid("prior preparation has not been consumed"));
                }
                if projection == Projection::Parse {
                    return Err(Error::Invalid("Parse has no typed Prepare phase"));
                }
                let request = PreparationRequest { base, revision, deltas: lowered, projection };
                let inputs = match self.producers.configuration(&request) {
                    Ok(inputs) => inputs,
                    Err(Error::ObservationChanged) => return Ok(Response::ObservationChanged),
                    Err(error) => return Err(error),
                };
                let source_lease = wire_lease(scope.source);
                let prepared_lease = wire_lease(scope.prepared);
                let now = scope.now_unix_millis;
                match prepare_revision(&self.store, scope, request, inputs, |catalog| self.producers.route(catalog)).await {
                    Ok(PreparationResponse::ReconcileBase) => Ok(Response::MissingBase),
                    Ok(PreparationResponse::Rejected { source_snapshot, diagnostics, .. }) => {
                        Ok(Response::PreparationRejected { source_snapshot: source_snapshot.wire(), lease: source_lease, diagnostics })
                    }
                    Ok(PreparationResponse::ComptimePending { draft, planning, occurrence_context, .. }) => {
                        let draft = std::sync::Arc::new(ComptimeDraft { snapshot: draft, planning, occurrence_context });
                        let scope = DraftReadScope { principal: self.principal, now, previous: base };
                        let selected = self.producers.select_draft_comptime(
                            self.store.clone(), draft.clone(), scope,
                        ).await?;
                        self.start_watches(PreparationStage::Draft(draft), selected, base, now, prepared_lease, projection).await
                    }
                    Ok(PreparationResponse::Prepared(prepared)) => {
                        let selected = self.producers.select_comptime(&self.store, &prepared)?;
                        self.start_watches(PreparationStage::Ready(prepared), selected, base, now, prepared_lease, projection).await
                    }
                    Err(crate::prepare::PrepareError::Graph(Error::ObservationChanged)) => Ok(Response::ObservationChanged),
                    Err(crate::prepare::PrepareError::Graph(error)) => Err(error),
                    Err(crate::prepare::PrepareError::User(_) | crate::prepare::PrepareError::Draft { .. }) => {
                        Err(Error::Invalid("Prepare rejection lacked its committed source root"))
                    }
                }
            }
            Request::ReportComptimeWatches { batch } => {
                let Some(mut pending) = self.pending_watches.take() else {
                    return Ok(Response::MissingPreparation);
                };
                pending.challenge.admits(&batch)?;
                if self.store.read_authorized(batch.preparation, self.principal, scope.now_unix_millis).await?.is_none() {
                    return Ok(Response::MissingPreparation);
                }
                let admitted = match self.producers.admit_watches(
                    pending.selected.invocations.iter().map(|row| row.authored.as_ref()), batch.reports,
                ) {
                    Ok(ready) => ready,
                    Err(Error::ObservationChanged) => return Ok(Response::ObservationChanged),
                    Err(error) => return Err(error),
                };
                for row in &mut pending.selected.invocations {
                    let evidence = admitted.get(&row.inputs.declaration())
                        .ok_or(Error::Invalid("verified watch reports lost a selected declaration"))?;
                    if row.inputs.watch_rules != evidence.rules {
                        return Ok(Response::ObservationChanged);
                    }
                    row.inputs.apply_watches(evidence);
                }
                pending.selected.evidence.extend(admitted.into_values().flat_map(|row| row.nodes));
                self.begin_evaluation(pending.prepared, pending.selected, pending.prior,
                    scope.now_unix_millis, pending.lease, pending.projection).await
            }
            Request::Derive { preparation, comptime, projection } => {
                if projection == Projection::Parse {
                    return Err(Error::Invalid("Parse does not consume Comptime or a typed Prepare"));
                }
                let Some(pending) = self.pending.take() else { return Ok(Response::MissingPreparation); };
                if pending.prepared.snapshot().wire() != preparation || pending.projection != projection {
                    self.pending = Some(pending);
                    return Err(Error::Invalid("derivation does not name the selected preparation"));
                }
                let prepared_snapshot = {
                    let Some((_, authorized)) = self.store.read_authorized(
                        preparation, self.principal, scope.now_unix_millis,
                    ).await? else { return Ok(Response::MissingPreparation); };
                    authorized.selected_snapshot()?
                };
                let settled: BTreeSet<_> = if matches!(&pending.prepared, PreparationStage::Draft(_)) {
                    pending.invocations.iter().map(|row| (row.fragment, row.inputs.specialize)).collect()
                } else { BTreeSet::new() };
                let (root, mut nodes) = accept_with_source(preparation, pending.invocations, comptime, &pending.sources,
                    |requested, value| {
                        let slot = *pending.result_schema_slots.get(&requested.inputs.result_schema)
                            .ok_or(Error::Invalid("compile-time result has no staged schema"))?;
                        let schema = &pending.evidence[slot];
                        match &pending.prepared {
                            PreparationStage::Ready(prepared) =>
                                self.producers.validate_comptime(&self.store, prepared, requested, schema, value),
                            PreparationStage::Draft(draft) =>
                                self.producers.validate_draft_comptime(&self.store, draft, requested, schema, value),
                        }
                    })?;
                let root_id = root.id()?;
                nodes.push(root);
                nodes.extend(pending.evidence);
                let (prepared, prepared_snapshot, nodes) = match pending.prepared {
                    PreparationStage::Ready(prepared) => (prepared, prepared_snapshot, nodes),
                    PreparationStage::Draft(draft) => {
                        if !prepared_snapshot.roots.contains_key(&RootKind::ComptimeDraft)
                            || prepared_snapshot.roots.contains_key(&RootKind::Comptime)
                        {
                            return Err(Error::Invalid("compiler draft was already finalized or evaluated"));
                        }
                        let mut draft_with_values = prepared_snapshot.clone();
                        draft_with_values.roots.insert(RootKind::Comptime, root_id);
                        let batch = self.store.publish_comptime_draft_results(
                            draft.snapshot, scope.now_unix_millis, &draft_with_values, nodes, scope.source,
                        ).await?;
                        let draft_id = draft.snapshot;
                        let occurrence = draft.occurrence_context;
                        let read_scope = DraftReadScope { principal: self.principal, now: scope.now_unix_millis,
                            previous: pending.prior };
                        let prepared = match self.producers.finish_draft(
                            self.store.clone(), draft, batch, scope.prepared, read_scope,
                        ).await? {
                            DraftProgress::Final(prepared) => prepared,
                            DraftProgress::Next { draft, reached } => {
                                let mut next = BTreeSet::new();
                                for row in &reached.invocations {
                                    next.insert((row.authored.node().id()?.wire(), row.inputs.specialize));
                                }
                                if draft.snapshot != draft_id || draft.occurrence_context != occurrence
                                    || !settled.is_subset(&next) || settled.len() == next.len()
                                {
                                    return Err(Error::Invalid("compile-time continuation must preserve earlier inputs and reach a new invocation"));
                                }
                                let until = pending.lease.expires_unix_millis.max(scope.prepared.expires_unix_millis);
                                if !self.store.renew_selected(self.principal, crate::graph::LeaseId(pending.lease.id.0),
                                    preparation, scope.now_unix_millis, until).await?
                                {
                                    return Ok(Response::MissingPreparation);
                                }
                                let lease = RootLease { expires_unix_millis: until, ..pending.lease };
                                return self.start_watches(PreparationStage::Draft(draft), reached, pending.prior,
                                    scope.now_unix_millis, lease, projection).await;
                            }
                        };
                        let Some((_, authorized)) = self.store.read_authorized(
                            prepared.snapshot.wire(), self.principal, scope.now_unix_millis,
                        ).await? else { return Err(Error::Invalid("completed draft was not retained")); };
                        if !authorized.matches_grant(scope.prepared, scope.now_unix_millis)? {
                            return Err(Error::Invalid("completed draft lacks its granted preparation lease"));
                        }
                        let finalized = authorized.selected_snapshot()?;
                        let bound_comptime = authorized.component_async(RootKind::Preparation).await?
                            .and_then(|root| root.edge(EdgeKind::DerivedFrom, 3).map(|edge| edge.to));
                        if bound_comptime != Some(root_id) || finalized.event != prepared_snapshot.event || finalized.roots.contains_key(&RootKind::ComptimeDraft)
                            || !finalized.roots.contains_key(&RootKind::Preparation)
                            || finalized.roots.get(&RootKind::Comptime) != Some(&root_id)
                            || [RootKind::ProjectConfig, RootKind::ExecutableSource, RootKind::Annotations,
                                RootKind::Dependencies, RootKind::Provenance].into_iter()
                                .any(|role| finalized.roots.get(&role) != prepared_snapshot.roots.get(&role))
                        {
                            return Err(Error::Invalid("completed draft does not belong to its admitted facts and source"));
                        }
                        (prepared, finalized, Vec::new())
                    }
                };
                let metadata = match projection {
                    Projection::Check(coverage) => self.producers.observes_authored_source(&self.store, &prepared, coverage)?,
                    _ => false,
                };
                let ready = admit_projection(
                    &self.store, prepared_snapshot.clone(), scope.derive_inputs, projection,
                    self.producers.projection_version(projection), prepared.occurrence_context, root_id, nodes, metadata,
                ).await?;
                let result = match restore_projection(
                    &self.store, &ready, scope.result, scope.now_unix_millis,
                ).await? {
                    Some(RestoredProjection::Check(root, retained)) =>
                        ProjectionResult { root, outcome: retained.outcome,
                            diagnostics: retained.diagnostics, artifacts: Vec::new(), witness: Some(retained.witness.wire()) },
                    Some(RestoredProjection::Build(root, retained)) =>
                        ProjectionResult { root, outcome: retained.outcome, diagnostics: retained.diagnostics,
                            witness: None, artifacts: retained.artifacts.into_iter().map(|artifact| Artifact {
                                variant: artifact.variant, key: artifact.key, codegen: artifact.codegen,
                                partition: artifact.partition, build_ir: None,
                            }).collect() },
                    None => {
                        let job = ready.job.ok_or(Error::Invalid("derived projection lacks a scheduled job"))?;
                        let claim = JobClaim {
                            worker_event: scope.result.lease.0,
                            expires_unix_millis: scope.result.expires_unix_millis,
                        };
                        if !self.store.claim_job(job, claim, scope.now_unix_millis).await? {
                            return Ok(Response::Busy);
                        }
                        let attempt = DeriveAttempt { retention: scope.result, claim };
                        let result = self.producers.derive(&self.store, attempt, prepared, &ready).await;
                        match result {
                            Ok(value) => {
                                if self.store.abandon_job(job, claim).await? {
                                    return Err(Error::Invalid("producer returned without completing its own projection job"));
                                }
                                value
                            }
                            Err(error) => {
                                self.store.abandon_job(job, claim).await?;
                                return Err(error);
                            }
                        }
                    }
                };
                let Some((_, authorized)) = self.store.read_authorized(
                    result.root.wire(), self.principal, scope.now_unix_millis,
                ).await? else { return Err(Error::Invalid("producer returned no retained result root")); };
                if !authorized.matches_grant(scope.result, scope.now_unix_millis)? {
                    return Err(Error::Invalid("published projection has no exact session lease"));
                }
                let selected = authorized.selected_snapshot()?;
                if selected.event != prepared_snapshot.event
                    || selected.roots.get(&RootKind::Comptime) != Some(&root_id)
                    || [RootKind::ProjectConfig, RootKind::ExecutableSource, RootKind::Annotations,
                        RootKind::Dependencies, RootKind::Preparation, RootKind::Provenance].into_iter()
                        .any(|role| selected.roots.get(&role) != prepared_snapshot.roots.get(&role))
                {
                    return Err(Error::Invalid("producer output does not belong to this derivation"));
                }
                match projection {
                    Projection::Parse => unreachable!("Parse is not a derived projection"),
                    Projection::Build => {
                        let Some(component) = authorized.component_async(RootKind::Build).await? else {
                            return Err(Error::Invalid("producer did not publish Build"));
                        };
                        let (_, record): (Producer, BuildRecord) = serde_json::from_slice(component.data())?;
                        if result.witness.is_some() || record.outcome != result.outcome || record.diagnostics != result.diagnostics
                            || record.artifacts.len() != result.artifacts.len()
                            || record.artifacts.iter().zip(&result.artifacts).any(|(stored, reply)|
                                stored.variant != reply.variant || stored.partition != reply.partition
                                || stored.key != reply.key || stored.codegen != reply.codegen
                                || reply.build_ir.is_some())
                        {
                            return Err(Error::Invalid("Build reply does not match retained artifact descriptors"));
                        }
                    }
                    Projection::Check(_) => {
                        let Some(component) = authorized.component_async(RootKind::Check).await? else {
                            return Err(Error::Invalid("producer did not publish Check"));
                        };
                        let (_, record): (Producer, CheckRecord) = serde_json::from_slice(component.data())?;
                        if !result.artifacts.is_empty() || result.witness != Some(record.witness.wire())
                            || record.outcome != result.outcome
                            || record.diagnostics != result.diagnostics
                        {
                            return Err(Error::Invalid("Check reply does not match the retained answer"));
                        }
                    }
                }
                if let Some(job) = ready.job {
                    let role = if projection == Projection::Build { RootKind::Build } else { RootKind::Check };
                    let status = self.store.job_status(job)?;
                    if !matches!(status, Some(JobStatus::Complete(result)) if selected.roots.get(&role) == Some(&result)) {
                        return Err(Error::Invalid("producer did not complete the selected graph job"));
                    }
                }
                Ok(Response::Published {
                    snapshot: result.root.wire(),
                    lease: wire_lease(scope.result),
                    projection,
                    outcome: result.outcome,
                    diagnostics: result.diagnostics,
                    artifacts: result.artifacts,
                    witness: result.witness,
                })
            }
            _ => Err(Error::Invalid("retention requires the host's authenticated retention dispatcher")),
        }
    }
    async fn start_watches(
        &mut self, prepared: PreparationStage, selected: SelectedComptime,
        prior: Option<wosy_protocol::Identity>, now: u64, lease: RootLease, projection: Projection,
    ) -> Result<Response, Error> {
        if selected.invocations.is_empty() {
            return self.begin_evaluation(prepared, selected, prior, now, lease, projection).await;
        }
        let challenge = wosy_protocol::comptime_key::WatchChallenge {
            preparation: prepared.snapshot().wire(),
            declarations: selected.invocations.iter().map(|row| row.inputs.declaration())
                .collect::<BTreeSet<_>>().into_iter().collect(),
        };
        challenge.validate()?;
        self.pending_watches = Some(PendingWatches {
            prepared, selected, prior, challenge: challenge.clone(), lease, projection,
        });
        Ok(Response::ComptimeWatchesNeeded { challenge, lease })
    }

    async fn begin_evaluation(
        &mut self, prepared: PreparationStage, selected: SelectedComptime,
        base: Option<wosy_protocol::Identity>, now: u64, lease: RootLease, projection: Projection,
    ) -> Result<Response, Error> {
        let store = &self.store;
        let workspace = self.principal;
        let (expected, missing, evidence) = selected.schedule_with(async |expected| {
            if expected.is_empty() { return Ok(()); }
            if let PreparationStage::Draft(draft) = &prepared {
                if let Some(resumed) = store.read_comptime_draft_results(draft.snapshot, workspace, now).await? {
                    bind_retained_values(&resumed, expected).await?;
                }
            }
            // Open one retention read at a time. A pending graph writer
            // should not deadlock a second read, and an old base can still
            // provide results not present in the resumed candidate.
            if expected.iter().any(|invocation| invocation.retained.is_none()) {
                if let Some(previous) = base {
                    if let Some((_, authorized)) = store.read_authorized(previous, workspace, now).await? {
                        bind_retained_values(&authorized, expected).await?;
                    }
                }
            }
            Ok(())
        }).await?;
        let sources: BTreeMap<_, _> = evidence.iter()
            .filter(|node| node.kind() == crate::graph::NodeKind::ComptimeSource)
            .map(|node| node.id().map(|id| (id.wire().0, id))).collect::<Result<_, _>>()?;
        if expected.iter().any(|row| !sources.contains_key(&row.fragment.0)) {
            return Err(Error::Invalid("comptime invocation lacks a selected authored source node"));
        }
        let result_schema_slots: BTreeMap<_, _> = evidence.iter().enumerate()
            .filter(|(_, node)| node.kind() == crate::graph::NodeKind::ComptimeResultSchema)
            .map(|(slot, node)| node.id().map(|id| (id, slot))).collect::<Result<_, _>>()?;
        if expected.iter().any(|row| !result_schema_slots.contains_key(&row.inputs.result_schema)) {
            return Err(Error::Invalid("compile-time invocation has no staged compiler result schema"));
        }
        let preparation = prepared.snapshot().wire();
        self.pending = Some(Pending { prepared, invocations: expected, evidence, result_schema_slots,
            prior: base, lease, sources, projection });
        Ok(Response::Prepared { preparation, lease, fragments: missing })
    }

}

fn wire_lease(grant: LeaseGrant) -> RootLease {
    RootLease { id: wosy_protocol::Identity(grant.lease.0), expires_unix_millis: grant.expires_unix_millis }
}
