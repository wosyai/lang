//! Locally embedded typed Check coordination. This module neither starts
//! an external executable nor exposes a protocol command or effect writer.
use super::{
    base_declarations::Flights, storage_worker::{QueryCancellation, QueryPhases, QueryWorker},
    MainFlowInputPreparation, MainFlowInputRefusal, MainFlowSourceInput, Result, SourceStorageWorker,
};
use std::{collections::HashMap, sync::{Arc, Mutex}};
use wosy_protocol::NodeId;

/// The trusted in-process embedding supplies identities of its exact checker
/// image, semantic policy, and owned result schema. These must describe the
/// immutable evaluator captured by the coordinator, not a client declaration.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MainFlowSemanticEpoch {
    pub checker_image: NodeId,
    pub semantic_policy: NodeId,
    pub result_schema: NodeId,
}

pub enum MainFlowEvaluation<T> {
    /// The checker has discharged the query. This may hold negative
    /// diagnostics just as it may hold a successful result.
    Complete(T),
    /// Evidence and resumable state, not a completed verdict.
    Partial(T),
    /// Reported evidence without a verdict or a continuation. Never memoized.
    Unsupported(T),
    /// This embedding cannot evaluate the selected semantic input.
    Unavailable,
}

/// Select how far the producer's state may be carried to another input.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MainFlowPartialProofContext {
    /// Suspended frames with authored locations are specific to this input.
    /// For the exact call cursor, the compiler captures after preparing and
    /// pushing the child and recording the authored Call, before advancing
    /// the child. The same compiler restores the pending witness, active
    /// frame stack, incoming places/domains and child program counter only
    /// after validating that exact typed call edge. The daemon does not
    /// reconstruct any of these from source offsets or diagnostic output.
    ExactRevision(NodeId),
    /// The producer can revalidate and relocate against equivalent support.
    Relocatable(NodeId),
}

/// Implemented by a trusted compiler embedding, not by the client or the
/// transport. It owns the semantic parser, exact authority check and owned
/// diagnostic/witness layout. No result values are converted by the daemon.
pub trait EmbeddedMainFlowChecker: Send + Sync + 'static {
    type Report: Send + Sync + 'static;

    /// A cheap, nonblocking and non-reentrant observation from this compiler
    /// instance. An embedding must never advertise an old identity for changed semantics or an old
    /// result schema for a new report. If the instance retires its epoch,
    /// an existing coordinator stops rather than updating its cache key.
    fn semantic_epoch(&self) -> MainFlowSemanticEpoch;

    /// Opt in to verified local graphs. This capability is fixed for the
    /// lifetime of the coordinator, like the embedded semantic epoch.
    fn accepts_local_graphs(&self) -> bool { false }

    /// Versioned proof context for an annotation-independent continuation.
    /// Opting in promises that the payload contains no stale authored
    /// positions and can be decoded relative to the newly selected input.
    /// A producer whose checkpoint still contains authored coordinates or
    /// suspended call frames must bind the exact selected input and revision
    /// in this proof context, and revalidate the typed call edge, callable
    /// identity and the active parent/child frames on decode. Only the
    /// compiler owns these identities; the daemon cannot infer them from a
    /// module shape, a returned diagnostic, or an available byte payload.
    fn partial_proof_context(&self, _input: &MainFlowSourceInput) -> Option<MainFlowPartialProofContext> { None }

    /// A separately linked compiler may apply opaque exact state and return a
    /// finished report plus a checkpoint from a real earlier phase. It owns
    /// validation and consumption; the daemon never decodes those bytes.
    fn accepts_opaque_exact_checkpoint(&self) -> bool { false }

    fn evaluate_with_opaque_checkpoint(
        &self, _input: &MainFlowSourceInput, _previous: Option<&[u8]>,
    ) -> Result<(MainFlowEvaluation<Self::Report>, bool, Option<Vec<u8>>)> {
        Err("this Check provider does not own opaque continuations".into())
    }

    fn encode_partial(&self, _report: &Self::Report) -> Result<Option<Vec<u8>>> { Ok(None) }

    fn decode_partial(&self, _input: &MainFlowSourceInput, _bytes: &[u8]) -> Result<Option<Self::Report>> {
        Ok(None)
    }

    /// Each entry selects a canonical module ordinal in the current input
    /// and a provider-owned versioned proof context. Only states whose entire
    /// derivation is contained by that module's outward closure may be stored
    /// this way; the context must bind all incoming assumptions/entry states.
    /// Ordinals are current-input handles, never persistent identities.
    fn partial_module_proofs(&self, _input: &MainFlowSourceInput) -> Vec<(usize, NodeId)> { Vec::new() }

    /// Return indices actually validated and applied by this evaluation.
    /// Merely offering checkpoint bytes is not evidence of reuse.
    fn evaluate_with_module_partials(
        &self, input: &MainFlowSourceInput, previous: Option<&Self::Report>,
        _modules: &[Option<Vec<u8>>],
    ) -> Result<(MainFlowEvaluation<Self::Report>, Vec<usize>)> {
        Ok((self.evaluate(input, previous)?, Vec::new()))
    }

    /// Return a receipt for the exact previous state this invocation used.
    /// Supplying state, including successful decoding, does not consume it.
    fn evaluate_with_receipt(
        &self, input: &MainFlowSourceInput, previous: Option<&Self::Report>,
        modules: &[Option<Vec<u8>>],
    ) -> Result<(MainFlowEvaluation<Self::Report>, bool, Vec<usize>)> {
        let (result, used_modules) = self.evaluate_with_module_partials(input, previous, modules)?;
        Ok((result, false, used_modules))
    }

    /// The indices address this call's partial_module_proofs roster, not the
    /// input's module array. The whole batch commits or none of it does.
    fn encode_module_partials(&self, _report: &Self::Report) -> Result<Vec<(usize, Vec<u8>)>> {
        Ok(Vec::new())
    }

    fn evaluate(
        &self, input: &MainFlowSourceInput, previous: Option<&Self::Report>,
    ) -> Result<MainFlowEvaluation<Self::Report>>;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MainFlowCheckOrigin {
    Derived,
    /// The evaluator returned a result but did not confirm any offered state.
    Unconsumed,
    Resumed,
    Reused,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MainFlowCheckCompletion {
    Complete,
    Partial,
    Unsupported,
}

pub enum MainFlowCheck<T> {
    Evaluated(RootedMainFlowCheck<T>),
    /// Authored explanatory evidence, neither a verdict nor resumable progress.
    Unsupported(RootedMainFlowCheck<T>),
    Unavailable,
    Refused(MainFlowInputRefusal),
}

/// A result rooted in immutable inputs. A client-side generation must
/// still be observed immediately before delivery. No file intent has run.
pub struct RootedMainFlowCheck<T> {
    input: NodeId,
    root: NodeId,
    epoch: MainFlowSemanticEpoch,
    origin: MainFlowCheckOrigin,
    completion: MainFlowCheckCompletion,
    report: Arc<T>,
}

impl<T> RootedMainFlowCheck<T> {
    pub fn input(&self) -> NodeId { self.input }
    pub fn root(&self) -> NodeId { self.root }
    pub fn epoch(&self) -> MainFlowSemanticEpoch { self.epoch }
    pub fn origin(&self) -> MainFlowCheckOrigin { self.origin }
    pub fn completion(&self) -> MainFlowCheckCompletion { self.completion }
    pub fn report(&self) -> &T { &self.report }
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct QueryIdentity {
    input: NodeId,
    epoch: MainFlowSemanticEpoch,
}

struct Saved<T> {
    completion: MainFlowCheckCompletion,
    report: Arc<T>,
}

struct Registry<T> {
    retired: bool,
    saved: HashMap<QueryIdentity, Saved<T>>,
    retained_inputs: Option<Vec<NodeId>>,
}

enum Lookup<T> {
    Deliver(RootedMainFlowCheck<T>),
    Evaluate(Option<Arc<T>>),
}

/// One real storage coordinator and one immutable trusted checker instance.
/// Results are retained in memory per exact input/epoch for the lifetime of
/// this embedding, not advertised as persistent Check roots. A new epoch
/// must construct a new coordinator, including when only the result ABI changes.
pub struct MainFlowCheckCoordinator<C: EmbeddedMainFlowChecker> {
    storage: Arc<SourceStorageWorker>,
    checker: C,
    epoch: MainFlowSemanticEpoch,
    local_graphs: bool,
    flights: Flights<QueryIdentity>,
    registry: Mutex<Registry<C::Report>>,
}

impl<C: EmbeddedMainFlowChecker> MainFlowCheckCoordinator<C> {
    /// Not a mechanism for discovering or certifying a checker. A caller
    /// unable to supply a trusted compatible embedding must leave Check off.
    #[doc(hidden)]
    pub fn new(storage: Arc<SourceStorageWorker>, checker: C) -> Self {
        let epoch = checker.semantic_epoch();
        let local_graphs = checker.accepts_local_graphs();
        Self { storage, checker, epoch, local_graphs, flights: Flights::default(),
            registry: Mutex::new(Registry { retired: false, saved: HashMap::new(), retained_inputs:None }) }
    }

    /// Admit a client-staged source to the exact store backing this checker.
    /// This publishes only source nodes, not a Check verdict or its effects.
    pub async fn publish_check_source(
        &self, root: NodeId, delta: &wosy_protocol::Delta,
    ) -> Result<()> {
        self.storage.retained_store().publish(root, delta).await?;
        Ok(())
    }

    /// Admit only source records for the exact pending Check cut. This
    /// neither chooses a checker nor admits a diagnostic or Check result.
    pub async fn publish_check_source_delta(
        &self, binding: wosy_protocol::BaseCstProposalBinding, proposal: wosy_protocol::BaseCstProposal,
        limits: crate::BaseCstAdmissionLimits, deadline: std::time::Instant,
    ) -> Result<wosy_protocol::SourceDeltaPublication> {
        self.storage.publish_check_base_source_until(binding, proposal, limits, deadline).await
    }

    pub fn epoch(&self) -> MainFlowSemanticEpoch { self.epoch }

    // When both guards are needed, the per-input flight precedes this
    // registry. Code under the registry lock must not acquire a flight, wait
    // for a task, or evaluate a checker. A staged historical publication
    // may choose its first transaction poll; no wait occurs under either lock. The one checker callback here
    // is the cheap, non-reentrant semantic identity observation.
    // Cache lookup/commit and its resulting direct-delivery decision are
    // linearized against retirement under this same mutex.
    fn with_current<R>(
        &self, epoch: MainFlowSemanticEpoch,
        apply: impl FnOnce(&mut Registry<C::Report>) -> R,
    ) -> Option<R> {
        if epoch != self.epoch { return None; }
        let mut registry = self.registry.lock().expect("MainFlow Check result registry");
        if registry.retired { return None; }
        if self.checker.semantic_epoch() != epoch {
            registry.retired = true;
            let old = std::mem::take(&mut registry.saved);
            drop(registry);
            drop(old);
            return None;
        }
        Some(apply(&mut registry))
    }

    /// A retired embedding cannot newly deliver even an already-rooted report.
    #[doc(hidden)]
    pub fn accepts_epoch(&self, epoch: MainFlowSemanticEpoch) -> bool {
        self.with_current(epoch, |_| ()).is_some()
    }

    /// A dedicated, sequential host can tie report retention to its live
    /// client generations. This does not refuse analysis for other inputs;
    /// they can finish, but cannot repopulate the cache after retirement.
    /// Source graph retention is separate from this report registry.
    #[doc(hidden)]
    pub fn retain_check_reports_for(&self, inputs:Vec<NodeId>){
        let evicted=self.with_current(self.epoch,|registry|{
            let mut old=std::mem::take(&mut registry.saved);
            for input in &inputs{
                let key=QueryIdentity{input:*input,epoch:self.epoch};
                if let Some(report)=old.remove(&key){registry.saved.insert(key,report);}
            }
            registry.retained_inputs=Some(inputs);
            old
        });
        drop(evicted);
    }

    /// Prepare from the same storage worker that will own the Check query.
    /// The client supplies only a previously acknowledged selection; this
    /// operation does not acknowledge a generation or install a backend.
    pub async fn prepare_input(
        &self, selection: wosy_protocol::BuildSourceSelection, profile: String,
        prior: Option<Arc<MainFlowSourceInput>>, deadline: std::time::Instant,
    ) -> Result<MainFlowInputPreparation> {
        let slot = self.storage.try_slot()?;
        let local_graphs = self.local_graphs;
        let (_observer, cancellation) = QueryCancellation::observe_before(Some(deadline));
        self.storage.spawn_reserved_query(slot, Some(cancellation), move |worker| async move {
            worker.phase(None, move |store| {
                store.prepare_main_flow_source(&selection, &profile, prior.as_ref(), local_graphs)
            }).await
        }).await?
    }

    #[doc(hidden)]
    pub async fn check(
        self: &Arc<Self>, input: Arc<MainFlowSourceInput>, deadline: std::time::Instant,
    ) -> Result<MainFlowCheck<C::Report>> {
        if !self.accepts_epoch(self.epoch()) { return Ok(MainFlowCheck::Unavailable); }
        let own = Arc::clone(self);
        let slot = self.storage.try_slot()?;
        let (_observer, cancellation) = QueryCancellation::observe_before(Some(deadline));
        self.storage.spawn_reserved_query(slot, Some(cancellation), move |worker| async move {
            own.check_rooted(worker, input).await
        }).await?
    }

    /// Read a historical graph in this coordinator's owned store. Its
    /// checkout association and epoch still need the final client cut.
    #[cfg(target_os = "linux")]
    pub async fn read_semantic_snapshot(
        &self, root: wosy_protocol::SemanticSnapshotRoot,
    ) -> Result<Option<super::StoredSemanticSnapshot>> {
        let slot = self.storage.try_slot()?;
        self.storage.spawn_reserved(slot, move |store| {
            let record = store.read_semantic_snapshot(root)?;
            Ok(record.filter(|row| store.derivation_image() == Some(row.compiler_image)))
        }).await?
    }

    /// Linearize a staged local metadata commit with semantic retirement.
    /// The caller supplies only the final participating SQLite commit, not
    /// earlier capture, tool execution, transport or external effects.
    #[cfg(target_os = "linux")]
    pub fn finish_semantic_snapshot<T>(
        &self, epoch: MainFlowSemanticEpoch, commit: impl FnOnce() -> T,
    ) -> Option<T> {
        self.with_current(epoch, |_| commit())
    }

    /// Preserve a complete Check projection without requesting Build or IR.
    /// The caller still needs current client generation authority to consume
    /// the packet. A cache-miss may evaluate Check, but never a builder.
    pub async fn retain_independent_check(
        self: &Arc<Self>, selected: Arc<MainFlowSourceInput>, deadline: std::time::Instant,
    ) -> Result<Option<(NodeId, Arc<C::Report>, bool)>>
    where C::Report: serde::Serialize + serde::de::DeserializeOwned {
        use crate::semantic_snapshot::{CompleteCheck, IndependentCheckPlan};
        let source = selected.selection();
        let remaining = deadline.saturating_duration_since(std::time::Instant::now());
        let epoch = self.epoch;
        if remaining.is_zero() || !self.accepts_epoch(epoch) { return Ok(None); }
        let exact = source.clone();
        let slot = self.storage.try_slot()?;
        // Hold an authored source lease, not a diagnostic Build session.
        // The caller's cutoff also limits the lifetime of the retained query.
        let Some(lease) = self.storage.spawn_reserved(slot, move |store| {
            store.lease_check_source_until(exact, deadline)
        }).await?? else { return Ok(None); };
        let scope = wosy_protocol::SemanticSnapshotScope {
            authored: source.root, project: source.project.clone(), target: source.target.clone(),
            profile: selected.profile().into(),
        };
        let input = selected.identity();
        let grant = lease.grant();
        let open = self.storage.try_slot()?;
        let lookup = wosy_protocol::SemanticSnapshotScope {
            authored: scope.authored, project: scope.project.clone(),
            target: scope.target.clone(), profile: scope.profile.clone(),
        };
        let expected = Arc::clone(&selected);
        let local_graphs = self.local_graphs;
        let historical = self.storage.spawn_reserved(open, move |store| -> Result<_> {
            // A cached report must pass the same current authored/profile/
            // graph admission as a cold Check, not just match a stored key.
            match store.prepare_main_flow_source(expected.selection(), expected.profile(), Some(&expected), local_graphs)? {
                MainFlowInputPreparation::Ready(current) if Arc::ptr_eq(&current, &expected) => {
                    Ok(Some(store.find_independent_check::<C::Report>(grant, &lookup, epoch, input)?))
                }
                _ => Ok(None),
            }
        }).await??;
        let Some(historical) = historical else { return Ok(None); };
        if let Some((id, report)) = historical {
            return Ok(lease.finish_current(|| self.with_current(epoch, |_| {
                (std::time::Instant::now() < deadline).then(|| (id, Arc::new(report), true))
            })).flatten().flatten());
        }
        let MainFlowCheck::Evaluated(report) = self.check(selected, deadline).await?
            else { return Ok(None); };
        if report.completion() != MainFlowCheckCompletion::Complete || report.input() != input
            || report.root() != scope.authored || report.epoch() != epoch
        { return Ok(None); }
        let confirm = Arc::clone(&report.report);
        let encode = Arc::clone(&confirm);
        let slot = self.storage.try_slot()?;
        let prepared = self.storage.spawn_reserved(slot, move |store| {
            let bytes = serde_json::to_vec(encode.as_ref())?;
            store.stage_independent_check(grant, scope, CompleteCheck { epoch, input, bytes })
        }).await??;
        let Some(IndependentCheckPlan { id, mut tx, _source }) = prepared else { return Ok(None); };
        use std::{future::{Future, poll_fn}, task::Poll};
        let mut commit = std::pin::pin!(tx.commit());
        let mut started = false;
        let result = poll_fn(|cx| {
            if started { return commit.as_mut().poll(cx).map(Some); }
            if std::time::Instant::now() >= deadline { return Poll::Ready(None); }
            lease.finish_current(|| self.with_current(epoch, |_| {
                started = true;
                commit.as_mut().poll(cx).map(Some)
            }).unwrap_or(Poll::Ready(None))).unwrap_or(Poll::Ready(None))
        }).await;
        match result {
            Some(Ok(())) => Ok(lease.finish_current(|| self.with_current(epoch, |_| {
                (std::time::Instant::now() < deadline).then_some((id, confirm, false))
            })).flatten().flatten()),
            Some(Err(surrealkv::Error::TransactionWriteConflict)) | None => Ok(None),
            Some(Err(error)) => Err(error.into()),
        }
    }

    /// Complete independently-rooted Build and Check on the same held
    /// source; their order does not authorize or replace the other query.
    /// This is only the currently supported common comptime-free artifact,
    /// and records history, not the calling client's current generation.
    #[cfg(target_os = "linux")]
    pub async fn persist_common_semantic_snapshot(
        self: &Arc<Self>,
        selection: wosy_protocol::BuildSourceSelection,
        profile: String,
        limits: super::BaseCstAdmissionLimits,
        output_bytes: usize,
        build_first: bool,
        deadline: std::time::Instant,
    ) -> Result<Option<wosy_protocol::SemanticSnapshotRoot>>
    where C::Report: serde::Serialize {
        self.persist_semantic_with_input(selection, profile, None, limits, output_bytes, build_first, deadline).await
    }

    /// Reuse a previously verified authored packet only if selection,
    /// profile, grammar and store still select its exact contents.
    #[cfg(target_os = "linux")]
    #[doc(hidden)]
    pub async fn persist_semantic_with_input(
        self: &Arc<Self>, selection: wosy_protocol::BuildSourceSelection, profile: String,
        prior: Option<Arc<MainFlowSourceInput>>, limits: super::BaseCstAdmissionLimits,
        output_bytes: usize, build_first: bool, deadline: std::time::Instant,
    ) -> Result<Option<wosy_protocol::SemanticSnapshotRoot>>
    where C::Report: serde::Serialize {
        use std::{future::{Future, poll_fn}, task::Poll};
        use crate::semantic_snapshot::{CompleteCheck, SnapshotPlan};
        let duration = deadline.saturating_duration_since(std::time::Instant::now());
        if duration.is_zero() { return Ok(None); }
        let Some(session) = self.storage.open_build_diagnostics(selection.clone(), duration).await?
            else { return Ok(None); };
        let basis = self.prepare_input(selection.clone(), profile.clone(), prior, deadline).await?;
        let MainFlowInputPreparation::Ready(basis) = basis else { return Ok(None); };
        if basis.selection() != &selection || basis.profile() != profile {
            return Err("selected check input differs from staged Build source/profile".into());
        }
        let scope = wosy_protocol::SemanticSnapshotScope {
            authored: selection.root, project: selection.project.clone(),
            target: selection.target.clone(), profile: profile.clone(),
        };
        let current_epoch = self.epoch;
        // Restart and A→B→A may reuse a fully revalidated historical IR and
        // Check graph, not a source hash or a binary builder result.
        let historical = {
            let slot = self.storage.try_slot()?;
            let lookup = wosy_protocol::SemanticSnapshotScope {
                authored: scope.authored, project: scope.project.clone(), target: scope.target.clone(),
                profile: scope.profile.clone(),
            };
            let input = basis.identity();
            self.storage.spawn_reserved(slot, move |store| {
                store.lookup_semantic_snapshot(&lookup, current_epoch, input)
            }).await??
        };
        if let Some(record) = historical {
            if std::time::Instant::now() >= deadline { return Ok(None); }
            return Ok(session.with_live(|| self.with_current(current_epoch, |_| record.root)).flatten());
        }
        let run_check = async {
            Ok::<_, super::Error>(match self.check(Arc::clone(&basis), deadline).await? {
                MainFlowCheck::Evaluated(item) if item.completion() == MainFlowCheckCompletion::Complete => Some(item),
                _ => None,
            })
        };
        let run_build = async {
            Ok::<_, super::Error>(match session.project_ordinary_llvm(profile.clone(), limits, output_bytes).await? {
                super::RootedLlvmProjection::Emitted(item) => Some(item),
                _ => None,
            })
        };
        let (build, check) = if build_first {
            let build = run_build.await?;
            let check = run_check.await?;
            (build, check)
        } else {
            let check = run_check.await?;
            let build = run_build.await?;
            (build, check)
        };
        let (Some(build), Some(check)) = (build, check) else { return Ok(None); };
        if check.root() != selection.root || check.input() != basis.identity() || check.epoch() != self.epoch {
            return Err("complete Check does not belong to the semantic snapshot's exact selected input".into());
        }
        let epoch = check.epoch();
        let checked = CompleteCheck { epoch, input: check.input(), bytes: serde_json::to_vec(check.report())? };
        let Some(SnapshotPlan { root, mut tx, _source }) =
            session.stage_semantic_snapshot(scope, build, checked).await? else { return Ok(None); };
        let mut commit = std::pin::pin!(tx.commit());
        let mut started = false;
        // Only the first poll chooses authority. Keep the protected source
        // view alive without either mutex across subsequent async waits.
        let result = poll_fn(|context| {
            if started { return commit.as_mut().poll(context).map(Some); }
            if std::time::Instant::now() >= deadline { return Poll::Ready(None); }
            session.with_live(|| {
                self.with_current(epoch, |_| {
                    started = true;
                    commit.as_mut().poll(context).map(Some)
                }).unwrap_or(Poll::Ready(None))
            }).unwrap_or(Poll::Ready(None))
        }).await;
        match result {
            Some(Ok(())) => Ok(Some(root)),
            Some(Err(surrealkv::Error::TransactionWriteConflict)) =>
                Ok(self.storage.retained_store().read_semantic_snapshot(root)?.map(|record| record.root)),
            Some(Err(error)) => Err(error.into()),
            None => Ok(None),
        }
    }

    async fn check_rooted(self: Arc<Self>, worker: QueryWorker, input: Arc<MainFlowSourceInput>) -> Result<MainFlowCheck<C::Report>> {
        let root = input.selection().root;
        let basis = Arc::clone(&input);
        let local_graphs = self.local_graphs;
        // Take the actual source retention guard before observing the index;
        // the previously prepared packet itself cannot establish store ownership.
        let source = worker.phase(None, move |store| {
            let Some((tx, read)) = store.begin_source_read(root)? else {
                return Ok(Err(MainFlowInputRefusal::SourceUnavailable));
            };
            drop(tx);
            match store.prepare_main_flow_source(basis.selection(), basis.profile(), Some(&basis), local_graphs)? {
                MainFlowInputPreparation::Ready(current) if Arc::ptr_eq(&basis, &current) => Ok(Ok(read)),
                MainFlowInputPreparation::Ready(_) => Ok(Err(MainFlowInputRefusal::UnverifiedGrammar)),
                MainFlowInputPreparation::Refused(reason) => Ok(Err(reason)),
            }
        }).await?;
        let source = match source {
            Ok(source) => source,
            Err(reason) => return Ok(MainFlowCheck::Refused(reason)),
        };
        let phases = QueryPhases::new(&worker.store, Some(&worker), Some(&source));
        let key = QueryIdentity { input: input.identity(), epoch: self.epoch() };
        let gate = self.flights.acquire(key);
        let _guard = phases.lock(&gate).await?;
        phases.check_active()?;
        let rooted = |origin, completion, report| RootedMainFlowCheck {
            input: key.input, root, epoch: key.epoch, origin, completion, report,
        };
        let lookup = self.with_current(key.epoch, |registry| match registry.saved.get(&key) {
            Some(Saved { completion: MainFlowCheckCompletion::Complete, report }) =>
                Lookup::Deliver(rooted(MainFlowCheckOrigin::Reused, MainFlowCheckCompletion::Complete, Arc::clone(report))),
            Some(prior) => Lookup::Evaluate(Some(Arc::clone(&prior.report))),
            None => Lookup::Evaluate(None),
        });
        let previous = match lookup {
            Some(Lookup::Deliver(result)) => return Ok(MainFlowCheck::Evaluated(result)),
            Some(Lookup::Evaluate(previous)) => previous,
            None => return Ok(MainFlowCheck::Unavailable),
        };
        let owner = Arc::clone(&self);
        let selected = Arc::clone(&input);
        let (origin, evaluated, continuation) = phases.run(move |store| {
            if !owner.accepts_epoch(key.epoch) {
                return Ok((MainFlowCheckOrigin::Derived, MainFlowEvaluation::Unavailable, None));
            }
            use crate::semantic_snapshot::PartialSupport;
            let coarse = owner.checker.partial_proof_context(&selected)
                .map(|proof| PartialSupport::whole(&selected, key.epoch, proof)).transpose()?;
            let modules = owner.checker.partial_module_proofs(&selected).into_iter()
                .map(|(module, proof)| PartialSupport::module(&selected, key.epoch, proof, module))
                .collect::<Result<Vec<_>>>()?;
            // Read the entire persisted provider batch from the same
            // transaction. Otherwise a concurrent publisher could advance
            // module state between the coarse and per-module reads.
            let opaque = owner.checker.accepts_opaque_exact_checkpoint();
            if opaque && (!matches!(owner.checker.partial_proof_context(&selected),
                Some(MainFlowPartialProofContext::ExactRevision(_))) || !modules.is_empty())
            {
                return Err("opaque Check continuation requires exact whole-input support".into());
            }
            let read_coarse = (opaque || previous.is_none()) && coarse.is_some();
            let mut retained = if read_coarse || !modules.is_empty() {
                store.find_check_partials(&selected,
                    modules.iter().chain(coarse.iter().filter(|_| read_coarse)))?
            } else { Vec::new() };
            let coarse_checkpoint = if read_coarse { retained.pop().flatten() } else { None };
            let previous = if opaque { None } else {
                match (&coarse_checkpoint, previous) {
                    (Some(prior), None) => owner.checker.decode_partial(&selected, &prior.bytes)?.map(Arc::new),
                    (_, previous) => previous,
                }
            };
            let (inherited_modules, retained): (Vec<_>, Vec<_>) = retained.into_iter()
                .map(|state| match state {
                    Some(state) => (state.inherited, Some(state.bytes)),
                    None => (false, None),
                }).unzip();
            let (evaluated, consumed_previous, consumed, produced) = if opaque {
                let (result, consumed, checkpoint) = owner.checker.evaluate_with_opaque_checkpoint(
                    &selected, coarse_checkpoint.as_ref().map(|saved| saved.bytes.as_slice()))?;
                if checkpoint.as_ref().is_some_and(Vec::is_empty) {
                    return Err("provider returned an empty Check continuation".into());
                }
                if checkpoint.is_some() && !matches!(&result, MainFlowEvaluation::Partial(_) | MainFlowEvaluation::Complete(_)) {
                    return Err("provider returned Check continuation without an evaluation".into());
                }
                (result, consumed, Vec::new(), checkpoint)
            } else {
                let (result, previous, modules) =
                    owner.checker.evaluate_with_receipt(&selected, previous.as_deref(), &retained)?;
                (result, previous, modules, None)
            };
            let mut consumed_modules = vec![false; retained.len()];
            for index in consumed {
                let Some(used) = consumed_modules.get_mut(index).filter(|used| !**used
                    && retained.get(index).is_some_and(Option::is_some))
                    else { return Err("provider confirmed an invalid, missing or duplicate module partial".into()); };
                *used = true;
            }
            let offered_previous = if opaque { coarse_checkpoint.is_some() } else { previous.is_some() };
            if consumed_previous && !offered_previous {
                return Err("provider confirmed a missing previous Check continuation".into());
            }
            let origin = if consumed_previous || consumed_modules.contains(&true) {
                MainFlowCheckOrigin::Resumed
            } else if offered_previous || retained.iter().any(Option::is_some) {
                MainFlowCheckOrigin::Unconsumed
            } else {
                MainFlowCheckOrigin::Derived
            };
            let continuation = match &evaluated {
                MainFlowEvaluation::Partial(_) | MainFlowEvaluation::Complete(_) if owner.accepts_epoch(key.epoch) => {
                    let mut artifacts = Vec::new();
                    let partial_report = match &evaluated {
                        MainFlowEvaluation::Partial(report) => Some(report),
                        _ => None,
                    };
                    if let Some(coarse) = coarse {
                        let next = if opaque { produced } else {
                            match partial_report {
                                Some(report) => owner.checker.encode_partial(report)?,
                                None => None,
                            }
                        };
                        if let Some(bytes) = next {
                            artifacts.push((coarse, bytes, false));
                        } else if let Some(prior) = coarse_checkpoint.filter(|prior| prior.inherited && consumed_previous) {
                            artifacts.push((coarse, prior.bytes, true));
                        }
                    }
                    let mut modules = modules.into_iter().map(Some).collect::<Vec<_>>();
                    if let Some(report) = partial_report {
                        for (index, payload) in owner.checker.encode_module_partials(report)? {
                            let support = modules.get_mut(index).and_then(Option::take)
                                .ok_or("invalid or duplicate module continuation index")?;
                            artifacts.push((support, payload, false));
                        }
                    }
                    // A compatible checkpoint already used by this selected
                    // root should survive retirement of its original author.
                    // Never overwrite a more recent result in the new owner.
                    for (((support, inherited), bytes), consumed) in modules.into_iter().zip(inherited_modules).zip(retained).zip(consumed_modules) {
                        if let (Some(support), true, Some(bytes), true) = (support, inherited, bytes, consumed) {
                            artifacts.push((support, bytes, true));
                        }
                    }
                    store.stage_check_partials(&selected, artifacts)?
                }
                _ => None,
            };
            Ok((origin, evaluated, continuation))
        }).await?;
        if let Some(crate::semantic_snapshot::IndependentCheckPlan { mut tx, _source, .. }) = continuation {
            use std::{future::{Future, poll_fn}, task::Poll};
            let mut commit = std::pin::pin!(tx.commit());
            let mut started = false;
            let result = poll_fn(|cx| {
                if started { return commit.as_mut().poll(cx).map(Some); }
                if phases.check_active().is_err() { return Poll::Ready(None); }
                self.with_current(key.epoch, |_| {
                    started = true;
                    commit.as_mut().poll(cx).map(Some)
                }).unwrap_or(Poll::Ready(None))
            }).await;
            match result {
                Some(Ok(())) | Some(Err(surrealkv::Error::TransactionWriteConflict)) => (),
                Some(Err(error)) => return Err(error.into()),
                None => return Ok(MainFlowCheck::Unavailable),
            }
        }
        let (completion, report) = match evaluated {
            MainFlowEvaluation::Complete(report) => (MainFlowCheckCompletion::Complete, report),
            MainFlowEvaluation::Partial(report) => (MainFlowCheckCompletion::Partial, report),
            MainFlowEvaluation::Unsupported(report) => {
                let report = Arc::new(report);
                return Ok(match self.with_current(key.epoch, |_| rooted(
                    origin, MainFlowCheckCompletion::Unsupported, report,
                )) {
                    Some(result) => MainFlowCheck::Unsupported(result),
                    None => MainFlowCheck::Unavailable,
                });
            }
            // Keep any earlier partial facts so a later compatible request
            // can resume them; never return them as a new complete result.
            MainFlowEvaluation::Unavailable => {
                self.accepts_epoch(key.epoch);
                return Ok(MainFlowCheck::Unavailable);
            }
        };
        let report = Arc::new(report);
        let committed = self.with_current(key.epoch, |saved| {
            let previous = if saved.retained_inputs.as_ref().is_none_or(|inputs|inputs.contains(&key.input)){
                saved.saved.insert(key, Saved { completion, report: Arc::clone(&report) })
            }else{None};
            (rooted(origin, completion, report), previous)
        });
        // In particular, replacement of a partial report need not drop
        // its arbitrarily large owned evidence while the registry is locked.
        match committed {
            Some((result, old)) => { drop(old); Ok(MainFlowCheck::Evaluated(result)) }
            None => Ok(MainFlowCheck::Unavailable),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        num::NonZeroUsize,
        sync::{atomic::{AtomicU8, Ordering}, mpsc},
        time::{Duration, SystemTime, UNIX_EPOCH},
    };

    struct TestEpoch(Arc<AtomicU8>);
    impl EmbeddedMainFlowChecker for TestEpoch {
        type Report = Vec<u64>;
        fn semantic_epoch(&self) -> MainFlowSemanticEpoch {
            MainFlowSemanticEpoch {
                checker_image: NodeId([1; 32]),
                semantic_policy: NodeId([self.0.load(Ordering::SeqCst); 32]),
                result_schema: NodeId([3; 32]),
            }
        }
        fn evaluate(&self, _: &MainFlowSourceInput, _: Option<&Vec<u64>>) -> Result<MainFlowEvaluation<Vec<u64>>> {
            unreachable!("this control begins after evidence computation")
        }
    }

    #[test]
    fn admission_decision_and_registry_commit_exclude_retirement_between_them() {
        let stamp = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        let path = std::env::temp_dir().join(format!("wosy-main-flow-admission-{}-{stamp}", std::process::id()));
        let runtime = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
        runtime.block_on(async {
            let store = Arc::new(crate::SourceStore::open(&path, 8 << 20).unwrap());
            let one = NonZeroUsize::MIN;
            let storage = SourceStorageWorker::new(Arc::clone(&store), runtime.handle().clone(), one, one, one).unwrap();
            let revision = Arc::new(AtomicU8::new(2));
            let owner = Arc::new(MainFlowCheckCoordinator::new(Arc::new(storage), TestEpoch(Arc::clone(&revision))));
            let epoch = owner.epoch();
            let key = QueryIdentity { input: NodeId([4; 32]), epoch };
            let (entered, in_registry) = mpsc::channel();
            let (resume, held) = mpsc::channel();
            let flight = Arc::clone(&owner);
            let active = std::thread::spawn(move || flight.with_current(epoch, |saved| {
                entered.send(()).unwrap();
                held.recv().unwrap();
                saved.saved.insert(key, Saved { completion: MainFlowCheckCompletion::Complete, report: Arc::new(vec![37]) });
            }));
            in_registry.recv_timeout(Duration::from_secs(5)).unwrap();
            revision.store(5, Ordering::SeqCst);
            // Retirement on any other key cannot pass between this flight's
            // successful observation and its cache/delivery decision.
            assert!(matches!(owner.registry.try_lock(), Err(std::sync::TryLockError::WouldBlock)));
            resume.send(()).unwrap();
            assert_eq!(active.join().unwrap(), Some(()));
            assert!(!owner.accepts_epoch(epoch));
            assert!(owner.registry.lock().unwrap().saved.is_empty());
            revision.store(2, Ordering::SeqCst);
            assert!(owner.with_current(epoch, |_| ()).is_none());
            drop(owner);
            Arc::try_unwrap(store).ok().unwrap().close().await.unwrap();
        });
        std::fs::remove_dir_all(path).unwrap();
    }
}
