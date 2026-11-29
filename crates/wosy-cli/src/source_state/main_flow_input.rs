use super::{require_diagnostic_time, LiveCaptureRefusal, Result, SqliteSourceState};
use crate::source_state::AcknowledgedSourceGeneration;
use std::{sync::Arc, time::Duration};
use tokio::time::Instant;
use wosy_daemon::{MainFlowInputPreparation, MainFlowInputRefusal, MainFlowSourceInput, SourceStore};

pub enum SelectedMainFlowPreparation {
    Ready(SelectedMainFlowInput),
    NotAcknowledged,
    StaleSelection,
    WorkspaceChanged,
    ProfileNotSelected,
    Refused(MainFlowInputRefusal),
}

impl From<LiveCaptureRefusal> for SelectedMainFlowPreparation {
    fn from(value: LiveCaptureRefusal) -> Self {
        match value {
            LiveCaptureRefusal::NotAcknowledged => Self::NotAcknowledged,
            LiveCaptureRefusal::StaleSelection => Self::StaleSelection,
            LiveCaptureRefusal::WorkspaceChanged => Self::WorkspaceChanged,
            LiveCaptureRefusal::ProfileNotSelected => Self::ProfileNotSelected,
        }
    }
}

/// One observed delivery owner for immutable checker inputs. It is possible
/// to reuse the exact prepared bytes with a new owner after A→B→A. A report
/// from the original A must still fail its own delivery freshness check.
#[derive(Clone)]
pub struct SelectedMainFlowInput {
    source: AcknowledgedSourceGeneration,
    input: Arc<MainFlowSourceInput>,
    pub reused_input: bool,
    pub daemon_input_elapsed: Duration,
}

impl SelectedMainFlowInput {
    pub fn source(&self) -> &AcknowledgedSourceGeneration { &self.source }
    pub fn input(&self) -> &MainFlowSourceInput { &self.input }
    #[cfg(target_os="linux")]
    pub(crate) fn shared_input(&self) -> Arc<MainFlowSourceInput> { Arc::clone(&self.input) }

    /// A consumer must check again after doing independent checker work and
    /// before handing anything back. This is a freshness observation, not
    /// authority to write files or a lock against subsequent workspace edits.
    pub fn is_current_live(
        &self, client: &mut SqliteSourceState, deadline: Instant, max_authored_source_bytes: usize,
    ) -> Result<bool> {
        Ok(reobserve(client, &self.source, self.input.profile(), deadline, max_authored_source_bytes)?.is_none())
    }
}

fn reobserve(
    client: &mut SqliteSourceState, source: &AcknowledgedSourceGeneration, profile: &str,
    deadline: Instant, max_authored_source_bytes: usize,
) -> Result<Option<LiveCaptureRefusal>> {
    if !source.is_current(client)? { return Ok(Some(LiveCaptureRefusal::StaleSelection)); }
    let current = client.capture_live(&source.selection().target, profile, deadline, max_authored_source_bytes, false)?;
    match current {
        Ok(current) if current.captured.selection() == source.selection()
            && current.captured.source.generation() == source.generation() => Ok(None),
        Ok(_) => Ok(Some(LiveCaptureRefusal::StaleSelection)),
        Err(reason) => Ok(Some(reason)),
    }
}

impl SqliteSourceState {
    /// Local adapter only. No command, socket, result key, effect publication
    /// or cache of checker outcomes is introduced by this source handoff.
    #[doc(hidden)]
    pub fn prepare_selected_main_flow_source(
        &mut self, store: &SourceStore, target: &str, profile: &str, deadline: Instant,
        max_authored_source_bytes: usize, prior: Option<&SelectedMainFlowInput>,
    ) -> Result<SelectedMainFlowPreparation> {
        let captured = match self.capture_live(target, profile, deadline, max_authored_source_bytes, false)? {
            Ok(live) => live.captured,
            Err(reason) => return Ok(reason.into()),
        };
        let prior = prior.map(|prepared| &prepared.input);
        let start = Instant::now();
        let prepared = store.prepare_common_main_flow_source(captured.selection(), profile, prior)?;
        complete_preparation(self, captured.source, profile, deadline, max_authored_source_bytes,
            prepared, prior, start.elapsed())
    }
}

fn complete_preparation(
    client: &mut SqliteSourceState, source: AcknowledgedSourceGeneration, profile: &str,
    deadline: Instant, max_authored_source_bytes: usize, prepared: MainFlowInputPreparation,
    prior: Option<&Arc<MainFlowSourceInput>>, daemon_input_elapsed: Duration,
) -> Result<SelectedMainFlowPreparation> {
    use SelectedMainFlowPreparation as Outcome;
    require_diagnostic_time(deadline)?;
    if let Some(reason) = reobserve(client, &source, profile, deadline, max_authored_source_bytes)? {
        return Ok(reason.into());
    }
    Ok(match prepared {
        MainFlowInputPreparation::Ready(input) => Outcome::Ready(SelectedMainFlowInput {
            source, reused_input: prior.is_some_and(|prior| Arc::ptr_eq(prior, &input)),
            daemon_input_elapsed, input,
        }),
        MainFlowInputPreparation::Refused(reason) => Outcome::Refused(reason),
    })
}

/// Internal client connection to one explicitly linked native Check
/// provider. The handle carries no command-level authority to apply effects.
pub struct LocalNativeMainFlow<C: wosy_compiler::NativeMainFlowChecker> {
    coordinator: Arc<wosy_daemon::MainFlowCheckCoordinator<wosy_daemon::NativeMainFlowBinding<C>>>,
}

impl<C: wosy_compiler::NativeMainFlowChecker> LocalNativeMainFlow<C> {
    /// The embedding supplies its actual compiler provider and the existing
    /// daemon worker. A caller with no provider keeps its incumbent path.
    pub fn attach(worker: &Arc<wosy_daemon::SourceStorageWorker>, checker: C) -> Self {
        Self { coordinator: worker.attach_native_main_flow(checker) }
    }

    pub async fn prepare(
        &self, client: &mut SqliteSourceState, target: &str, profile: &str, deadline: Instant,
        max_authored_source_bytes: usize, prior: Option<&SelectedMainFlowInput>,
    ) -> Result<SelectedMainFlowPreparation> {
        client.prepare_selected_embedded_main_flow(&self.coordinator, target, profile, deadline, max_authored_source_bytes, prior).await
    }

    pub async fn check(
        &self, owner: &SelectedMainFlowInput, client: &mut SqliteSourceState, deadline: Instant,
        max_authored_source_bytes: usize,
    ) -> Result<SelectedMainFlowCheck<wosy_compiler::NativeCheckReport<C::Evidence>>> {
        owner.check(client, Some(&self.coordinator), deadline, max_authored_source_bytes).await
    }
}

impl SqliteSourceState {
    /// Explicit trusted embedding, using the same source selection and live
    /// freshness checks as the native root-only route.
    pub async fn prepare_selected_embedded_main_flow<C:wosy_daemon::EmbeddedMainFlowChecker>(
        &mut self, coordinator:&wosy_daemon::MainFlowCheckCoordinator<C>, target:&str, profile:&str,
        deadline:Instant, max_authored_source_bytes:usize, prior:Option<&SelectedMainFlowInput>,
    ) -> Result<SelectedMainFlowPreparation> {
        let captured = match self.capture_live(target, profile, deadline, max_authored_source_bytes, false)? {
            Ok(live) => live.captured,
            Err(reason) => return Ok(reason.into()),
        };
        let prior = prior.map(|prepared| &prepared.input);
        let start = Instant::now();
        let prepared = coordinator.prepare_input(
            captured.selection().clone(), profile.to_owned(), prior.cloned(), deadline.into_std(),
        ).await?;
        complete_preparation(self, captured.source, profile, deadline, max_authored_source_bytes,
            prepared, prior, start.elapsed())
    }
}

pub enum SelectedMainFlowCheck<T> {
    Evaluated(CurrentMainFlowCheck<T>),
    Unsupported(CurrentMainFlowCheck<T>),
    NotAcknowledged,
    StaleSelection,
    WorkspaceChanged,
    ProfileNotSelected,
    Refused(MainFlowInputRefusal),
    Unavailable,
}

impl<T> From<LiveCaptureRefusal> for SelectedMainFlowCheck<T> {
    fn from(value: LiveCaptureRefusal) -> Self {
        match value {
            LiveCaptureRefusal::NotAcknowledged => Self::NotAcknowledged,
            LiveCaptureRefusal::StaleSelection => Self::StaleSelection,
            LiveCaptureRefusal::WorkspaceChanged => Self::WorkspaceChanged,
            LiveCaptureRefusal::ProfileNotSelected => Self::ProfileNotSelected,
        }
    }
}

/// A Check report observed for one current client generation. Retaining this
/// handle does not lock the live workspace or authorize applying file intents.
pub struct CurrentMainFlowCheck<T> {
    generation: AcknowledgedSourceGeneration,
    checked: wosy_daemon::RootedMainFlowCheck<T>,
}

impl<T> CurrentMainFlowCheck<T> {
    pub fn source(&self) -> &AcknowledgedSourceGeneration { &self.generation }
    pub fn checked(&self) -> &wosy_daemon::RootedMainFlowCheck<T> { &self.checked }
}

impl SelectedMainFlowInput {
    /// This is the internal client submission path. There is no default
    /// embedded checker and an unavailable context has no Check result.
    #[doc(hidden)]
    /// Resolve or produce a complete historical graph, then select it
    /// for this exact still-live SQLite acknowledgement. No Check effects
    /// or external builder run here; ordinary default routing is unchanged.
    #[cfg(target_os = "linux")]
    pub async fn persist_semantic_snapshot<C: wosy_daemon::EmbeddedMainFlowChecker>(
        &self, client: &mut SqliteSourceState,
        coordinator: &Arc<wosy_daemon::MainFlowCheckCoordinator<C>>,
        source_limits: wosy_daemon::BaseCstAdmissionLimits, output_bytes: usize,
        build_first: bool, deadline: Instant, max_authored_source_bytes: usize,
    ) -> Result<Option<wosy_protocol::SemanticSnapshotRoot>>
    where C::Report: serde::Serialize {
        let profile = self.input.profile();
        let selection = self.source.selection();
        let revalidate = |client: &mut SqliteSourceState| {
            reobserve(client, &self.source, profile, deadline, max_authored_source_bytes)
        };
        if revalidate(client)?.is_some() { return Ok(None); }
        let epoch = coordinator.epoch();
        let matches = |row: &wosy_daemon::StoredSemanticSnapshot| {
            row.scope.authored == selection.root && row.scope.project == selection.project
                && row.scope.target == selection.target && row.scope.profile == profile
                && row.checker_epoch == epoch && row.check_input == self.input.identity()
        };
        let already = match client.acknowledged_semantic_snapshot(&self.source, profile)? {
            Some(id) => coordinator.read_semantic_snapshot(id).await?.filter(matches),
            None => None,
        };
        let snapshot = if let Some(row) = already { row.root } else {
            let Some(new) = coordinator.persist_semantic_with_input(selection.clone(), profile.to_owned(),
                Some(Arc::clone(&self.input)), source_limits, output_bytes, build_first,
                deadline.into_std()).await? else { return Ok(None); };
            let Some(row) = coordinator.read_semantic_snapshot(new).await?.filter(matches)
                else { return Err("durable semantic snapshot does not match the selected checker/source".into()); };
            row.root
        };
        if revalidate(client)?.is_some() { return Ok(None); }
        let activated = client.select_durable_semantic(&self.source, profile, snapshot, |tx| {
            if Instant::now() >= deadline { return Ok(false); }
            match coordinator.finish_semantic_snapshot(epoch, || tx.commit()) {
                Some(result) => { result?; Ok(true) }
                None => Ok(false),
            }
        })?;
        Ok(activated.then_some(snapshot))
    }

    pub async fn check<C: wosy_daemon::EmbeddedMainFlowChecker>(
        &self, client: &mut SqliteSourceState, coordinator: Option<&Arc<wosy_daemon::MainFlowCheckCoordinator<C>>>,
        deadline: Instant, max_authored_source_bytes: usize,
    ) -> Result<SelectedMainFlowCheck<C::Report>> {
        use SelectedMainFlowCheck as Outcome;
        let Some(coordinator) = coordinator else { return Ok(Outcome::Unavailable); };
        let revalidate = |client: &mut SqliteSourceState| reobserve(
            client, &self.source, self.input.profile(), deadline, max_authored_source_bytes,
        );
        if let Some(reason) = revalidate(client)? { return Ok(reason.into()); }
        let epoch = coordinator.epoch();
        let answer = coordinator.check(Arc::clone(&self.input), deadline.into_std()).await?;
        if let Some(reason) = revalidate(client)? { return Ok(reason.into()); }
        if !coordinator.accepts_epoch(epoch) { return Ok(Outcome::Unavailable); }
        let admit = |checked: wosy_daemon::RootedMainFlowCheck<C::Report>| {
            if checked.input() != self.input.identity() || checked.root() != self.source.selection().root
                || checked.epoch() != epoch {
                return Err("Check response is not rooted in the submitted input and checker epoch".into());
            }
            Ok(CurrentMainFlowCheck { generation: self.source.clone(), checked })
        };
        match answer {
            wosy_daemon::MainFlowCheck::Evaluated(checked) => admit(checked).map(Outcome::Evaluated),
            wosy_daemon::MainFlowCheck::Unsupported(checked) => admit(checked).map(Outcome::Unsupported),
            wosy_daemon::MainFlowCheck::Unavailable => Ok(Outcome::Unavailable),
            wosy_daemon::MainFlowCheck::Refused(reason) => Ok(Outcome::Refused(reason)),
        }
    }
}
