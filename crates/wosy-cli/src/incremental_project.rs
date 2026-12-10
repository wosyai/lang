//! Compose the client-owned observation and daemon conversations. Resolution
//! is supplied by the consuming command because this layer neither searches
//! for projects nor selects dependencies, targets or execution permissions.
use crate::{
    cst_store::CstStore,
    daemon_client::DaemonClient,
    incremental_session::{self, Attempt, Published},
    project_sources::SelectedProject,
    workspace_observer::{observe_canonical_sources, Inputs, ObservationError, ObservedSource, SelectedFile},
};
use std::{future::Future, io, num::NonZeroUsize, path::Path, time::Duration};
use wosy_project::incremental_state::ClientState;
use wosy_protocol::{ComptimeFragment, ComptimeResult, Identity, Projection};

/// Negotiate the same local scope the host registered. No raw path is put
/// in Local OpenWorkspace, and observing a path does not add it to the host.
pub fn workspace_address(project: &Path) -> io::Result<(std::path::PathBuf, Identity)> {
    let (root, identity) = wosy_project::compilation_selection::local_workspace_identity(project)?;
    Ok((root, Identity(identity)))
}

pub struct DirtyRetention {
    pub dirty: bool,
    /// The pin selected before observing this worktree.
    pub previous: Option<Identity>,
}

pub struct ProjectCommand<'a> {
    pub project: &'a Path,
    pub socket: &'a Path,
    pub workspace: Identity,
    pub worktree: &'a str,
    pub projection: Projection,
    pub max_payload_bytes: usize,
    pub attempts: NonZeroUsize,
    pub retry_interval: Duration,
    pub dirty_retention: Option<DirtyRetention>,
}

pub struct Completed {
    pub result: Published,
    pub preparation_rejected: bool,
    pub revision: wosy_project::incremental_state::Revision,
    /// Total across retry attempts; re-observation should not mean reparsing.
    pub parsed_files: usize,
    pub reused_files: usize,
    /// A concurrent newer command can supersede this tooling index without
    /// altering the result belonging to this command's earlier snapshot.
    pub published_tooling_view: bool,
}

pub async fn run<R, F, Fut>(
    command: ProjectCommand<'_>,
    mut resolve: R,
    execute_comptime: F,
) -> Result<Completed, ObservationError>
where
    R: FnMut() -> Result<(Inputs, Vec<SelectedFile>), ObservationError>,
    F: FnMut(Identity, ComptimeFragment) -> Fut,
    Fut: Future<Output = io::Result<ComptimeResult>>,
{
    run_selection(command, |_, _, _, _| {
        let (inputs, files) = resolve()?;
        Ok((inputs, files.into_iter().map(|file| ObservedSource { file, parsed: None, stamp: None }).collect()))
    }, execute_comptime).await
}

/// Target-aware client entry. An independent dependency check obtains its
/// own SelectedProject, not the consuming package's artifact/profile data.
pub async fn run_target<R, F, Fut>(
    command: ProjectCommand<'_>, mut resolve: R, execute_comptime: F,
) -> Result<Completed, ObservationError>
where
    R: FnMut() -> Result<SelectedProject, ObservationError>,
    F: FnMut(Identity, ComptimeFragment) -> Fut,
    Fut: Future<Output = io::Result<ComptimeResult>>,
{
    let project = command.project;
    run_selection(command, |state, cst, worktree, projection| {
        let target = resolve()?;
        if target.project.root != project {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "resolved target belongs to a different workspace").into());
        }
        crate::project_sources::observe_target(cst, state, worktree, target, projection)
    }, execute_comptime).await
}

async fn run_selection<R, F, Fut>(
    command: ProjectCommand<'_>,
    mut resolve: R,
    mut execute_comptime: F,
) -> Result<Completed, ObservationError>
where
    R: FnMut(&mut ClientState, &CstStore, &str, Projection) -> Result<(Inputs, Vec<ObservedSource>), ObservationError>,
    F: FnMut(Identity, ComptimeFragment) -> Fut,
    Fut: Future<Output = io::Result<ComptimeResult>>,
{
    let mut state = ClientState::open(command.project)?;
    let cst = CstStore::open(command.project)?;
    let mut parsed_files = 0usize;
    let mut reused_files = 0usize;
    let mut last_retry = io::Error::other("incremental command did not complete");
    for index in 0..command.attempts.get() {
        if index != 0 {
            tokio::time::sleep(command.retry_interval).await;
        }
        let (inputs, files) = match resolve(&mut state, &cst, command.worktree, command.projection) {
            Ok(selection) => selection,
            Err(ObservationError::Io(error)) if error.kind() == io::ErrorKind::WouldBlock => {
                last_retry = error;
                continue;
            }
            Err(error) => return Err(error),
        };
        let observation = match observe_canonical_sources(
            &mut state, &cst, command.worktree, inputs, command.projection, files,
        ) {
            Ok(observation) => observation,
            Err(ObservationError::Superseded) => {
                last_retry = io::Error::new(io::ErrorKind::Interrupted,
                    "another command changed the selected CST observation or daemon base");
                continue;
            }
            Err(error) => return Err(error),
        };
        let event = observation.request.wire.event;
        let revision = observation.request.local.clone();
        parsed_files = parsed_files.saturating_add(observation.parsed);
        reused_files = reused_files.saturating_add(observation.reused);
        let mut daemon = match DaemonClient::connect_workspace(command.socket, command.max_payload_bytes, command.workspace).await {
            Ok(daemon) => daemon,
            Err(error) if incremental_session::transient_connection_error(&error) => {
                last_retry = error;
                continue;
            }
            Err(error) => return Err(error.into()),
        };
        if let Some(base) = observation.request.source.base {
            match crate::retention::renew_base(&mut daemon, &state, command.worktree, base).await {
                Ok(_) => {} // Prepare/Parse authoritatively reconciles a missing base.
                Err(error) if incremental_session::transient_connection_error(&error) => {
                    last_retry = error;
                    continue;
                }
                Err(error) => return Err(error.into()),
            }
        }
        let outcome = incremental_session::execute(
            &mut daemon, &mut state, command.worktree, observation.request, &mut execute_comptime,
        ).await?;
        let (result, preparation_rejected) = match outcome {
            Attempt::Published(result) => (result, false),
            Attempt::PreparationRejected(result) => (result, true),
            Attempt::DaemonUnavailable(error) => {
                last_retry = error;
                continue;
            }
            Attempt::Superseded => {
                last_retry = io::Error::new(io::ErrorKind::Interrupted,
                    "another command updated the active workspace selection");
                continue;
            }
            Attempt::Reobserve => {
                last_retry = io::Error::new(io::ErrorKind::Interrupted,
                    "project metadata changed during the compiler command");
                continue;
            }
            Attempt::ReconcileBase | Attempt::ReconcilePreparation => {
                last_retry = io::Error::new(io::ErrorKind::Interrupted,
                    "daemon lost the selected source or preparation root during publication");
                continue;
            }
        };
        let published_tooling_view = cst.publish_view(&mut state, command.worktree, event)?;
        if let Some(retention) = &command.dirty_retention {
            if published_tooling_view {
                crate::retention::set_automatic(&mut daemon, &mut state,
                    wosy_protocol::AutomaticPin::DirtyWorktree { worktree: command.worktree.to_owned() },
                    retention.previous, retention.dirty.then_some(result.snapshot)).await?;
            }
        }
        return Ok(Completed {
            result, preparation_rejected, revision, parsed_files, reused_files,
            published_tooling_view,
        });
    }
    Err(last_retry.into())
}
