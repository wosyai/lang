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

pub struct DependencyResult<T> {
    pub target: wosy_project::dependency_checks::PrimaryCheck,
    pub result: T,
}

/// Run one ordinary leaf Check per actual resolved dependency. The group
/// request never treats the consumer's main answers as dependency results.
/// The same registered daemon handles all leaves and the client passes an
/// evaluator from its authorized environment, not from dependency files.
pub async fn run_dependency_checks<F, Fut, Read, ReadFuture, Report>(
    command: ProjectCommand<'_>, target: Option<&str>, profile: Option<&str>,
    parameters: &std::collections::BTreeMap<String, String>,
    mut execute_comptime: F, mut read_result: Read,
) -> Result<Vec<DependencyResult<Report>>, ObservationError>
where
    F: FnMut(wosy_project::dependency_checks::PrimaryCheck, Identity, ComptimeFragment) -> Fut,
    Fut: Future<Output = io::Result<ComptimeResult>>,
    Read: FnMut(wosy_project::dependency_checks::PrimaryCheck, Completed) -> ReadFuture,
    ReadFuture: Future<Output = Result<Report, ObservationError>>,
{
    for attempt in 1..=command.attempts.get() {
        let result = run_dependency_checks_once(
            &command, target, profile, parameters, &mut execute_comptime, &mut read_result,
        ).await;
        let replaced = matches!(&result, Err(ObservationError::Superseded))
            || matches!(&result, Err(ObservationError::Io(error)) if error.kind() == io::ErrorKind::Interrupted);
        if !replaced || attempt == command.attempts.get() { return result; }
        tokio::time::sleep(command.retry_interval).await;
    }
    unreachable!("dependency Check attempts is nonzero")
}

async fn run_dependency_checks_once<F, Fut, Read, ReadFuture, Report>(
    command: &ProjectCommand<'_>, target: Option<&str>, profile: Option<&str>,
    parameters: &std::collections::BTreeMap<String, String>,
    execute_comptime: &mut F, read_result: &mut Read,
) -> Result<Vec<DependencyResult<Report>>, ObservationError>
where
    F: FnMut(wosy_project::dependency_checks::PrimaryCheck, Identity, ComptimeFragment) -> Fut,
    Fut: Future<Output = io::Result<ComptimeResult>>,
    Read: FnMut(wosy_project::dependency_checks::PrimaryCheck, Completed) -> ReadFuture,
    ReadFuture: Future<Output = Result<Report, ObservationError>>,
{
    use crate::project_sources::LocalTarget;
    use wosy_project::{compilation_selection::Selection, dependency_checks::PrimaryCheck};
    let Projection::Check(options) = command.projection else {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "dependency graph is a Check command").into());
    };
    if !options.dependencies {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "dependency Check was not explicitly selected").into());
    }
    let read_consumer = || Selection::load(command.project, target, profile, parameters).map_err(io::Error::other);
    let initial = read_consumer()?;
    let baseline = (initial.project_configuration, initial.dependency_inputs, initial.profile_inputs);
    let targets = PrimaryCheck::from_selection(&initial).map_err(io::Error::other)?;
    drop(initial);
    let mut results = Vec::with_capacity(targets.len());
    for dependency in targets {
        let load = || LocalTarget::load_dependency(command.project, target, profile, parameters, &dependency);
        let selected = load()?.selected;
        if selected.inputs.project_config.0 != baseline.0 || selected.inputs.dependencies.0 != baseline.1 {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "dependency Check project configuration changed").into());
        }
        let worktree = selected.worktree_key()?;
        let result = run_target(ProjectCommand {
            project: command.project, socket: command.socket, workspace: command.workspace, worktree: &worktree,
            projection: Projection::Check(wosy_protocol::CheckOptions { dependencies: false, ..options }),
            max_payload_bytes: command.max_payload_bytes, attempts: command.attempts,
            retry_interval: command.retry_interval, dirty_retention: None,
        }, || {
            let current = load()?.selected;
            if current.inputs.project_config.0 != baseline.0 || current.inputs.dependencies.0 != baseline.1 {
                return Err(io::Error::new(io::ErrorKind::Interrupted, "dependency Check project configuration changed").into());
            }
            Ok(current)
        }, |preparation, fragment| execute_comptime(dependency.clone(), preparation, fragment)).await?;
        // Read and verify the witness while this leaf still owns its lease.
        // The consumer may stage bytes privately but only displays or writes
        // user outputs after the group snapshot checks below have succeeded.
        let report = read_result(dependency.clone(), result).await?;
        results.push(DependencyResult { target: dependency, result: report });
    }
    let finished = read_consumer()?;
    if (finished.project_configuration, finished.dependency_inputs, finished.profile_inputs) != baseline
        || PrimaryCheck::from_selection(&finished).map_err(io::Error::other)?.iter()
            .ne(results.iter().map(|checked| &checked.target))
    {
        return Err(io::Error::new(io::ErrorKind::Interrupted, "dependency Check selection changed before reporting").into());
    }
    Ok(results)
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
