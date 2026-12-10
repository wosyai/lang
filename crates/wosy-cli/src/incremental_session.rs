//! The client pipeline owns both observation and comptime execution; the
//! daemon owns preparation and the requested independent derivation.
use crate::{daemon_client::DaemonClient, source_plan::SourcePlan};
use std::{future::Future, io, path::Path};
use wosy_project::incremental_state::{ClientState, Revision};
use wosy_protocol::{
    Artifact, ComptimeFragment, ComptimeResult, Diagnostic, Identity, Outcome, Projection,
    Request, Response, RootLease, WorkspaceRevision,
};

pub struct Published {
    pub snapshot: Identity,
    pub lease: RootLease,
    pub outcome: Outcome,
    pub diagnostics: Vec<Diagnostic>,
    pub artifacts: Vec<Artifact>,
    pub witness: Option<Identity>,
}

pub enum Attempt {
    Published(Published),
    PreparationRejected(Published),
    ReconcileBase,
    Superseded,
    ReconcilePreparation,
    Reobserve,
    DaemonUnavailable(io::Error),
}

pub(crate) fn transient_connection_error(error: &io::Error) -> bool {
    matches!(error.kind(),
        io::ErrorKind::WouldBlock | io::ErrorKind::UnexpectedEof | io::ErrorKind::BrokenPipe
        | io::ErrorKind::ConnectionReset | io::ErrorKind::ConnectionAborted
        | io::ErrorKind::ConnectionRefused)
}

macro_rules! daemon_response {
    ($response:expr) => {
        match $response.await {
            Ok(response) => response,
            Err(error) if transient_connection_error(&error) =>
                return Ok(Attempt::DaemonUnavailable(error)),
            Err(error) => return Err(error),
        }
    };
}

pub struct RequestedRevision {
    pub wire: WorkspaceRevision,
    pub local: Revision,
    pub source: SourcePlan,
    pub projection: Projection,
}

pub async fn execute<F, Fut>(
    daemon: &mut DaemonClient,
    state: &mut ClientState,
    worktree: &str,
    workspace: &Path,
    request: RequestedRevision,
    mut execute_comptime: F,
) -> io::Result<Attempt>
where
    F: FnMut(Identity, ComptimeFragment) -> Fut,
    Fut: Future<Output = io::Result<ComptimeResult>>,
{
    let RequestedRevision { wire, local, source, projection } = request;
    if wire.event != Identity(local.event_id())
        || wire.previous_observation != local.previous_observation().map(Identity)
        || source.base != local.delta_base.map(Identity)
        || wire.executable_inputs != Identity(local.roots.input)
    {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "wire snapshot and local observation disagree"));
    }
    if projection == Projection::Parse {
        return match daemon_response!(daemon.request(Request::PublishSyntax {
            base: source.base, revision: wire, lowered: source.deltas,
        })) {
            Response::Published { snapshot, lease, projection: Projection::Parse, outcome, diagnostics, artifacts, witness }
                if artifacts.is_empty() && witness.is_none() =>
            {
                if !acknowledge(state, worktree, &local, snapshot, &source.edited_files, &source.removed, lease, wosy_project::incremental_state::BuildAcknowledgement::Preserve)? {
                    return Ok(Attempt::Superseded);
                }
                Ok(Attempt::Published(Published { snapshot, lease, outcome, diagnostics, artifacts, witness }))
            }
            Response::MissingBase => {
                if let Some(base) = source.base {
                    state.daemon_root_missing(worktree, &local, base.0).map_err(io::Error::other)?;
                }
                Ok(Attempt::ReconcileBase)
            }
            Response::Failed { message } => Err(io::Error::other(message)),
            _ => Err(io::Error::new(io::ErrorKind::InvalidData, "daemon returned no syntax publication")),
        };
    }
    let prepare_request = Request::Prepare { base: source.base, revision: wire, lowered: source.deltas, projection };
    // A reconnect can lose its transient preparation while the prior
    // acknowledged source remains usable. Repeat the same observation and
    // same delta once, without forgetting its independently retained base.
    'reconnect: for _ in 0..2 {
        let mut response = daemon_response!(daemon.request_ref(&prepare_request));
        let mut selected_draft = None;
        loop {
            let mut observed_round = None;
            if let Response::ComptimeWatchesNeeded { challenge, lease } = response {
                let Request::Prepare { revision, .. } = &prepare_request else { unreachable!() };
                let Some(selection) = watch_authority(workspace, revision)? else {
                    return Ok(Attempt::Reobserve);
                };
                let batch = match crate::comptime_runner::observe_watch_challenge(&selection, &challenge) {
                    Ok(batch) => batch,
                    Err(error) if crate::comptime_runner::is_inputs_changed(&error) => return Ok(Attempt::Reobserve),
                    Err(error) => return Err(error),
                };
                let report = Request::ReportComptimeWatches { batch };
                response = daemon_response!(daemon.request_ref(&report));
                if let Response::Prepared { preparation, lease: acknowledged, .. } = &response {
                    if *preparation != challenge.preparation || *acknowledged != lease {
                        return Err(io::Error::new(io::ErrorKind::InvalidData, "watch response switched preparation"));
                    }
                }
                let Request::ReportComptimeWatches { batch } = report else { unreachable!() };
                observed_round = Some((selection, batch.reports));
            }
            let (preparation, lease, fragments) = match response {
                Response::Prepared { preparation, lease, fragments } => (preparation, lease, fragments),
                Response::PreparationRejected { source_snapshot, lease, diagnostics } => {
                    if !acknowledge(state, worktree, &local, source_snapshot, &source.edited_files, &source.removed, lease, build_response(projection, Outcome::Rejected, &[]))? {
                        return Ok(Attempt::Superseded);
                    }
                    return Ok(Attempt::PreparationRejected(Published {
                        snapshot: source_snapshot, lease, outcome: Outcome::Rejected, diagnostics,
                        artifacts: Vec::new(), witness: None,
                    }));
                }
                Response::MissingBase => {
                    if let Some(base) = source.base {
                        state.daemon_root_missing(worktree, &local, base.0).map_err(io::Error::other)?;
                    }
                    return Ok(Attempt::ReconcileBase);
                }
                Response::MissingPreparation => continue 'reconnect,
                Response::ObservationChanged => return Ok(Attempt::Reobserve),
                Response::Failed { message } => return Err(io::Error::other(message)),
                _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid daemon preparation response")),
            };
            if selected_draft.replace((preparation, lease)).is_some_and(|(original, earlier): (Identity, RootLease)|
                original != preparation || earlier.id != lease.id || earlier.expires_unix_millis > lease.expires_unix_millis)
            {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "comptime round changed its selected draft"));
            }
            let mut comptime = Vec::new();
            for fragment in fragments {
                let expected = (fragment.fragment, fragment.specialization, fragment.expected_inputs);
                let value = match execute_comptime(preparation, fragment).await {
                    Ok(value) => value,
                    // Do not submit a partial batch to Derive. The command
                    // reobserves the project on a fresh authenticated connection.
                    Err(error) if crate::comptime_runner::is_inputs_changed(&error) =>
                        return Ok(Attempt::Reobserve),
                    Err(error) => return Err(error),
                };
                if (value.fragment, value.specialization, value.effective_inputs) != expected || value.preparation != preparation {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "comptime result does not match prepared specialization"));
                }
                comptime.push(value);
            }
            if let Some((selection, reports)) = &observed_round {
                match crate::comptime_runner::verify_watch_round(selection, reports) {
                    Ok(()) => {},
                    Err(error) if crate::comptime_runner::is_inputs_changed(&error) => return Ok(Attempt::Reobserve),
                    Err(error) => return Err(error),
                }
            }
            match daemon_response!(daemon.request(Request::Derive { preparation, comptime, projection })) {
                Response::Published { snapshot, lease, projection: served, outcome, diagnostics, artifacts, witness }
                    if served == projection && match projection {
                        Projection::Check(_) => witness.is_some() && artifacts.is_empty(),
                        Projection::Build => witness.is_none(),
                        Projection::Parse => false,
                    } =>
                {
                    // Even rejected commands can have an accepted source snapshot.
                    // Source retention is not the command's semantic verdict.
                    let expected = artifacts.iter().map(|artifact| wosy_project::incremental_state::ArtifactExpectation {
                        variant: artifact.variant.0, graph_key: artifact.key.0,
                        codegen: artifact.codegen.0, partition: artifact.partition.0,
                    }).collect::<Vec<_>>();
                    if !acknowledge(state, worktree, &local, snapshot, &source.edited_files, &source.removed, lease, build_response(projection, outcome, &expected))? {
                        return Ok(Attempt::Superseded);
                    }
                    return Ok(Attempt::Published(Published { snapshot, lease, outcome, diagnostics, artifacts, witness }));
                }
                Response::ComptimeWatchesNeeded { challenge, lease: renewed }
                    if challenge.preparation == preparation && renewed.id == lease.id
                        && renewed.expires_unix_millis >= lease.expires_unix_millis =>
                {
                    response = Response::ComptimeWatchesNeeded { challenge, lease: renewed };
                    continue;
                }
                Response::MissingPreparation => continue 'reconnect,
                Response::ObservationChanged => return Ok(Attempt::Reobserve),
                Response::Failed { message } => return Err(io::Error::other(message)),
                _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "daemon did not publish the requested projection")),
            }
        }
    }
    Ok(Attempt::ReconcilePreparation)
}

fn watch_authority(
    workspace: &Path, revision: &WorkspaceRevision,
) -> io::Result<Option<wosy_project::compilation_selection::Selection>> {
    use wosy_project::compilation_selection::Selection;
    let requested = revision.target.as_ref()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "watch request lacks selected target"))?;
    let mut selected = Selection::load(workspace, Some(&requested.target), Some(&requested.profile),
        &revision.parameter_overrides).map_err(io::Error::other)?;
    if let Some(dependency) = &requested.dependency_check {
        let Some(independent) = selected.check_dependency(&dependency.binding, dependency.manifest.0)
            .map_err(io::Error::other)? else { return Ok(None); };
        selected = independent;
    }
    if (Identity(selected.project_configuration), Identity(selected.dependency_inputs), Identity(selected.profile_inputs))
        != (revision.project_config, revision.dependencies, revision.profile)
    {
        return Ok(None);
    }
    Ok(Some(selected))
}

fn acknowledge(
    state: &mut ClientState,
    worktree: &str,
    revision: &Revision,
    snapshot: Identity,
    edits: &[wosy_project::incremental_state::FileRoots],
    removals: &[([u8; 32], String)],
    lease: RootLease,
    build: wosy_project::incremental_state::BuildAcknowledgement<'_>,
) -> io::Result<bool> {
    state.acknowledge_files(worktree, revision, snapshot.0, edits, removals, lease.id.0, build)
        .map_err(io::Error::other)
}


fn build_response(
    projection: Projection, outcome: Outcome, expected: &[wosy_project::incremental_state::ArtifactExpectation],
) -> wosy_project::incremental_state::BuildAcknowledgement<'_> {
    use wosy_project::incremental_state::BuildAcknowledgement;
    match (projection, outcome) {
        (Projection::Build, Outcome::Accepted) => BuildAcknowledgement::Accepted(expected),
        (Projection::Build, Outcome::Rejected) => BuildAcknowledgement::Rejected,
        _ => BuildAcknowledgement::Preserve,
    }
}
