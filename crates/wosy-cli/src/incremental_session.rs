//! The client pipeline owns both observation and comptime execution; the
//! daemon owns preparation and the requested independent derivation.
use crate::{daemon_client::DaemonClient, source_plan::SourcePlan};
use std::{future::Future, io};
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
    for _ in 0..2 {
        let response = daemon_response!(daemon.request_ref(&prepare_request));
        let (preparation, fragments) = match response {
            Response::Prepared { preparation, fragments, .. } => (preparation, fragments),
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
            Response::ObservationChanged => return Ok(Attempt::Reobserve),
            Response::Failed { message } => return Err(io::Error::other(message)),
            _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid daemon preparation response")),
        };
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
            Response::MissingPreparation => continue,
            Response::ObservationChanged => return Ok(Attempt::Reobserve),
            Response::Failed { message } => return Err(io::Error::other(message)),
            _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "daemon did not publish the requested projection")),
        }
    }
    Ok(Attempt::ReconcilePreparation)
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
