//! Local cache retention operations. Update client state only after daemon
//! acknowledgement; sending a request is not a durability receipt.
use crate::daemon_client::DaemonClient;
use std::io;
use wosy_project::incremental_state::{ClientState, RetainedRoot};
use wosy_protocol::{AutomaticPin, Identity, Request, Response};

pub async fn pin(
    daemon: &mut DaemonClient, client: &ClientState, worktree: &str, name: &str,
) -> io::Result<()> {
    let root = client.current(worktree).map_err(io::Error::other)?
        .and_then(|revision| revision.daemon_root)
        .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "current revision has no acknowledged daemon root"))?;
    retained(daemon.request(Request::Pin { root: Identity(root), name: name.to_owned() }).await?)?;
    client.record_explicit_pin(name, root).map_err(io::Error::other)
}

pub async fn unpin(daemon: &mut DaemonClient, client: &ClientState, name: &str) -> io::Result<()> {
    retained(daemon.request(Request::Unpin { name: name.to_owned() }).await?)?;
    client.remove_explicit_pin(name).map_err(io::Error::other)
}

pub fn list(client: &ClientState) -> io::Result<Vec<RetainedRoot>> {
    client.retained_roots().map_err(io::Error::other)
}

fn retained(reply: Response) -> io::Result<()> {
    match reply {
        Response::Retained => Ok(()),
        Response::Failed { message } => Err(io::Error::other(message)),
        _ => Err(io::Error::new(io::ErrorKind::InvalidData, "no retention acknowledgement")),
    }
}

/// Renew the exact acknowledged base, even while newer source is being
/// observed, without giving a stale response authority to change selection.
pub async fn renew_base(
    daemon: &mut DaemonClient, client: &ClientState, worktree: &str, root: Identity,
) -> io::Result<bool> {
    let Some(lease) = client.base_lease(worktree, root.0).map_err(io::Error::other)?
        else { return Ok(false); };
    match daemon.request(Request::Renew { root, lease: Identity(lease) }).await? {
        Response::Retained => Ok(true),
        Response::MissingBase => Ok(false),
        Response::Failed { message } => Err(io::Error::other(message)),
        _ => Err(io::Error::new(io::ErrorKind::InvalidData, "invalid response renewing the active base")),
    }
}


/// Change an automatic retention slot only if the daemon still retains the
/// same previous root. Select this after verifying the current source/event;
/// do not overwrite a newer operation by retrying on compare failure.
pub async fn set_automatic(
    daemon: &mut DaemonClient, client: &mut ClientState, slot: AutomaticPin,
    previous: Option<Identity>, root: Option<Identity>,
) -> io::Result<bool> {
    match daemon.request(Request::SetAutomaticPin { slot, previous, root }).await? {
        Response::Retained => {
            refresh_automatic(daemon, client).await?;
            Ok(true)
        }
        Response::PinChanged { .. } => {
            refresh_automatic(daemon, client).await?;
            Ok(false)
        }
        Response::MissingBase => Err(io::Error::new(io::ErrorKind::NotFound,
            "automatic pin could not retain the selected root")),
        Response::Failed { message } => Err(io::Error::other(message)),
        _ => Err(io::Error::new(io::ErrorKind::InvalidData, "invalid automatic pin response")),
    }
}

pub async fn refresh_automatic(daemon: &mut DaemonClient, client: &mut ClientState) -> io::Result<()> {
    let pins = match daemon.request(Request::ListPins).await? {
        Response::Pins(pins) => pins,
        Response::Failed { message } => return Err(io::Error::other(message)),
        _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid daemon pin listing")),
    };
    let mut branches = Vec::new();
    let mut dirty = Vec::new();
    for (name, root) in pins {
        if let Some(branch) = name.strip_prefix("automatic/branch/") {
            branches.push((branch.to_owned(), root.0));
        } else if let Some(worktree) = name.strip_prefix("automatic/dirty/") {
            dirty.push((worktree.to_owned(), root.0));
        }
    }
    client.reconcile_automatic_pins(&branches, &dirty).map_err(io::Error::other)
}
