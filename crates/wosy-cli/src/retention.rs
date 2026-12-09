//! Local cache retention operations. Update client state only after daemon
//! acknowledgement; sending a request is not a durability receipt.
use crate::daemon_client::DaemonClient;
use std::io;
use wosy_project::incremental_state::{ClientState, RetainedRoot};
use wosy_protocol::{Identity, Request, Response};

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
