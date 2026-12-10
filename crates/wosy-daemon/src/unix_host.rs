//! Native local Unix host boundary. Address ownership and the workspace
//! policy are kept separate from the reusable compiler graph.
use crate::{
    graph::{LeaseGrant, LeaseId, Retainer},
    prepare::PreparationScope,
    source_revision::ProducerSchema,
};
use std::{
    fs, io, num::NonZeroUsize,
    os::unix::fs::{FileTypeExt, MetadataExt},
    path::{Path, PathBuf},
    sync::{Arc, atomic::{AtomicU64, Ordering}},
    time::{Duration, SystemTime, UNIX_EPOCH},
};
use tokio::{net::{UnixListener, UnixStream}, sync::{OwnedSemaphorePermit, Semaphore}};

pub struct UnixHost {
    listener: UnixListener,
    address: PathBuf,
    owner_uid: u32,
    bound: (u64, u64),
    connections: Arc<Semaphore>,
}

pub struct LocalPeer {
    pub stream: UnixStream,
    pub uid: u32,
    /// Retain this token throughout the session, including asynchronous I/O.
    pub connection_budget: OwnedSemaphorePermit,
}

impl UnixHost {
    /// Bind only the host's private cache directory. An existing endpoint
    /// is reported, not silently overwritten or removed.
    pub fn bind(cache_root: &Path, connections: NonZeroUsize) -> io::Result<Self> {
        let metadata = fs::symlink_metadata(cache_root)?;
        if !cache_root.is_absolute() || !metadata.is_dir() || metadata.mode() & 0o077 != 0 {
            return Err(io::Error::new(io::ErrorKind::PermissionDenied, "daemon socket requires the private cache directory"));
        }
        if connections.get() > Semaphore::MAX_PERMITS {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "connection budget exceeds host capacity"));
        }
        let address = cache_root.join("daemon.sock");
        let listener = UnixListener::bind(&address)?;
        let file = fs::symlink_metadata(&address)?;
        if !file.file_type().is_socket() || file.uid() != metadata.uid() {
            return Err(io::Error::new(io::ErrorKind::PermissionDenied, "daemon socket does not belong to the selected cache owner"));
        }
        Ok(Self { listener, address, owner_uid: metadata.uid(), bound: (file.dev(), file.ino()),
            connections: Arc::new(Semaphore::new(connections.get())) })
    }

    pub async fn accept(&self) -> io::Result<Option<LocalPeer>> {
        let slot = Arc::clone(&self.connections).acquire_owned().await.map_err(io::Error::other)?;
        let (stream, _) = self.listener.accept().await?;
        let uid = stream.peer_cred()?.uid();
        if uid != self.owner_uid { return Ok(None); }
        Ok(Some(LocalPeer { stream, uid, connection_budget: slot }))
    }
}

impl Drop for UnixHost {
    fn drop(&mut self) {
        // Release only the socket created by this host, not any path that
        // another process may have replaced.
        if let Ok(metadata) = fs::symlink_metadata(&self.address) {
            if metadata.file_type().is_socket() && metadata.uid() == self.owner_uid
                && (metadata.dev(), metadata.ino()) == self.bound
            {
                let _ = fs::remove_file(&self.address);
            }
        }
    }
}

/// Per-authenticated workspace issuing independent capabilities. Only the
/// host chooses lifetime, schemas and verified workspace identity.
pub struct WorkspaceGrants {
    workspace: Retainer,
    process_namespace: [u8; 32],
    next_sequence: AtomicU64,
    ttl_millis: u64,
    schema: ProducerSchema,
    prepare_producer: [u8; 32],
}

impl WorkspaceGrants {
    pub fn new(
        workspace: Retainer, ttl: Duration, schema: ProducerSchema, prepare_producer: [u8; 32],
    ) -> io::Result<Self> {
        static SERIAL: AtomicU64 = AtomicU64::new(0);
        let timestamp = SystemTime::now().duration_since(UNIX_EPOCH).map_err(io::Error::other)?;
        let mut namespace = blake3::Hasher::new_derive_key("Wosy daemon workspace grant issuer v1");
        namespace.update(&timestamp.as_nanos().to_be_bytes());
        namespace.update(&std::process::id().to_be_bytes());
        namespace.update(&SERIAL.fetch_add(1, Ordering::Relaxed).to_be_bytes());
        let ttl_millis = u64::try_from(ttl.as_millis()).map_err(io::Error::other)?;
        if ttl_millis == 0 { return Err(io::Error::new(io::ErrorKind::InvalidInput, "daemon lease must have positive duration")); }
        Ok(Self { workspace, process_namespace: *namespace.finalize().as_bytes(), next_sequence: AtomicU64::new(0),
            ttl_millis, schema, prepare_producer })
    }

    pub fn scope(&self) -> io::Result<PreparationScope> {
        let now = SystemTime::now().duration_since(UNIX_EPOCH).map_err(io::Error::other)?;
        let now = u64::try_from(now.as_millis()).map_err(io::Error::other)?;
        let until = now.checked_add(self.ttl_millis).ok_or_else(|| io::Error::other("daemon lease deadline overflow"))?;
        let serial = self.next_sequence.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |current| current.checked_add(1))
            .map_err(|_| io::Error::other("daemon lease sequence exhausted"))?;
        let grant = |role: u8| {
            let mut id = blake3::Hasher::new_keyed(&self.process_namespace);
            id.update(&serial.to_be_bytes());
            id.update(&[role]);
            LeaseGrant { principal: self.workspace, lease: LeaseId(*id.finalize().as_bytes()), expires_unix_millis: until }
        };
        Ok(PreparationScope {
            source: grant(0), prepared: grant(1), derive_inputs: grant(2), result: grant(3),
            now_unix_millis: now, schema: self.schema, prepare_producer: self.prepare_producer,
        })
    }
}
