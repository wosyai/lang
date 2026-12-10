//! Native local Unix host boundary. Address ownership and the workspace
//! policy are kept separate from the reusable compiler graph.
use crate::{
    graph::{LeaseGrant, LeaseId, Retainer},
    prepare::PreparationScope,
    source_revision::ProducerSchema,
};
use std::{
    collections::BTreeMap, fs, io::{self, Read, Seek, SeekFrom, Write}, num::NonZeroUsize,
    os::unix::fs::{FileTypeExt, MetadataExt, OpenOptionsExt},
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
    _exclusive_owner: fs::File,
}

pub struct LocalPeer {
    pub stream: UnixStream,
    pub uid: u32,
    /// Retain this token throughout the session, including asynchronous I/O.
    pub connection_budget: OwnedSemaphorePermit,
}

pub struct RegisteredWorkspace<P> {
    pub grants: WorkspaceGrants,
    pub producers: P,
}

/// Only the host supervisor can register workspaces. A peer cannot add a
/// path by sending OpenWorkspace, even with the same local Unix uid.
pub struct ProjectRegistry {
    roots: BTreeMap<(u32, wosy_protocol::Identity), PathBuf>,
}

impl ProjectRegistry {
    pub fn new() -> Self { Self { roots: BTreeMap::new() } }

    pub fn register(&mut self, owner: u32, project: &Path) -> io::Result<wosy_protocol::Identity> {
        let (root, key) = wosy_project::compilation_selection::local_workspace_identity(project)?;
        if fs::symlink_metadata(&root)?.uid() != owner {
            return Err(io::Error::new(io::ErrorKind::PermissionDenied, "registered workspace has a different owner"));
        }
        let address = wosy_protocol::Identity(key);
        self.roots.insert((owner, address), root);
        Ok(address)
    }

    /// Check both the original registration and the still-addressed
    /// directory before constructing the ordinary compiler producer.
    pub fn open<E: crate::project_session::Engines>(
        &self, local_peer: u32, workspace: wosy_protocol::Identity, cache: &crate::local::LocalCache,
        settings: &ProjectRegistration, engines: impl FnOnce(&Path) -> io::Result<E>,
    ) -> io::Result<Option<RegisteredWorkspace<crate::project_session::ProjectSession<E>>>> {
        let Some(saved) = self.roots.get(&(local_peer, workspace)) else { return Ok(None); };
        let (root, key) = wosy_project::compilation_selection::local_workspace_identity(saved)?;
        if key != workspace.0 || root != *saved || fs::symlink_metadata(&root)?.uid() != local_peer {
            return Ok(None);
        }
        let language = crate::source_metadata::LanguageAuthority::new(settings.schema, settings.language_version.clone())
            .map_err(io::Error::other)?;
        let producers = crate::project_session::ProjectSession::new(
            &root, Arc::clone(&cache.cas), engines(&root)?, language, settings.max_ir_bytes, settings.max_witness_bytes,
        ).map_err(io::Error::other)?;
        let grants = WorkspaceGrants::new(Retainer::from_authenticated(key),
            settings.lease_ttl, settings.schema, settings.prepare_producer)?;
        Ok(Some(RegisteredWorkspace { grants, producers }))
    }
}

pub struct ProjectRegistration {
    pub lease_ttl: Duration,
    pub schema: ProducerSchema,
    pub language_version: String,
    pub prepare_producer: [u8; 32],
    pub max_ir_bytes: u64,
    pub max_witness_bytes: u64,
}

impl LocalPeer {
    pub async fn serve<P>(
        self,
        cache: &crate::local::LocalCache,
        max_payload: usize,
        idle: Duration,
        authorize: impl FnOnce(u32, wosy_protocol::Identity) -> io::Result<Option<RegisteredWorkspace<P>>>,
        working_bytes: impl FnMut(&wosy_protocol::Request, usize) -> Option<usize>,
        record_error: impl FnMut(&crate::graph::Error),
    ) -> io::Result<()>
    where P: crate::session::CompilerProducers + Send + 'static,
    {
        use bytes::Bytes;
        use futures_util::{SinkExt, StreamExt};
        use wosy_protocol::{decode, encode, Envelope, Request, Response, PROTOCOL_VERSION};
        let LocalPeer { stream, uid, connection_budget: _connection } = self;
        let mut stream = crate::transport::frames(stream, max_payload);
        let Some(initial) = tokio::time::timeout(idle, stream.next()).await
            .map_err(|_| io::Error::new(io::ErrorKind::TimedOut, "workspace negotiation expired"))?
        else { return Ok(()); };
        let initial = decode::<Request>(&initial?)?;
        let Request::OpenWorkspace { workspace } = initial.body else {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "first daemon message must select a registered workspace"));
        };
        let registration = authorize(uid, workspace)?;
        let body = if registration.is_some() { Response::WorkspaceAccepted { workspace } }
            else { Response::Failed { message: "workspace is not registered for this daemon".into() } };
        stream.send(Bytes::from(encode(&Envelope { version: PROTOCOL_VERSION, request: initial.request, body })?)).await?;
        let Some(registered) = registration else { return Ok(()); };
        let session = crate::session::Session::new(
            Arc::clone(&cache.graph), registered.grants.workspace, registered.producers,
        );
        crate::transport::serve_registered(
            stream, max_payload, idle, session, Arc::clone(&cache.cas), &cache.storage,
            working_bytes, || registered.grants.scope(), record_error,
        ).await
    }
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
        let mut exclusive = owner_lock(cache_root, metadata.uid())?;
        let address = cache_root.join("daemon.sock");
        if let Ok(existing) = fs::symlink_metadata(&address) {
            let mut recorded = Vec::new();
            (&mut exclusive).take(512).read_to_end(&mut recorded)?;
            let record: OwnedSocket = serde_json::from_slice(&recorded).map_err(|_| {
                io::Error::new(io::ErrorKind::AddrInUse, "existing endpoint has no matching daemon ownership record")
            })?;
            if !existing.file_type().is_socket() || OwnedSocket::of(&existing) != record
                || record.uid != metadata.uid()
            {
                return Err(io::Error::new(io::ErrorKind::AddrInUse, "existing endpoint belongs to another owner"));
            }
            // Acquiring the process lock proved no registered daemon still
            // owns this exact socket. Never remove a different endpoint.
            fs::remove_file(&address)?;
        }
        let listener = UnixListener::bind(&address)?;
        let file = fs::symlink_metadata(&address)?;
        if !file.file_type().is_socket() || file.uid() != metadata.uid() {
            return Err(io::Error::new(io::ErrorKind::PermissionDenied, "daemon socket does not belong to the selected cache owner"));
        }
        let mut host = Self {
            listener, address, owner_uid: metadata.uid(), bound: (file.dev(), file.ino()),
            connections: Arc::new(Semaphore::new(connections.get())), _exclusive_owner: exclusive,
        };
        host._exclusive_owner.seek(SeekFrom::Start(0))?;
        host._exclusive_owner.set_len(0)?;
        serde_json::to_writer(&mut host._exclusive_owner, &OwnedSocket::of(&file)).map_err(io::Error::other)?;
        host._exclusive_owner.flush()?;
        host._exclusive_owner.sync_all()?;
        fs::File::open(cache_root)?.sync_all()?;
        Ok(host)
    }

    pub async fn accept(&self) -> io::Result<Option<LocalPeer>> {
        let slot = Arc::clone(&self.connections).acquire_owned().await.map_err(io::Error::other)?;
        let (stream, _) = self.listener.accept().await?;
        let uid = stream.peer_cred()?.uid();
        if uid != self.owner_uid { return Ok(None); }
        Ok(Some(LocalPeer { stream, uid, connection_budget: slot }))
    }
}

#[derive(serde::Deserialize, serde::Serialize, PartialEq, Eq)]
struct OwnedSocket { uid: u32, device: u64, inode: u64 }

impl OwnedSocket {
    fn of(metadata: &fs::Metadata) -> Self {
        Self { uid: metadata.uid(), device: metadata.dev(), inode: metadata.ino() }
    }
}

fn owner_lock(root: &Path, expected_uid: u32) -> io::Result<fs::File> {
    let path = root.join("daemon.lock");
    let lock = fs::OpenOptions::new().read(true).write(true).create(true).truncate(false).mode(0o600).open(&path)?;
    let metadata = lock.metadata()?;
    let entry = fs::symlink_metadata(&path)?;
    if !entry.is_file() || !metadata.is_file() || metadata.uid() != expected_uid
        || metadata.mode() & 0o077 != 0 || OwnedSocket::of(&entry) != OwnedSocket::of(&metadata)
    {
        return Err(io::Error::new(io::ErrorKind::PermissionDenied, "invalid local daemon ownership record"));
    }
    lock.try_lock().map_err(io::Error::other)?;
    Ok(lock)
}

/// Native daemon lifecycle over a registered project catalog and installed
/// compiler engines. Merely compiling this module does not start a service.
pub struct LocalDaemon {
    host: UnixHost,
    cache: crate::local::LocalCache,
    registry: ProjectRegistry,
    registration: ProjectRegistration,
    max_payload: usize,
    idle: Duration,
}

impl LocalDaemon {
    pub async fn start(
        cache_root: &Path, storage: crate::local::Settings, registry: ProjectRegistry,
        registration: ProjectRegistration, connections: NonZeroUsize, max_payload: usize, idle: Duration,
    ) -> Result<Self, crate::graph::Error> {
        if !cache_root.is_absolute() || max_payload <= 256 || idle.is_zero() {
            return Err(crate::graph::Error::Invalid("invalid registered native daemon configuration"));
        }
        // Validate before opening storage or the service endpoint.
        crate::source_metadata::LanguageAuthority::new(registration.schema, registration.language_version.clone())?;
        crate::local::private_directory(cache_root)?;
        let host = UnixHost::bind(cache_root, connections)?;
        let now = crate::project_session::now_unix_millis()?;
        let cache = crate::local::LocalCache::start(cache_root, storage, now).await?;
        Ok(Self { host, cache, registry, registration, max_payload, idle })
    }

    /// Drive the registered session host on one reactor. A broken peer is
    /// reported without dropping other sessions; a listener failure ends the
    /// supervisor. Dropping this future closes all accepted streams.
    pub async fn run_until<E, Shutdown>(
        &self,
        shutdown: Shutdown,
        engines: impl Fn(&Path) -> io::Result<E>,
        working_bytes: impl Fn(&wosy_protocol::Request, usize) -> Option<usize>,
        record_graph_error: impl Fn(&crate::graph::Error),
        mut record_peer_error: impl FnMut(io::Error),
    ) -> io::Result<()>
    where
        E: crate::project_session::Engines + Send + 'static,
        Shutdown: std::future::Future<Output = ()>,
    {
        use futures_util::{stream::FuturesUnordered, StreamExt};

        let mut sessions = FuturesUnordered::new();
        tokio::pin!(shutdown);
        loop {
            tokio::select! {
                biased;
                _ = &mut shutdown => return Ok(()),
                outcome = sessions.next(), if !sessions.is_empty() => {
                    if let Some(Err(error)) = outcome {
                        record_peer_error(error);
                    }
                }
                accepted = self.accept() => match accepted {
                    Ok(Some(peer)) => sessions.push(self.serve(
                        peer, &engines, &working_bytes, &record_graph_error,
                    )),
                    Ok(None) => {}
                    Err(error) if matches!(error.kind(), io::ErrorKind::Interrupted | io::ErrorKind::ConnectionAborted) => {
                        record_peer_error(error);
                    }
                    Err(error) => return Err(error),
                }
            }
        }
    }

    /// Split acceptance and serving so the supervisor may serve several
    /// clients while the host's configured semaphore enforces capacity.
    pub async fn accept(&self) -> io::Result<Option<LocalPeer>> { self.host.accept().await }

    pub async fn serve<E: crate::project_session::Engines + Send + 'static>(
        &self, peer: LocalPeer, engines: impl FnOnce(&Path) -> io::Result<E>,
        working_bytes: impl FnMut(&wosy_protocol::Request, usize) -> Option<usize>,
        record_error: impl FnMut(&crate::graph::Error),
    ) -> io::Result<()> {
        peer.serve(&self.cache, self.max_payload, self.idle, |uid, workspace| {
            self.registry.open(uid, workspace, &self.cache, &self.registration, engines)
        }, working_bytes, record_error).await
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
