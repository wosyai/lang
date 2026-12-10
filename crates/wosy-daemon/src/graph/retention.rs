use super::{load, read_root, Error, GraphRead, GraphStore, SnapshotId};
use serde::{Deserialize, Serialize};
use std::{collections::{BTreeMap, BTreeSet}, fs::{self, File, OpenOptions}, io::{self, Read, Seek, SeekFrom, Write}, path::{Path, PathBuf}, sync::{Mutex, atomic::{AtomicU64, Ordering}}};
use surrealkv::{Durability, LSMIterator, Mode, Transaction};

pub(super) const LEASE: u8 = 8;
pub(super) const PIN: u8 = 9;
const AUTHORITY: u8 = 12;

pub(crate) enum PinUpdate { Retained, Missing, Changed(Option<SnapshotId>) }

pub(crate) fn explicit_pin_name(name: &str) -> bool {
    !name.is_empty() && !name.starts_with("automatic/") && !name.starts_with("artifact/")
        && !name.chars().any(char::is_control)
}
// Most recent deadline first within the exact root's prefix. Pins have
// permanent retention, separate from permission checks for any principal.
const ROOT_RETAINER: u8 = 17;
const LEASE_DEADLINE: u8 = 18;
const COMPTIME_DRAFT_RECEIPT: u8 = 23;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct BlobId(pub(super) [u8; 32]);

impl BlobId {
    pub fn wire(self) -> wosy_protocol::Identity { wosy_protocol::Identity(self.0) }
    pub(super) fn from_digest(bytes: [u8; 32]) -> Self { Self(bytes) }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Retainer([u8; 32]);

impl Retainer {
    /// Daemon-authenticated owner; not a field accepted from the wire.
    pub fn from_authenticated(bytes: [u8; 32]) -> Self { Self(bytes) }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct LeaseId(pub [u8; 32]);

#[derive(Clone, Copy, Debug)]
pub struct LeaseGrant {
    pub principal: Retainer,
    pub lease: LeaseId,
    /// Host-selected expiration; this is never assigned by the wire decoder.
    pub expires_unix_millis: u64,
}

#[derive(Serialize, Deserialize)]
pub(super) struct Lease {
    pub(super) root: SnapshotId,
    pub(super) expires_unix_millis: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    comptime_draft: Option<SnapshotId>,
}

pub struct CasStore {
    directory: PathBuf,
    owner: [u8; 32],
    uploads: Mutex<BTreeMap<BlobId, usize>>,
    scan: Mutex<Option<fs::ReadDir>>,
}

/// Retains CAS bytes between import and publication, including while a
/// scheduler blocks on another phase.
pub struct UploadedBlob<'a> {
    cas: &'a CasStore,
    id: BlobId,
    total_bytes: u64,
}

impl UploadedBlob<'_> {
    pub fn id(&self) -> BlobId { self.id }
    pub fn total_bytes(&self) -> u64 { self.total_bytes }
    pub(crate) fn belongs_to(&self, cas: &CasStore) -> bool { std::ptr::eq(self.cas, cas) }
}

struct DigestWriter<'a> {
    output: &'a mut File,
    hash: blake3::Hasher,
    total: u64,
    maximum: u64,
}
impl Write for DigestWriter<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let count = u64::try_from(bytes.len()).map_err(io::Error::other)?;
        if self.total.checked_add(count).is_none_or(|next| next > self.maximum) {
            return Err(io::Error::other("generated object exceeds the selected CAS byte budget"));
        }
        let written = self.output.write(bytes)?;
        self.hash.update(&bytes[..written]);
        self.total += written as u64;
        Ok(written)
    }
    fn flush(&mut self) -> io::Result<()> { self.output.flush() }
}

impl Drop for UploadedBlob<'_> {
    fn drop(&mut self) {
        let mut uploads = self.cas.uploads.lock().unwrap_or_else(|err| err.into_inner());
        if let Some(active) = uploads.get_mut(&self.id) {
            *active -= 1;
            if *active == 0 { uploads.remove(&self.id); }
        }
    }
}

impl CasStore {
    pub fn open(path: &Path, graph: &GraphStore) -> io::Result<Self> {
        use std::io::ErrorKind;
        fs::create_dir_all(path)?;
        let own = path.join(".wosy-cas-owner");
        match fs::symlink_metadata(&own) {
            Ok(metadata) if metadata.file_type().is_file() && metadata.len() == 32 => {
                if fs::read(&own)?.as_slice() != graph.instance {
                    return Err(io::Error::new(ErrorKind::InvalidData, "CAS belongs to a different graph"));
                }
            }
            Ok(_) => return Err(io::Error::new(ErrorKind::InvalidData, "invalid CAS owner marker")),
            Err(error) if error.kind() == ErrorKind::NotFound => {
                if fs::read_dir(path)?.next().is_some() {
                    return Err(io::Error::new(ErrorKind::InvalidData, "refusing to adopt a nonempty unowned CAS"));
                }
                let mut file = OpenOptions::new().write(true).create_new(true).open(&own)?;
                file.write_all(&graph.instance)?;
                file.sync_all()?;
                #[cfg(unix)]
                File::open(path)?.sync_all()?;
            }
            Err(error) => return Err(error),
        }
        Ok(Self { directory: path.to_path_buf(), owner: graph.instance, uploads: Mutex::new(BTreeMap::new()), scan: Mutex::new(None) })
    }

    pub(crate) fn check_owner(&self, graph: &GraphStore) -> Result<(), Error> {
        if self.owner == graph.instance { Ok(()) }
        else { Err(Error::Invalid("CAS is not owned by the selected compiler graph")) }
    }

    fn path(&self, id: BlobId) -> PathBuf {
        self.directory.join(blake3::Hash::from_bytes(id.0).to_hex().as_str())
    }

    /// Stage privately in the destination directory, then install atomically
    /// without replacing an equal, already published blob.
    pub fn import(&self, mut source: impl Read) -> Result<UploadedBlob<'_>, Error> {
        self.import_generated(u64::MAX, |destination| io::copy(&mut source, destination).map(|_| ()))
    }

    /// Write canonical compiler output directly into staging, without
    /// building a second complete in-memory representation for hashing.
    pub fn import_generated(
        &self, maximum_bytes: u64, generate: impl FnOnce(&mut dyn Write) -> io::Result<()>,
    ) -> Result<UploadedBlob<'_>, Error> {
        static SERIAL: AtomicU64 = AtomicU64::new(0);
        let seq = SERIAL.fetch_add(1, Ordering::Relaxed);
        let temp = self.directory.join(format!(".incoming-{}-{seq}", std::process::id()));
        let mut file = OpenOptions::new().write(true).create_new(true).open(&temp)?;
        let result = (|| -> io::Result<UploadedBlob<'_>> {
            let mut output = DigestWriter {
                output: &mut file, hash: blake3::Hasher::new(), total: 0, maximum: maximum_bytes,
            };
            generate(&mut output)?;
            output.flush()?;
            let id = BlobId(*output.hash.finalize().as_bytes());
            let total_bytes = output.total;
            // SurrealKV may make a graph root durable independently of
            // the blob filesystem. Never let that root precede the bytes
            // and directory entry it claims to retain.
            file.sync_all()?;
            let mut uploads = self.uploads.lock().map_err(|_| io::Error::other("CAS retention lock poisoned"))?;
            match fs::hard_link(&temp, self.path(id)) {
                Ok(()) => {}
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists => self.verify(id, true)?,
                Err(err) => return Err(err),
            }
            self.sync_directory()?;
            *uploads.entry(id).or_default() += 1;
            Ok(UploadedBlob { cas: self, id, total_bytes })
        })();
        drop(file);
        let removed = fs::remove_file(&temp);
        match result {
            Ok(id) => { removed?; Ok(id) }
            Err(err) => Err(err.into()),
        }
    }

    pub fn verify_blob(&self, id: BlobId) -> io::Result<()> { self.verify(id, false) }

    pub(crate) fn read_chunk(&self, id: BlobId, offset: u64, size: usize, expected: u64) -> io::Result<Vec<u8>> {
        let path = self.path(id);
        let info = fs::symlink_metadata(&path)?;
        if !info.file_type().is_file() || info.len() != expected || offset > expected {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "partition blob length or offset mismatch"));
        }
        let mut file = File::open(path)?;
        let count = (expected - offset).min(size as u64) as usize;
        file.seek(SeekFrom::Start(offset))?;
        let mut bytes = vec![0; count];
        file.read_exact(&mut bytes)?;
        Ok(bytes)
    }


    pub(super) fn sweep(
        &self, max_deletions: usize, max_visits: usize,
        mut is_referenced: impl FnMut(BlobId) -> Result<bool, Error>,
    ) -> Result<usize, Error> {
        if max_deletions == 0 || max_visits == 0 { return Ok(0); }
        let mut scan = self.scan.lock().map_err(|_| io::Error::other("CAS scan lock poisoned"))?;
        if scan.is_none() { *scan = Some(fs::read_dir(&self.directory)?); }
        let uploads = self.uploads.lock().map_err(|_| io::Error::other("CAS retention lock poisoned"))?;
        let mut removed = 0;
        for _ in 0..max_visits {
            let Some(entry) = scan.as_mut().and_then(Iterator::next) else {
                *scan = None;
                break;
            };
            let entry = entry?;
            let name = entry.file_name();
            let Some(name) = name.to_str() else { continue; };
            let Ok(hash) = blake3::Hash::from_hex(name) else { continue; };
            if hash.to_hex().as_str() != name || !entry.file_type()?.is_file() { continue; }
            let id = BlobId(*hash.as_bytes());
            if !uploads.contains_key(&id) && !is_referenced(id)? {
                fs::remove_file(entry.path())?;
                removed += 1;
                if removed == max_deletions { break; }
            }
        }
        Ok(removed)
    }

    fn verify(&self, id: BlobId, sync: bool) -> io::Result<()> {
        let path = self.path(id);
        if !fs::symlink_metadata(&path)?.file_type().is_file() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "CAS value is not a plain file"));
        }
        let mut file = File::open(path)?;
        let mut hash = blake3::Hasher::new();
        let mut buf = [0u8; 64 * 1024];
        loop {
            let count = file.read(&mut buf)?;
            if count == 0 { break; }
            hash.update(&buf[..count]);
        }
        if hash.finalize().as_bytes() != &id.0 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "CAS digest mismatch"));
        }
        if sync { file.sync_all()?; }
        Ok(())
    }

    fn sync_directory(&self) -> io::Result<()> {
        File::open(&self.directory)?.sync_all()?;
        if let Some(parent) = self.directory.parent().filter(|p| !p.as_os_str().is_empty()) {
            File::open(parent)?.sync_all()?;
        }
        Ok(())
    }
}

fn owner_prefix(namespace: u8, owner: Retainer) -> Vec<u8> {
    let mut key = vec![namespace];
    key.extend_from_slice(&owner.0);
    key
}
fn retained_key(namespace: u8, owner: Retainer, name: &[u8]) -> Vec<u8> {
    let mut key = owner_prefix(namespace, owner);
    key.extend_from_slice(name);
    key
}

fn authority_prefix(principal: Retainer, root: SnapshotId) -> Vec<u8> {
    let mut key = owner_prefix(AUTHORITY, principal);
    key.extend_from_slice(&(root.0).0);
    key
}

fn authority_key(principal: Retainer, root: SnapshotId, namespace: u8, name: &[u8]) -> Vec<u8> {
    let mut key = authority_prefix(principal, root);
    key.push(namespace);
    key.extend_from_slice(name);
    key
}

pub(super) fn recorded_authority(root: SnapshotId, record_key: &[u8]) -> Result<Vec<u8>, Error> {
    let principal = Retainer(record_key.get(1..33).and_then(|bytes| bytes.try_into().ok())
        .ok_or(Error::Invalid("invalid retention owner index"))?);
    let namespace = record_key[0];
    if !matches!(namespace, LEASE | PIN) { return Err(Error::Invalid("invalid retention namespace")); }
    Ok(authority_key(principal, root, namespace, &record_key[33..]))
}

fn root_retainer(root: SnapshotId, deadline: u64, record: &[u8]) -> Vec<u8> {
    let mut index = super::key(ROOT_RETAINER, root.0);
    index.push(if record.first() == Some(&PIN) { 0 } else { 1 });
    index.extend_from_slice(&(!deadline).to_be_bytes());
    index.extend_from_slice(record);
    index
}
fn lease_deadline(deadline: u64, record: &[u8]) -> Vec<u8> {
    let mut index = vec![LEASE_DEADLINE];
    index.extend_from_slice(&deadline.to_be_bytes());
    index.extend_from_slice(record);
    index
}

pub(super) fn root_retained(tx: &Transaction, root: SnapshotId, now: u64) -> Result<bool, Error> {
    let begin = super::key(ROOT_RETAINER, root.0);
    let end = super::prefix_end(&begin);
    let mut scan = tx.range(begin, end)?;
    scan.seek_first()?;
    if !scan.valid() { return Ok(false); }
    let first = scan.key().user_key();
    match first.get(42) {
        Some(&PIN) => Ok(true),
        Some(&LEASE) => {
            let descending = u64::from_be_bytes(first[34..42].try_into()
                .map_err(|_| Error::Invalid("root lease has no indexed expiration"))?);
            Ok(!descending > now)
        }
        _ => Err(Error::Invalid("root retention index has unknown record type")),
    }
}

fn comptime_draft_receipt(principal: Retainer, draft: SnapshotId) -> Vec<u8> {
    retained_key(COMPTIME_DRAFT_RECEIPT, principal, &draft.0.0)
}

pub(super) fn read_comptime_draft_receipt(
    tx: &Transaction, principal: Retainer, draft: SnapshotId, now: u64,
) -> Result<Option<SnapshotId>, Error> {
    let Some(record) = tx.get(comptime_draft_receipt(principal, draft))? else { return Ok(None); };
    // The index is not a grant; it must resolve a live lease of the exact
    // authenticated workspace, and cannot revive an expired result.
    if record.len() != 65 || record[0] != LEASE || record[1..33] != principal.0 {
        return Err(Error::Invalid("invalid comptime draft resume record"));
    }
    let Some(stored) = tx.get(&record)? else { return Err(Error::Invalid("indexed draft lease is missing")); };
    let lease: Lease = serde_json::from_slice(&stored)?;
    if lease.comptime_draft != Some(draft) {
        return Err(Error::Invalid("indexed lease belongs to a different comptime draft"));
    }
    if lease.expires_unix_millis <= now || !has_authority(tx, lease.root, principal, now)? { return Ok(None); }
    Ok(Some(lease.root))
}

pub(super) fn remove_lease(
    tx: &mut Transaction, record: &[u8], lease: &Lease,
) -> Result<(), Error> {
    if let Some(draft) = lease.comptime_draft {
        let bytes: [u8; 32] = record.get(1..33).and_then(|bytes| bytes.try_into().ok())
            .ok_or(Error::Invalid("draft lease has no authenticated principal"))?;
        let index = comptime_draft_receipt(Retainer(bytes), draft);
        if tx.get_for_update(&index)?.as_deref() == Some(record) { tx.delete(index)?; }
    }
    tx.delete(recorded_authority(lease.root, record)?)?;
    tx.delete(root_retainer(lease.root, lease.expires_unix_millis, record))?;
    tx.delete(lease_deadline(lease.expires_unix_millis, record))?;
    tx.delete(record.to_vec())?;
    Ok(())
}

pub(super) fn expire_lease_batch(
    tx: &mut Transaction, now: u64, maximum: usize,
) -> Result<usize, Error> {
    let mut end = vec![LEASE_DEADLINE];
    end.extend_from_slice(&now.to_be_bytes());
    let end = super::prefix_end(&end);
    let candidates = {
        let mut scan = tx.range(vec![LEASE_DEADLINE], end)?;
        let mut keys = Vec::new();
        scan.seek_first()?;
        while scan.valid() && keys.len() < maximum {
            let key = scan.key().user_key();
            if key.get(9) != Some(&LEASE) {
                return Err(Error::Invalid("expiration index is not a lease"));
            }
            keys.push(key.to_vec());
            scan.next()?;
        }
        keys
    };
    for index in &candidates {
        let record = &index[9..];
        let bytes = tx.get(record)?.ok_or(Error::Invalid("indexed lease record is missing"))?;
        let lease: Lease = serde_json::from_slice(&bytes)?;
        if lease.expires_unix_millis > now || *index != lease_deadline(lease.expires_unix_millis, record) {
            return Err(Error::Invalid("expiration index disagrees with its lease"));
        }
        remove_lease(tx, record, &lease)?;
    }
    Ok(candidates.len())
}

pub(super) fn write_lease(tx: &mut Transaction, grant: LeaseGrant, root: SnapshotId) -> Result<(), Error> {
    write_lease_with_draft(tx, grant, root, None)
}

pub(super) fn write_lease_with_draft(
    tx: &mut Transaction, grant: LeaseGrant, root: SnapshotId, draft: Option<SnapshotId>,
) -> Result<(), Error> {
    let mut comptime_draft = draft;
    let key = retained_key(LEASE, grant.principal, &grant.lease.0);
    let mut expires_unix_millis = grant.expires_unix_millis;
    if let Some(bytes) = tx.get_for_update(&key)? {
        let recorded: Lease = serde_json::from_slice(&bytes)?;
        if recorded.root != root { return Err(Error::Invalid("one lease cannot be attached to different graph roots")); }
        if comptime_draft.is_some() && comptime_draft != recorded.comptime_draft {
            return Err(Error::Invalid("a retained lease cannot change its originating typed draft"));
        }
        comptime_draft = recorded.comptime_draft;
        expires_unix_millis = expires_unix_millis.max(recorded.expires_unix_millis);
        if expires_unix_millis != recorded.expires_unix_millis {
            tx.delete(root_retainer(root, recorded.expires_unix_millis, &key))?;
            tx.delete(lease_deadline(recorded.expires_unix_millis, &key))?;
        }
    }
    tx.set(root_retainer(root, expires_unix_millis, &key), Vec::new())?;
    tx.set(lease_deadline(expires_unix_millis, &key), Vec::new())?;
    if let Some(draft) = draft {
        tx.set(comptime_draft_receipt(grant.principal, draft), key.clone())?;
    }
    tx.set(key, serde_json::to_vec(&Lease { root, expires_unix_millis, comptime_draft })?)?;
    tx.set(authority_key(grant.principal, root, LEASE, &grant.lease.0), expires_unix_millis.to_be_bytes().to_vec())?;
    Ok(())
}

pub(super) fn has_authority(
    tx: &Transaction, root: SnapshotId, principal: Retainer, now_unix_millis: u64,
) -> Result<bool, Error> {
    let start = authority_prefix(principal, root);
    let end = super::prefix_end(&start);
    let mut scan = tx.range(start, end)?;
    scan.seek_first()?;
    while scan.valid() {
        let key = scan.key().user_key();
        match key.get(65) {
            Some(&PIN) => return Ok(true),
            Some(&LEASE) => {
                let deadline = u64::from_be_bytes(scan.value()?.try_into()
                    .map_err(|_| Error::Invalid("invalid lease expiration index"))?);
                if deadline > now_unix_millis { return Ok(true); }
            }
            _ => return Err(Error::Invalid("invalid root authority index")),
        }
        scan.next()?;
    }
    Ok(false)
}

impl GraphRead<'_> {
    pub(crate) fn matches_grant(&self, grant: LeaseGrant, now: u64) -> Result<bool, Error> {
        let key = retained_key(LEASE, grant.principal, &grant.lease.0);
        let Some(bytes) = self.tx.get(key)? else { return Ok(false); };
        let lease: Lease = serde_json::from_slice(&bytes)?;
        Ok(lease.root.0 == self.root && lease.expires_unix_millis >= grant.expires_unix_millis
            && lease.expires_unix_millis > now)
    }
}

impl GraphStore {
    /// Authorization of the workspace root and expiration policy belong to the daemon.
    pub async fn renew_lease(
        &self, principal: Retainer, lease: LeaseId, root: SnapshotId, expires_unix_millis: u64,
    ) -> Result<(), Error> {
        let _publication = self.publication.read().await;
        loop {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            if read_root(&tx, root)?.is_none() { return Err(Error::Missing(root.0)); }
            write_lease(&mut tx, LeaseGrant { principal, lease, expires_unix_millis }, root)?;
            match tx.commit().await {
                Ok(()) => return Ok(()),
                Err(surrealkv::Error::TransactionWriteConflict | surrealkv::Error::TransactionRetry) => continue,
                Err(err) => return Err(err.into()),
            }
        }
    }

    pub(crate) async fn renew_selected(
        &self, principal: Retainer, lease: LeaseId, root: wosy_protocol::Identity,
        now: u64, expires: u64,
    ) -> Result<bool, Error> {
        if expires <= now { return Err(Error::Invalid("requested renewal has no positive duration")); }
        let root = SnapshotId(super::NodeId(root.0));
        let _publication = self.publication.read().await;
        let key = retained_key(LEASE, principal, &lease.0);
        loop {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            let Some(bytes) = tx.get_for_update(&key)? else { return Ok(false); };
            let active: Lease = serde_json::from_slice(&bytes)?;
            if active.root != root || active.expires_unix_millis <= now || read_root(&tx, root)?.is_none() {
                return Ok(false);
            }
            let expires_unix_millis = expires.max(active.expires_unix_millis);
            write_lease(&mut tx, LeaseGrant { principal, lease, expires_unix_millis }, root)?;
            match tx.commit().await {
                Ok(()) => return Ok(true),
                Err(surrealkv::Error::TransactionWriteConflict | surrealkv::Error::TransactionRetry) => continue,
                Err(err) => return Err(err.into()),
            }
        }
    }

    /// Every referenced filesystem blob and the previously visible WAL are
    /// synchronized before acknowledging the pin. Uses the storage worker.
    pub async fn confirm_pin(
        &self, principal: Retainer, name: &str, root: SnapshotId, cas: &CasStore,
    ) -> Result<(), Error> {
        self.confirm_pin_inner(principal, name, Some(root), cas, None, None).await.map(|_| ())
    }

    pub(crate) async fn pin_selected(
        &self, principal: Retainer, name: &str, root: wosy_protocol::Identity, cas: &CasStore, now: u64,
    ) -> Result<bool, Error> {
        Ok(matches!(self.confirm_pin_inner(principal, name, Some(SnapshotId(super::NodeId(root.0))),
            cas, Some(now), None).await?, PinUpdate::Retained))
    }

    pub(crate) async fn set_automatic_pin(
        &self, principal: Retainer, slot: &wosy_protocol::AutomaticPin,
        previous: Option<wosy_protocol::Identity>, root: Option<wosy_protocol::Identity>,
        cas: &CasStore, now: u64,
    ) -> Result<PinUpdate, Error> {
        let (prefix, component) = match slot {
            wosy_protocol::AutomaticPin::LatestBuild { branch } => ("branch", branch),
            wosy_protocol::AutomaticPin::DirtyWorktree { worktree } => ("dirty", worktree),
        };
        if component.is_empty() || component.len() > 1024 || component.chars().any(char::is_control) {
            return Err(Error::Invalid("invalid automatic pin selector"));
        }
        let name = format!("automatic/{prefix}/{component}");
        let snapshot = |id: wosy_protocol::Identity| SnapshotId(super::NodeId(id.0));
        self.confirm_pin_inner(principal, &name, root.map(snapshot), cas, Some(now),
            Some((previous.map(snapshot), prefix == "branch"))).await
    }

    async fn confirm_pin_inner(
        &self, principal: Retainer, name: &str, root: Option<SnapshotId>, cas: &CasStore,
        authority_at: Option<u64>, compare: Option<(Option<SnapshotId>, bool)>,
    ) -> Result<PinUpdate, Error> {
        cas.check_owner(self)?;
        if name.is_empty() { return Err(Error::Invalid("pin name is empty")); }
        let _publication = self.publication.read().await;
        let key = retained_key(PIN, principal, name.as_bytes());
        loop {
            let mut tx = self.tree.begin()?.with_durability(Durability::Immediate);
            let previous: Option<SnapshotId> = tx.get_for_update(&key)?
                .as_deref().map(serde_json::from_slice).transpose()?;
            if compare.is_some_and(|(expected, _)| expected != previous) {
                return Ok(PinUpdate::Changed(previous));
            }
            if previous == root {
                // This exact immutable closure already had a durable pin.
                // Do not scan/re-hash its CAS blobs on a no-op Build.
                if let Some(root) = root {
                    if read_root(&tx, root)?.is_none()
                        || tx.get(authority_key(principal, root, PIN, name.as_bytes()))?.is_none()
                    {
                        return Err(Error::Invalid("unchanged pin lost its durable root or authority"));
                    }
                }
                return Ok(PinUpdate::Retained);
            }
            if let Some(root) = root {
                if let Some(now) = authority_at {
                    if !has_authority(&tx, root, principal, now)? { return Ok(PinUpdate::Missing); }
                }
                let selected = read_root(&tx, root)?.ok_or(Error::Missing(root.0))?;
                if compare.is_some_and(|(_, require_build)| require_build) {
                    let selected: super::Snapshot = serde_json::from_slice(selected.data())?;
                    let build = selected.roots.get(&super::RootKind::Build)
                        .ok_or(Error::Invalid("latest compiled branch pin needs a Build result"))?;
                    let node = load(&tx, *build)?;
                    if node.kind() != super::NodeKind::Build {
                        return Err(Error::Invalid("compiled branch pin does not select a Build node"));
                    }
                    let (producer, result): (crate::projection::Producer, crate::projection::BuildRecord) =
                        serde_json::from_slice(node.data())?;
                    if !matches!(producer, crate::projection::Producer::Build { .. })
                        || result.outcome != wosy_protocol::Outcome::Accepted || result.artifacts.is_empty()
                    {
                        return Err(Error::Invalid("latest compiled branch pin needs a successful Build"));
                    }
                }
                let mut pending = vec![root.0];
                let mut visited = BTreeSet::new();
                let mut blobs = BTreeSet::new();
                while let Some(id) = pending.pop() {
                    if visited.insert(id) {
                        let node = load(&tx, id)?;
                        blobs.extend(node.blobs);
                        pending.extend(node.edges.into_iter().map(|edge| edge.to));
                    }
                }
                for &blob in &blobs { cas.verify(blob, true)?; }
                if !blobs.is_empty() { cas.sync_directory()?; }
                self.tree.flush_wal(true)?;
                tx.set(root_retainer(root, u64::MAX, &key), Vec::new())?;
                tx.set(key.clone(), serde_json::to_vec(&root)?)?;
                tx.set(authority_key(principal, root, PIN, name.as_bytes()), Vec::new())?;
            } else {
                tx.delete(key.clone())?;
            }
            if let Some(previous) = previous.filter(|previous| Some(*previous) != root) {
                tx.delete(authority_key(principal, previous, PIN, name.as_bytes()))?;
                tx.delete(root_retainer(previous, u64::MAX, &key))?;
            }
            match tx.commit().await {
                Ok(()) => return Ok(PinUpdate::Retained),
                Err(surrealkv::Error::TransactionWriteConflict | surrealkv::Error::TransactionRetry) => continue,
                Err(err) => return Err(err.into()),
            }
        }
    }

    pub async fn unpin(&self, principal: Retainer, name: &str) -> Result<(), Error> {
        let _publication = self.publication.read().await;
        let key = retained_key(PIN, principal, name.as_bytes());
        loop {
            let mut tx = self.tree.begin()?.with_durability(Durability::Immediate);
            if let Some(bytes) = tx.get_for_update(&key)? {
                let previous: SnapshotId = serde_json::from_slice(&bytes)?;
                tx.delete(authority_key(principal, previous, PIN, name.as_bytes()))?;
                tx.delete(root_retainer(previous, u64::MAX, &key))?;
            }
            tx.delete(key.clone())?;
            match tx.commit().await {
                Ok(()) => return Ok(()),
                Err(surrealkv::Error::TransactionWriteConflict | surrealkv::Error::TransactionRetry) => continue,
                Err(err) => return Err(err.into()),
            }
        }
    }

    pub fn pins(&self, principal: Retainer) -> Result<Vec<(String, SnapshotId)>, Error> {
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        let start = owner_prefix(PIN, principal);
        let end = super::prefix_end(&start);
        let mut results = Vec::new();
        let mut scan = tx.range(start, end)?;
        scan.seek_first()?;
        while scan.valid() {
            let key = scan.key().user_key();
            let name = key.get(33..).and_then(|tail| std::str::from_utf8(tail).ok())
                .ok_or(Error::Invalid("pin name encoding"))?;
            results.push((name.to_owned(), serde_json::from_slice(&scan.value()?)?));
            scan.next()?;
        }
        Ok(results)
    }
}
