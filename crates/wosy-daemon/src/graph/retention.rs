use super::{load, read_root, Error, GraphStore, SnapshotId};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeSet, fs::{self, File, OpenOptions}, io::{self, Read, Write}, path::{Path, PathBuf}, sync::atomic::{AtomicU64, Ordering}};
use surrealkv::{Durability, LSMIterator, Mode};

pub(super) const LEASE: u8 = 8;
pub(super) const PIN: u8 = 9;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct BlobId(pub(super) [u8; 32]);

impl BlobId {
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

#[derive(Serialize, Deserialize)]
pub(super) struct Lease {
    pub(super) root: SnapshotId,
    pub(super) expires_unix_millis: u64,
}

pub struct CasStore {
    directory: PathBuf,
}

impl CasStore {
    pub fn open(path: &Path) -> io::Result<Self> {
        fs::create_dir_all(path)?;
        Ok(Self { directory: path.to_path_buf() })
    }

    fn path(&self, id: BlobId) -> PathBuf {
        self.directory.join(blake3::Hash::from_bytes(id.0).to_hex().as_str())
    }

    /// Stage privately in the destination directory, then install atomically
    /// without replacing an equal, already published blob.
    pub fn import(&self, mut source: impl Read) -> Result<BlobId, Error> {
        static SERIAL: AtomicU64 = AtomicU64::new(0);
        let seq = SERIAL.fetch_add(1, Ordering::Relaxed);
        let temp = self.directory.join(format!(".incoming-{}-{seq}", std::process::id()));
        let mut file = OpenOptions::new().write(true).create_new(true).open(&temp)?;
        let result = (|| -> io::Result<BlobId> {
            let mut hash = blake3::Hasher::new();
            let mut buf = [0u8; 64 * 1024];
            loop {
                let count = source.read(&mut buf)?;
                if count == 0 { break; }
                hash.update(&buf[..count]);
                file.write_all(&buf[..count])?;
            }
            file.flush()?;
            let id = BlobId(*hash.finalize().as_bytes());
            match fs::hard_link(&temp, self.path(id)) {
                Ok(()) => {}
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists => self.verify(id, false)?,
                Err(err) => return Err(err),
            }
            Ok(id)
        })();
        drop(file);
        let removed = fs::remove_file(&temp);
        match result {
            Ok(id) => { removed?; Ok(id) }
            Err(err) => Err(err.into()),
        }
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

impl GraphStore {
    /// Authorization of the workspace root and expiration policy belong to the daemon.
    pub async fn renew_lease(
        &self, principal: Retainer, lease: LeaseId, root: SnapshotId, expires_unix_millis: u64,
    ) -> Result<(), Error> {
        let _publication = self.publication.read().await;
        let key = retained_key(LEASE, principal, &lease.0);
        loop {
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            if read_root(&tx, root)?.is_none() { return Err(Error::Missing(root.0)); }
            tx.get_for_update(&key)?;
            tx.set(key.clone(), serde_json::to_vec(&Lease { root, expires_unix_millis })?)?;
            match tx.commit().await {
                Ok(()) => return Ok(()),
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
        if name.is_empty() { return Err(Error::Invalid("pin name is empty")); }
        let _publication = self.publication.read().await;
        let key = retained_key(PIN, principal, name.as_bytes());
        loop {
            let mut tx = self.tree.begin()?.with_durability(Durability::Immediate);
            if read_root(&tx, root)?.is_none() { return Err(Error::Missing(root.0)); }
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
            tx.get_for_update(&key)?;
            tx.set(key.clone(), serde_json::to_vec(&root)?)?;
            match tx.commit().await {
                Ok(()) => return Ok(()),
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
            tx.get_for_update(&key)?;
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
