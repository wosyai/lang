use super::*;
use windows_sys::Wdk::Storage::FileSystem::FileRenameInformation;

use super::{PAIR_PREPARED as PREPARED, PAIR_READY as READY};

pub(super) fn open_marker(snapshot: &Snapshot) -> io::Result<File> {
    open_metadata(&snapshot.root, READY)
}

// Only a fully written, flushed candidate becomes the ready marker.
// sync_all concerns file contents, not parent-directory crash durability.
pub(super) fn mark_ready(snapshot: &Snapshot, record: &[u8]) -> io::Result<()> {
    prepare_marker(snapshot, record).map(drop)
}

fn prepare_marker(snapshot: &Snapshot, record: &[u8]) -> io::Result<File> {
    prepare_named_marker(snapshot, PREPARED, READY, record)
}

pub(super) fn prepare_named_marker(snapshot: &Snapshot, staged: &str, ready: &str, record: &[u8]) -> io::Result<File> {
    if snapshot.write_descriptor.is_none() {
        return Err(io::Error::other("journal preparation requires exclusive lease"));
    }
    if ready.encode_utf16().count() > 24 {
        return Err(io::Error::other("dependency marker name exceeds its prepared buffer"));
    }
    let mut file = child(&snapshot.root, staged, READ | GENERIC_WRITE | DELETE,
        SHARE, FILE_CREATE, FILE_NON_DIRECTORY_FILE)?;
    let result = (|| {
        file.write_all(record)?;
        file.sync_all()?;
        #[repr(C)]
        struct Rename {
            flags: u32,
            root: HANDLE,
            len: u32,
            name: [u16; 24],
        }
        const _: () = assert!(offset_of!(Rename, name) == offset_of!(FILE_RENAME_INFORMATION, FileName));
        let mut info = Rename { flags: 0, root: snapshot.root.as_raw_handle(), len: 0, name: [0; 24] };
        for (destination, unit) in info.name.iter_mut().zip(ready.encode_utf16()) {
            *destination = unit;
            info.len += 2;
        }
        let mut status = IO_STATUS_BLOCK::default();
        // SAFETY: Live synchronous source and directory handles, aligned
        // layout and exact bounded UTF-16 basename. Flags zero disallow replacing.
        nt_result(unsafe {
            NtSetInformationFile(file.as_raw_handle(), &mut status, (&info as *const Rename).cast(),
                offset_of!(Rename, name) as u32 + info.len, FileRenameInformation)
        })
    })();
    if let Err(cause) = result {
        return match remove_owned(&file) {
            Ok(()) => Err(cause),
            Err(cleanup) => Err(io::Error::new(cause.kind(),
                format!("{cause}; cannot remove owned prepared journal: {cleanup}"))),
        };
    }
    Ok(file)
}

#[test]
fn windows_prepared_journal_reopens_without_clobbering_incumbent() {
    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
    }
    let root = std::env::temp_dir().join(format!("wosy-pair-journal-{}", uuid::Uuid::now_v7()));
    std::fs::create_dir(&root).unwrap();
    let scratch = Scratch(root);
    std::fs::write(scratch.0.join(MANIFEST), b"untouched").unwrap();

    let shared = Snapshot::open(&scratch.0, false).unwrap();
    assert!(mark_ready(&shared, b"shared cannot write").is_err());
    assert_eq!(open_marker(&shared).unwrap_err().kind(), io::ErrorKind::NotFound);
    drop(shared);
    let writer = Snapshot::open(&scratch.0, true).unwrap();
    mark_ready(&writer, b"complete prepared record").unwrap();
    let original = identity(&open_marker(&writer).unwrap()).unwrap();
    assert!(mark_ready(&writer, b"replacement must be refused").is_err());
    assert_eq!(identity(&open_marker(&writer).unwrap()).unwrap(), original);
    drop(writer);

    let restarted = Snapshot::open(&scratch.0, true).unwrap();
    let marker = open_marker(&restarted).unwrap();
    assert_eq!(read(marker).unwrap(), b"complete prepared record");
    assert_eq!(read(restarted.existing(MANIFEST).unwrap()).unwrap(), b"untouched");
    assert!(!scratch.0.join(PREPARED).exists());
}

type Identity = (u64, [u8; 16]);

#[derive(Debug, PartialEq, Eq)]
enum Decision { Before, After }

struct ReplacementReceipt {
    root: Identity,
    before: Identity,
    after: Identity,
}

impl ReplacementReceipt {
    fn write(&self) -> [u8; 72] {
        let mut record = [0; 72];
        for (slot, (volume, file)) in record.chunks_exact_mut(24)
            .zip([self.root, self.before, self.after])
        {
            slot[..8].copy_from_slice(&volume.to_le_bytes());
            slot[8..].copy_from_slice(&file);
        }
        record
    }

    fn read_complete(record: &[u8]) -> io::Result<Self> {
        let record: &[u8; 72] = record.try_into()
            .map_err(|_| io::Error::other("incorrect journal record size"))?;
        let extract = |offset| {
            let mut volume = [0; 8];
            let mut file = [0; 16];
            volume.copy_from_slice(&record[offset..offset + 8]);
            file.copy_from_slice(&record[offset + 8..offset + 24]);
            (u64::from_le_bytes(volume), file)
        };
        let receipt = Self { root: extract(0), before: extract(24), after: extract(48) };
        if receipt.before.0 != receipt.root.0 || receipt.after.0 != receipt.root.0
            || receipt.before == receipt.after
        {
            return Err(io::Error::other("invalid replacement identity pair"));
        }
        Ok(receipt)
    }

    fn decide(snapshot: &Snapshot) -> io::Result<Decision> {
        if snapshot.write_descriptor.is_none() {
            return Err(io::Error::other("journal recovery requires exclusive lease"));
        }
        let receipt = Self::read_complete(&read(open_marker(snapshot)?)?)?;
        receipt.decision(snapshot)
    }

    fn decision(&self, snapshot: &Snapshot) -> io::Result<Decision> {
        if self.root != identity(&snapshot.root)? {
            return Err(io::Error::other("journal belongs to a different root"));
        }
        let manifest = identity(&snapshot.existing(MANIFEST)?)?;
        if manifest == self.before { Ok(Decision::Before) }
        else if manifest == self.after { Ok(Decision::After) }
        else { Err(io::Error::other("manifest identity belongs to neither prepared generation")) }
    }
}

#[test]
fn windows_pair_replacement_receipt_reopens_in_fresh_process() {
    const ROOT: &str = "WOSY_TEST_WINDOWS_RECEIPT_SCRATCH";
    const EXPECTED: &str = "WOSY_TEST_WINDOWS_RECEIPT_EXPECTED";
    if let Some(root) = std::env::var_os(ROOT) {
        let snapshot = Snapshot::open(Path::new(&root), true).unwrap();
        let expected = match std::env::var(EXPECTED).as_deref() {
            Ok("before") => Decision::Before,
            Ok("after") => Decision::After,
            _ => panic!("invalid expected decision"),
        };
        assert_eq!(ReplacementReceipt::decide(&snapshot).unwrap(), expected);
        return;
    }
    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
    }
    let root = std::env::temp_dir().join(format!("wosy-pair-reopen-{}", uuid::Uuid::now_v7()));
    std::fs::create_dir(&root).unwrap();
    let scratch = Scratch(root);
    std::fs::write(scratch.0.join(MANIFEST), b"prior").unwrap();
    let writer = Snapshot::open(&scratch.0, true).unwrap();
    let mut candidate = child(&writer.root, "candidate", READ | GENERIC_WRITE | DELETE,
        SHARE, FILE_CREATE, FILE_NON_DIRECTORY_FILE).unwrap();
    candidate.write_all(b"next").unwrap();
    candidate.sync_all().unwrap();
    let receipt = ReplacementReceipt {
        root: identity(&writer.root).unwrap(),
        before: identity(&writer.manifest.0).unwrap(),
        after: identity(&candidate).unwrap(),
    };
    mark_ready(&writer, &receipt.write()).unwrap();
    drop(writer);

    // module_path! starts with the crate name; rustc's unit-test names omit it.
    let (_, module) = module_path!().split_once("::").expect("nested test module");
    let test = format!("{module}::windows_pair_replacement_receipt_reopens_in_fresh_process");
    let reopen = |expected| {
        let result = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test.as_str()])
            .env(ROOT, &scratch.0).env(EXPECTED, expected).output().unwrap();
        let stdout = String::from_utf8_lossy(&result.stdout);
        assert!(result.status.success() && stdout.contains("1 passed"), "{stdout}\n{}",
            String::from_utf8_lossy(&result.stderr));
    };
    reopen("before");
    let writer = Snapshot::open(&scratch.0, true).unwrap();
    let next = Lease::acquire(candidate, true, 0).unwrap();
    replace(&next.0, &writer.root).unwrap();
    drop((next, writer));
    reopen("after");
}

fn install_lock(snapshot: &Snapshot, file: &File) -> io::Result<()> {
    use windows_sys::Wdk::Storage::FileSystem::FileRenameInformationEx;
    #[repr(C)]
    struct Rename {
        flags: u32,
        root: HANDLE,
        len: u32,
        name: [u16; 16],
    }
    const _: () = assert!(offset_of!(Rename, name) == offset_of!(FILE_RENAME_INFORMATION, FileName));
    let mut info = Rename {
        flags: FILE_RENAME_REPLACE_IF_EXISTS | FILE_RENAME_POSIX_SEMANTICS,
        root: snapshot.root.as_raw_handle(), len: 0, name: [0; 16],
    };
    for (destination, unit) in info.name.iter_mut().zip(LOCKFILE.encode_utf16()) {
        *destination = unit;
        info.len += 2;
    }
    let mut status = IO_STATUS_BLOCK::default();
    // SAFETY: Valid synchronous handles, layout matching the WDK, and exact
    // UTF-16 length of the fixed, same-root lockfile basename.
    nt_result(unsafe {
        NtSetInformationFile(file.as_raw_handle(), &mut status, (&info as *const Rename).cast(),
            offset_of!(Rename, name) as u32 + info.len, FileRenameInformationEx)
    })
}

#[test]
fn windows_pair_restores_lock_bytes_or_absence_after_publish_refusal() {
    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
    }
    for before in [Some(&b"original\r\nlock pins\n"[..]), None] {
        let path = std::env::temp_dir().join(format!("wosy-pair-rollback-{}", uuid::Uuid::now_v7()));
        std::fs::create_dir(&path).unwrap();
        let scratch = Scratch(path);
        std::fs::write(scratch.0.join(MANIFEST), b"old manifest").unwrap();
        if let Some(bytes) = before {
            std::fs::write(scratch.0.join(LOCKFILE), bytes).unwrap();
        }
        let writer = Snapshot::open(&scratch.0, true).unwrap();
        let make = |name, bytes: &[u8]| {
            let mut file = child(&writer.root, name, READ | GENERIC_WRITE | DELETE,
                SHARE, FILE_CREATE, FILE_NON_DIRECTORY_FILE).unwrap();
            file.write_all(bytes).unwrap();
            file.sync_all().unwrap();
            file
        };
        let old = writer.read_optional_lock().unwrap();
        assert_eq!(old.as_deref(), before);
        let restore = old.as_deref().map(|bytes| make("restore-lock", bytes));
        if let Some(restore) = &restore {
            assert_eq!(security(restore).unwrap(), security(&writer.existing(LOCKFILE).unwrap()).unwrap());
        }
        let next_lock = make("next-lock", b"new lock");
        let next_manifest = make("next-manifest", b"new manifest");
        mark_ready(&writer, b"pair rollback fixture").unwrap();
        install_lock(&writer, &next_lock).unwrap();
        assert_eq!(writer.read_optional_lock().unwrap().as_deref(), Some(&b"new lock"[..]));

        // An ordinary destination collision in the same rooted API refuses
        // commit without displacing the current manifest.
        assert!(crate::packages::windows_fs::rename_manifest(&next_manifest, &writer.root).is_err());
        assert_eq!(read(writer.existing(MANIFEST).unwrap()).unwrap(), b"old manifest");
        match &restore {
            Some(restore) => install_lock(&writer, restore).unwrap(),
            None => {
                remove_owned(&next_lock).unwrap();
                drop(next_lock);
            }
        }
        assert_eq!(writer.read_optional_lock().unwrap().as_deref(), before);
        assert_eq!(read(writer.existing(MANIFEST).unwrap()).unwrap(), b"old manifest");
        drop(writer);
        let reopened = Snapshot::open(&scratch.0, false).unwrap();
        assert_eq!(reopened.read_optional_lock().unwrap().as_deref(), before);
        assert_eq!(read(reopened.existing(MANIFEST).unwrap()).unwrap(), b"old manifest");
    }
}

const NEXT_MANIFEST: &str = ".wosy-pair-next-manifest";
const NEXT_LOCK: &str = ".wosy-pair-next-lock";
const OLD_LOCK: &str = ".wosy-pair-old-lock";

struct PairRecord {
    manifests: ReplacementReceipt,
    lock_before: Option<Identity>,
    lock_after: Identity,
    lock_restore: Option<Identity>,
}

impl PairRecord {
    const RECORD_BYTES: usize = 147;

    fn write(&self) -> Vec<u8> {
        let mut bytes = self.manifests.write().to_vec();
        for entry in [self.lock_before, Some(self.lock_after), self.lock_restore] {
            bytes.push(u8::from(entry.is_some()));
            let (volume, file) = entry.unwrap_or_default();
            bytes.extend(volume.to_le_bytes());
            bytes.extend(file);
        }
        bytes
    }

    fn read_complete(bytes: &[u8]) -> io::Result<Self> {
        if bytes.len() != Self::RECORD_BYTES {
            return Err(io::Error::other("incorrect pair journal record size"));
        }
        let manifests = ReplacementReceipt::read_complete(&bytes[..72])?;
        let decode = |entry: &[u8]| -> io::Result<Option<Identity>> {
            let volume = u64::from_le_bytes(entry[1..9].try_into().unwrap());
            let file: [u8; 16] = entry[9..25].try_into().unwrap();
            match entry[0] {
                0 if volume == 0 && file == [0; 16] => Ok(None),
                1 if volume == manifests.root.0 => Ok(Some((volume, file))),
                _ => Err(io::Error::other("invalid pair journal entry")),
            }
        };
        let lock_before = decode(&bytes[72..97])?;
        let lock_after = decode(&bytes[97..122])?
            .ok_or_else(|| io::Error::other("missing installed lock identity"))?;
        let lock_restore = decode(&bytes[122..])?;
        if lock_before.is_some() != lock_restore.is_some()
            || lock_before.is_some_and(|before| before == lock_after || Some(before) == lock_restore)
            || lock_restore == Some(lock_after)
        {
            return Err(io::Error::other("invalid lock generation relationship"));
        }
        Ok(Self { manifests, lock_before, lock_after, lock_restore })
    }

    fn read_marker(file: impl Read) -> io::Result<Self> {
        let mut bytes = Vec::with_capacity(Self::RECORD_BYTES + 1);
        file.take((Self::RECORD_BYTES + 1) as u64).read_to_end(&mut bytes)?;
        Self::read_complete(&bytes)
    }

    // Read-only inspection of a retained, test-owned record. The returned
    // record is not proof that the opened objects are still held and must
    // never be used as authority for a later restore or cleanup.
    fn reopened_precommit(snapshot: &Snapshot) -> io::Result<Self> {
        if snapshot.write_descriptor.is_none() {
            return Err(io::Error::other("pair record requires exclusive lease"));
        }
        let record = Self::read_marker(open_marker(snapshot)?)?;
        if record.manifests.decision(snapshot)? != Decision::Before {
            return Err(io::Error::other("expected original manifest generation"));
        }
        if identity(&snapshot.existing(NEXT_MANIFEST)?)? != record.manifests.after {
            return Err(io::Error::other("prepared manifest identity changed"));
        }
        Self::check_lock(snapshot, Some(record.lock_after))?;
        if let Some(expected) = record.lock_restore {
            if identity(&snapshot.existing(OLD_LOCK)?)? != expected {
                return Err(io::Error::other("retained rollback lock identity changed"));
            }
        } else if !matches!(snapshot.existing(OLD_LOCK), Err(error) if error.kind() == io::ErrorKind::NotFound) {
            return Err(io::Error::other("unexpected rollback lock entry"));
        }
        Ok(record)
    }

    // Test-only action: expected is authenticated out of band by the same
    // fixture that created this journal. Journal bytes alone grant no authority.
    fn rollback_owned_precommit(
        snapshot: &Snapshot,
        expected: &Self,
        prior: Option<(&[u8], &[u8])>,
    ) -> io::Result<()> {
        if snapshot.write_descriptor.is_none() {
            return Err(io::Error::other("pair rollback requires exclusive lease"));
        }
        let open_owned = |name: &str| {
            child(&snapshot.root, name, READ | DELETE, FILE_SHARE_READ | FILE_SHARE_WRITE,
                FILE_OPEN, FILE_NON_DIRECTORY_FILE)
        };
        let marker = match open_owned(READY) {
            Ok(file) => file,
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                if expected.manifests.decision(snapshot)? != Decision::Before {
                    return Err(io::Error::other("no journal and original manifest is not current"));
                }
                Self::check_lock(snapshot, expected.lock_restore)?;
                match (prior, expected.lock_restore) {
                    (Some((bytes, descriptor)), Some(_)) => {
                        let restored = snapshot.existing(LOCKFILE)?;
                        if security(&restored)? != descriptor || read(restored)? != bytes {
                            return Err(io::Error::other("restored lock differs from trusted original"));
                        }
                    }
                    (None, None) => {}
                    _ => return Err(io::Error::other("missing trusted original lock state")),
                }
                return Ok(());
            }
            Err(error) => return Err(error),
        };
        if identity(&marker)? != identity(&open_marker(snapshot)?)? {
            return Err(io::Error::other("rooted journal identity changed"));
        }
        let record = Self::read_marker(&marker)?;
        if record.write() != expected.write() || record.manifests.decision(snapshot)? != Decision::Before {
            return Err(io::Error::other("journal is not the expected precommit transaction"));
        }
        let pending = open_owned(NEXT_MANIFEST).and_then(|file| {
            if identity(&file)? != record.manifests.after
                || identity(&snapshot.existing(NEXT_MANIFEST)?)? != record.manifests.after
            {
                return Err(io::Error::other("retained prepared manifest identity changed"));
            }
            Ok(file)
        });
        let prior_lock = match (prior, record.lock_restore) {
            (Some((bytes, descriptor)), Some(id)) => Some((bytes, descriptor, id)),
            (None, None) => None,
            _ => return Err(io::Error::other("missing trusted original lock state")),
        };

        if Self::check_lock(snapshot, record.lock_restore).is_err() {
            Self::check_lock(snapshot, Some(record.lock_after))?;
            // Require the prepared manifest before making any rollback writes.
            let _pending = pending.as_ref().map_err(|error| io::Error::new(error.kind(), error.to_string()))?;
            match prior_lock {
                Some((bytes, descriptor, id)) => {
                    let restore = open_owned(OLD_LOCK)?;
                    let observed = snapshot.existing(OLD_LOCK)?;
                    if identity(&restore)? != id || identity(&observed)? != id
                        || security(&restore)? != descriptor || read(observed)? != bytes
                    {
                        return Err(io::Error::other("retained rollback file does not match trusted original"));
                    }
                    install_lock(snapshot, &restore)?;
                }
                None => {
                    let installed = open_owned(LOCKFILE)?;
                    if identity(&installed)? != record.lock_after {
                        return Err(io::Error::other("cannot remove another lock generation"));
                    }
                    remove_owned(&installed)?;
                    drop(installed);
                }
            }
        }
        Self::check_lock(snapshot, record.lock_restore)?;
        if let Some((bytes, descriptor, _)) = prior_lock {
            let restored = snapshot.existing(LOCKFILE)?;
            if security(&restored)? != descriptor || read(restored)? != bytes {
                return Err(io::Error::other("restored lock differs from trusted original"));
            }
        }
        match pending {
            Ok(file) => {
                remove_owned(&file)?;
                drop(file);
            }
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error),
        }
        // Remove the verified marker last. Error leaves it available for retry.
        remove_owned(&marker)
    }

    fn check_lock(snapshot: &Snapshot, expected: Option<Identity>) -> io::Result<()> {
        let actual = match snapshot.existing(LOCKFILE) {
            Ok(file) => Some(identity(&file)?),
            Err(error) if error.kind() == io::ErrorKind::NotFound => None,
            Err(error) => return Err(error),
        };
        if actual != expected {
            return Err(io::Error::other("anchored lock identity changed"));
        }
        Ok(())
    }
}

/// Recover only the metadata-pair format under an exclusive lease. It uses
/// retained file identities, never stage bytes or path names from the marker.
#[allow(dead_code)]
pub(super) fn recover_replacement_pair(writer: &Snapshot) -> io::Result<()> {
    if writer.write_descriptor.is_none() {
        return Err(io::Error::other("metadata pair recovery needs an exclusive lease"));
    }
    let read_id = |name| match writer.existing(name) {
        Ok(file) => identity(&file).map(Some),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    };
    let probe = match writer.existing(READY) {
        Ok(file) => file,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error),
    };
    let marker_id = identity(&probe)?;
    let record = PairRecord::read_marker(probe)?;
    let decision = record.manifests.decision(writer)?;
    let open_owned = |name, expected| {
        let file = child(&writer.root, name, READ | DELETE, SHARE, FILE_OPEN, FILE_NON_DIRECTORY_FILE)?;
        if identity(&file)? != expected || read_id(name)? != Some(expected) {
            return Err(io::Error::other("metadata pair recovery lost a retained file identity"));
        }
        Ok(file)
    };
    let present = |name, expected| {
        match read_id(name)? {
            None => Ok(None),
            Some(id) if Some(id) == expected => open_owned(name, id).map(Some),
            Some(_) => Err(io::Error::other("metadata pair stage name belongs to a different file")),
        }
    };
    let marker = open_owned(READY, marker_id)?;
    let pending_manifest = present(NEXT_MANIFEST, Some(record.manifests.after))?;
    let pending_lock = present(NEXT_LOCK, Some(record.lock_after))?;
    let saved_lock = present(OLD_LOCK, record.lock_restore)?;
    let live = read_id(LOCKFILE)?;
    match decision {
        Decision::Before => {
            if live == Some(record.lock_after) {
                if pending_manifest.is_none() || pending_lock.is_some() {
                    return Err(io::Error::other("metadata pair has an inconsistent prepared stage"));
                }
                if let Some(id) = record.lock_restore {
                    let saved = saved_lock.as_ref().ok_or_else(|| io::Error::other("metadata pair is missing its retained lock"))?;
                    if identity(saved)? != id || security(saved)? != security(&writer.existing(LOCKFILE)?)? {
                        return Err(io::Error::other("metadata pair retained lock owner or access differs"));
                    }
                    install_lock(writer, saved)?;
                } else {
                    let candidate = open_owned(LOCKFILE, record.lock_after)?;
                    remove_owned(&candidate)?;
                    drop(candidate);
                }
                PairRecord::check_lock(writer, record.lock_restore)?;
            } else if live != record.lock_before && live != record.lock_restore {
                return Err(io::Error::other("metadata pair will not overwrite an unrelated lock"));
            }
        }
        Decision::After => {
            if live != Some(record.lock_after) || pending_manifest.is_some() || pending_lock.is_some() {
                return Err(io::Error::other("committed metadata pair does not retain the exact lock"));
            }
        }
    }
    if let Some(file) = pending_manifest { remove_owned(&file)?; }
    if let Some(file) = pending_lock { remove_owned(&file)?; }
    if let Some(file) = saved_lock {
        // If renamed during recovery, this handle is now the live lock.
        if read_id(OLD_LOCK)? == record.lock_restore { remove_owned(&file)?; }
    }
    remove_owned(&marker)
}

pub(super) fn publish_replacement_pair(
    writer: &Snapshot,
    previous_manifest: &[u8],
    previous_lock: Option<&[u8]>,
    manifest: &[u8],
    lock: &[u8],
    before_commit: impl FnOnce() -> io::Result<()>,
) -> io::Result<()> {
    if manifest == previous_manifest {
        return Err(io::Error::other("this owner requires a replacement manifest"));
    }
    let descriptor = writer.write_descriptor.as_deref()
        .ok_or_else(|| io::Error::other("pair publication requires exclusive lease"))?;
    let check_previous = || -> io::Result<()> {
        let current = writer.existing(MANIFEST)?;
        if identity(&current)? != identity(&writer.manifest.0)?
            || security(&current)? != descriptor
            || read(current)? != previous_manifest
            || writer.read_optional_lock()?.as_deref() != previous_lock
        {
            return Err(io::Error::other("original metadata changed"));
        }
        Ok(())
    };
    fn cleanup_owned(cause: io::Error, files: &[&File]) -> io::Error {
        let mut context = cause.to_string();
        for file in files {
            if let Err(cleanup) = remove_owned(file) {
                context.push_str(&format!("; owned stage cleanup pending: {cleanup}"));
            }
        }
        io::Error::new(cause.kind(), context)
    }
    check_previous()?;
    let old_lock = if previous_lock.is_some() {
        Some(writer.existing(LOCKFILE)?)
    } else { None };
    let lock_before = old_lock.as_ref().map(identity).transpose()?;
    let old_lock_descriptor = old_lock.as_ref().map(security).transpose()?;
    let stage = |name, bytes: &[u8], expected: Option<&[u8]>| {
        let mut file = child(&writer.root, name, READ | GENERIC_WRITE | DELETE,
            SHARE, FILE_CREATE, FILE_NON_DIRECTORY_FILE)?;
        let result = (|| {
            if let Some(expected) = expected {
                if security(&file)? != expected {
                    return Err(io::Error::other("cannot preserve metadata permissions"));
                }
            }
            file.write_all(bytes)?;
            file.sync_all()
        })();
        result.map_err(|cause| cleanup_owned(cause, &[&file]))?;
        Ok::<_, io::Error>(file)
    };
    let next_manifest = stage(NEXT_MANIFEST, manifest, Some(descriptor))?;
    let next_lock = stage(NEXT_LOCK, lock, old_lock_descriptor.as_deref())
        .map_err(|cause| cleanup_owned(cause, &[&next_manifest]))?;
    let mut stages = vec![&next_manifest, &next_lock];
    let restore = if let Some(bytes) = previous_lock {
        Some(stage(OLD_LOCK, bytes, old_lock_descriptor.as_deref())
            .map_err(|cause| cleanup_owned(cause, &stages))?)
    } else { None };
    if let Some(file) = &restore {
        stages.push(file);
    }
    let (next, marker, record) = (|| {
        let next = Lease::acquire(next_manifest.try_clone()?, true, 0)?;
        let receipt = ReplacementReceipt {
            root: identity(&writer.root)?,
            before: identity(&writer.manifest.0)?,
            after: identity(&next.0)?,
        };
        check_previous()?;
        if let Some(expected) = &old_lock_descriptor {
            if security(&writer.existing(LOCKFILE)?)? != *expected {
                return Err(io::Error::other("original lock permissions changed"));
            }
        }
        PairRecord::check_lock(writer, lock_before)?;
        let record = PairRecord {
            manifests: receipt,
            lock_before,
            lock_after: identity(&next_lock)?,
            lock_restore: restore.as_ref().map(identity).transpose()?,
        };
        let marker = prepare_marker(writer, &record.write())?;
        Ok::<_, io::Error>((next, marker, record))
    })().map_err(|cause| cleanup_owned(cause, &stages))?;
    if let Err(cause) = install_lock(writer, &next_lock) {
        return Err(io::Error::new(cause.kind(),
            format!("{cause}; pair outcome unresolved; prepared state retained")));
    }
    PairRecord::check_lock(writer, Some(record.lock_after)).map_err(|cause|
        io::Error::new(cause.kind(), format!("{cause}; prepared state retained")))?;
    let publish = before_commit().and_then(|()| replace(&next.0, &writer.root));
    if let Err(cause) = publish {
        match record.manifests.decision(writer) {
            Ok(Decision::Before) => {}
            Ok(Decision::After) => return Err(io::Error::new(cause.kind(),
                format!("{cause}; manifest committed; prepared state retained"))),
            Err(decision) => return Err(io::Error::new(cause.kind(),
                format!("{cause}; pair outcome unresolved; prepared state retained: {decision}"))),
        }
        let rollback = PairRecord::check_lock(writer, Some(record.lock_after)).and_then(|()| {
          if let Some(file) = &restore {
            install_lock(writer, file)
        } else {
            // Close this owner’s final reference after marking it for deletion,
            // so the anchored absence check below observes completed removal.
            remove_owned(&next_lock)?;
            drop(next_lock);
            Ok(())
          }
        });
        if let Err(rollback) = rollback {
            return Err(io::Error::new(cause.kind(),
                format!("{cause}; old lock restoration pending: {rollback}")));
        }
        PairRecord::check_lock(writer, record.lock_restore).map_err(|error|
            io::Error::new(cause.kind(), format!("{cause}; restoration unresolved: {error}")))?;
        if let Err(error) = remove_owned(&next_manifest) {
            return Err(io::Error::new(cause.kind(),
                format!("{cause}; metadata restored; stage cleanup pending: {error}")));
        }
        return Err(cleanup_owned(cause, &[&marker]));
    }
    if let Some(file) = &restore {
        remove_owned(file).map_err(|error| io::Error::new(error.kind(),
            format!("pair committed; cleanup pending: {error}")))?;
    }
    remove_owned(&marker).map_err(|error| io::Error::new(error.kind(),
        format!("pair committed; journal cleanup pending: {error}")))
}

#[test]
fn windows_private_pair_owner_publishes_or_restores_exact_metadata() {
    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
    }
    for (before, fail) in [(Some(&b"old pins\r\n"[..]), false),
                          (Some(&b"old pins\r\n"[..]), true), (None, true)] {
        let path = std::env::temp_dir().join(format!("wosy-private-pair-{}", uuid::Uuid::now_v7()));
        std::fs::create_dir(&path).unwrap();
        let scratch = Scratch(path);
        std::fs::write(scratch.0.join(MANIFEST), b"old").unwrap();
        if let Some(bytes) = before {
            std::fs::write(scratch.0.join(LOCKFILE), bytes).unwrap();
        }
        let writer = Snapshot::open(&scratch.0, true).unwrap();
        let manifest_security = security(&writer.manifest.0).unwrap();
        let lock_security = before.map(|_| security(&writer.existing(LOCKFILE).unwrap()).unwrap());
        let result = publish_replacement_pair(&writer, b"old", before, b"new", b"new pins", || {
            if fail { Err(io::Error::other("ordinary precommit refusal")) } else { Ok(()) }
        });
        if fail {
            assert_eq!(result.unwrap_err().to_string(), "ordinary precommit refusal");
        } else {
            result.unwrap();
        }
        drop(writer);
        let reader = Snapshot::open(&scratch.0, false).unwrap();
        assert_eq!(read(reader.existing(MANIFEST).unwrap()).unwrap(), if fail { b"old" } else { b"new" });
        assert_eq!(security(&reader.manifest.0).unwrap(), manifest_security);
        assert_eq!(reader.read_optional_lock().unwrap().as_deref(),
            if fail { before } else { Some(&b"new pins"[..]) });
        if let Some(expected) = lock_security {
            assert_eq!(security(&reader.existing(LOCKFILE).unwrap()).unwrap(), expected);
        }
        assert_eq!(open_marker(&reader).unwrap_err().kind(), io::ErrorKind::NotFound);
    }
}

#[test]
fn windows_private_pair_reopens_precommit_and_validates_retained_lock() {
    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
    }
    for prior in [Some(&b"original pins"[..]), None] {
        let path = std::env::temp_dir().join(format!("wosy-pair-record-{}", uuid::Uuid::now_v7()));
        std::fs::create_dir(&path).unwrap();
        let scratch = Scratch(path);
        std::fs::write(scratch.0.join(MANIFEST), b"original").unwrap();
        if let Some(prior) = prior {
            std::fs::write(scratch.0.join(LOCKFILE), prior).unwrap();
        }
        let writer = Snapshot::open(&scratch.0, true).unwrap();
        let stage = |name, bytes: &[u8]| {
            let mut file = child(&writer.root, name, READ | GENERIC_WRITE | DELETE,
                SHARE, FILE_CREATE, FILE_NON_DIRECTORY_FILE).unwrap();
            file.write_all(bytes).unwrap();
            file.sync_all().unwrap();
            file
        };
        let next = stage(NEXT_MANIFEST, b"replacement");
        let pins = stage(NEXT_LOCK, b"new pins");
        let original_security = prior.map(|_| security(&writer.existing(LOCKFILE).unwrap()).unwrap());
        let backup = prior.map(|bytes| stage(OLD_LOCK, bytes));
        let record = PairRecord {
            manifests: ReplacementReceipt {
                root: identity(&writer.root).unwrap(),
                before: identity(&writer.manifest.0).unwrap(),
                after: identity(&next).unwrap(),
            },
            lock_before: prior.map(|_| identity(&writer.existing(LOCKFILE).unwrap()).unwrap()),
            lock_after: identity(&pins).unwrap(),
            lock_restore: backup.as_ref().map(|file| identity(file).unwrap()),
        };
        mark_ready(&writer, &record.write()).unwrap();
        install_lock(&writer, &pins).unwrap();
        drop((next, pins, backup, writer));

        let reader = Snapshot::open(&scratch.0, false).unwrap();
        assert!(PairRecord::reopened_precommit(&reader).is_err());
        drop(reader);
        let recovery = Snapshot::open(&scratch.0, true).unwrap();
        let actual = PairRecord::reopened_precommit(&recovery).unwrap();
        assert_eq!(actual.write(), record.write());
        assert_eq!(read(recovery.existing(MANIFEST).unwrap()).unwrap(), b"original");
        assert_eq!(read(recovery.existing(LOCKFILE).unwrap()).unwrap(), b"new pins");
        if let Some(prior) = prior {
            assert_eq!(read(recovery.existing(OLD_LOCK).unwrap()).unwrap(), prior);
        }
        let trusted = prior.zip(original_security.as_deref());
        PairRecord::rollback_owned_precommit(&recovery, &record, trusted).unwrap();
        drop(recovery);
        let reopened = Snapshot::open(&scratch.0, true).unwrap();
        PairRecord::rollback_owned_precommit(&reopened, &record, trusted).unwrap();
        assert_eq!(read(reopened.existing(MANIFEST).unwrap()).unwrap(), b"original");
        assert_eq!(reopened.read_optional_lock().unwrap().as_deref(), prior);
        assert!(!scratch.0.join(READY).exists());
        assert!(!scratch.0.join(NEXT_MANIFEST).exists());
        assert!(!scratch.0.join(OLD_LOCK).exists());
    }
}

#[test]
fn windows_private_pair_rejects_oversized_record_after_one_extra_byte() {
    let mut oversized = std::io::Cursor::new([0u8; PairRecord::RECORD_BYTES + 64]);
    assert!(PairRecord::read_marker(&mut oversized).is_err());
    assert_eq!(oversized.position(), (PairRecord::RECORD_BYTES + 1) as u64);
}

#[test]
fn windows_private_pair_rejects_oversized_anchored_journal_on_reopen() {
    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
    }
    let path = std::env::temp_dir().join(format!("wosy-pair-length-{}", uuid::Uuid::now_v7()));
    std::fs::create_dir(&path).unwrap();
    let scratch = Scratch(path);
    std::fs::write(scratch.0.join(MANIFEST), b"original").unwrap();
    let writer = Snapshot::open(&scratch.0, true).unwrap();
    mark_ready(&writer, &[0u8; PairRecord::RECORD_BYTES + 64]).unwrap();
    drop(writer);
    let reopened = Snapshot::open(&scratch.0, true).unwrap();
    let Err(error) = PairRecord::reopened_precommit(&reopened) else {
        panic!("oversized journal unexpectedly passed inspection");
    };
    assert_eq!(error.to_string(), "incorrect pair journal record size");
    assert_eq!(read(reopened.existing(MANIFEST).unwrap()).unwrap(), b"original");
}

fn observe_clean_pair(snapshot: &Snapshot) -> io::Result<(Vec<u8>, Option<Vec<u8>>)> {
    match open_marker(snapshot) {
        Ok(_) => return Err(io::Error::other("project metadata publication pending")),
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(error) => return Err(error),
    }
    Ok((read(snapshot.existing(MANIFEST)?)?, snapshot.read_optional_lock()?))
}

#[test]
fn windows_private_pair_separate_observer_refuses_pending_generation() {
    const ROOT: &str = "WOSY_TEST_WINDOWS_PENDING_OBSERVER";
    const MODE: &str = "WOSY_TEST_WINDOWS_PENDING_MODE";
    if let Some(root) = std::env::var_os(ROOT) {
        let observer = Snapshot::open(Path::new(&root), false).unwrap();
        match std::env::var(MODE).as_deref() {
            Ok("clean") => assert_eq!(observe_clean_pair(&observer).unwrap(),
                (b"original".to_vec(), Some(b"old pins".to_vec()))),
            Ok("pending") => assert_eq!(observe_clean_pair(&observer).unwrap_err().to_string(),
                "project metadata publication pending"),
            _ => panic!("unexpected observer mode"),
        }
        return;
    }

    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
    }
    let path = std::env::temp_dir().join(format!("wosy-pair-observe-{}", uuid::Uuid::now_v7()));
    std::fs::create_dir(&path).unwrap();
    let scratch = Scratch(path);
    std::fs::write(scratch.0.join(MANIFEST), b"original").unwrap();
    std::fs::write(scratch.0.join(LOCKFILE), b"old pins").unwrap();

    let (_, module) = module_path!().split_once("::").expect("nested test module");
    let test = format!("{module}::windows_private_pair_separate_observer_refuses_pending_generation");
    let observe = |mode| {
        let result = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test.as_str()]).env(ROOT, &scratch.0).env(MODE, mode)
            .output().unwrap();
        let stdout = String::from_utf8_lossy(&result.stdout);
        assert!(result.status.success() && stdout.contains("1 passed"), "{stdout}\n{}",
            String::from_utf8_lossy(&result.stderr));
    };
    observe("clean");

    let writer = Snapshot::open(&scratch.0, true).unwrap();
    let marker = b"ordinary incomplete journal; no recovery authority";
    mark_ready(&writer, marker).unwrap();
    let mut pins = child(&writer.root, NEXT_LOCK, READ | GENERIC_WRITE | DELETE,
        SHARE, FILE_CREATE, FILE_NON_DIRECTORY_FILE).unwrap();
    pins.write_all(b"new pins").unwrap();
    pins.sync_all().unwrap();
    install_lock(&writer, &pins).unwrap();
    let pending_identity = identity(&open_marker(&writer).unwrap()).unwrap();
    let pins_identity = identity(&pins).unwrap();
    drop((writer, pins));

    observe("pending");
    let examiner = Snapshot::open(&scratch.0, true).unwrap();
    let persisted = open_marker(&examiner).unwrap();
    let installed = examiner.existing(LOCKFILE).unwrap();
    assert_eq!(identity(&persisted).unwrap(), pending_identity);
    assert_eq!(identity(&installed).unwrap(), pins_identity);
    assert_eq!(read(persisted).unwrap(), marker);
    assert_eq!(read(installed).unwrap(), b"new pins");
    assert_eq!(read(examiner.existing(MANIFEST).unwrap()).unwrap(), b"original");
}

#[test]
fn windows_private_git_pin_publishes_or_restores_metadata_pair() {
    use crate::packages::{
        GitSource, LockedPackage, PackageLock, git_sync::fixture_original_v1,
        git_wire::{self, GitOid},
        windows_fs::windows_git_conformance::{git, private_root},
        normalize_package_path,
    };
    use std::{collections::BTreeMap, ffi::OsStr};

    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
    }
    let root = std::env::temp_dir().canonicalize().unwrap()
        .join(format!("wosy git pair {}", uuid::Uuid::now_v7()));
    private_root(&root);
    let scratch = Scratch(root);
    let parent = open_root_with_access(&scratch.0, FILE_READ_ATTRIBUTES | FILE_ADD_FILE).unwrap();
    let subdir = |name| child(&parent, name,
        windows_sys::Win32::Storage::FileSystem::FILE_ADD_SUBDIRECTORY
            | FILE_ADD_FILE | FILE_READ_ATTRIBUTES,
        FILE_SHARE_READ | FILE_SHARE_WRITE, FILE_CREATE,
        windows_sys::Wdk::Storage::FileSystem::FILE_DIRECTORY_FILE).unwrap();
    let source_handle = subdir("source repo");
    let stage_handle = subdir("private stage");
    let project_handle = subdir("project");
    let source = scratch.0.join("source repo");
    let stage = scratch.0.join("private stage");
    let project = scratch.0.join("project");
    let run = |cwd: &Path, args: &[&str]| git(cwd,
        &args.iter().map(OsStr::new).collect::<Vec<_>>());

    run(&source, &["init", "--quiet", "--template="]);
    let package = b"[package]\nname = \"nested\"\n";
    let code = b"ordinary source\n";
    std::fs::create_dir_all(source.join("packages/nested")).unwrap();
    std::fs::write(source.join("packages/nested/wosy.toml"), package).unwrap();
    std::fs::write(source.join("packages/nested/code.wosy"), code).unwrap();
    std::fs::write(source.join("outside.txt"), b"not part of pinned subtree").unwrap();
    run(&source, &["add", "--", "packages", "outside.txt"]);
    run(&source, &["-c", "user.name=Wosy fixture", "-c", "user.email=fixture@example.invalid",
        "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "nested package"]);
    let revision = GitOid::from_rev_parse(&run(&source, &["rev-parse", "HEAD"])).unwrap();
    run(&stage, &["init", "--bare", "--quiet", "--template="]);
    run(&stage, &["fetch", "--quiet", "--no-tags", "--", "../source repo", "HEAD"]);
    assert_eq!(GitOid::from_rev_parse(&run(&stage, &["rev-parse", "FETCH_HEAD^{commit}"])).unwrap(), revision);
    let expected_tree = GitOid::from_rev_parse(&run(&source, &["rev-parse", "HEAD:packages/nested"])).unwrap();
    let listing = run(&stage, &["ls-tree", "-z", "FETCH_HEAD", "--", "packages/nested"]);
    let tree = git_wire::selected_tree(&listing, Path::new("packages/nested")).unwrap();
    assert_eq!(tree, expected_tree);
    let indexed = run(&stage, &["ls-tree", "-r", "-z", "--full-tree", tree.as_str(), "--"]);
    let mut files = BTreeMap::new();
    for blob in git_wire::blobs(&indexed).unwrap() {
        let blob = blob.unwrap();
        let name = blob.path.as_path().to_str().unwrap();
        let data = run(&stage, &["cat-file", "blob", blob.oid.as_str()]);
        assert_eq!(data, match name { "wosy.toml" => &package[..], "code.wosy" => &code[..],
            _ => panic!("unexpected subtree file {name}") });
        files.insert(name.to_owned(), (blake3::hash(&data), blob.executable));
    }
    assert_eq!(files.len(), 2);
    let source_hash = fixture_original_v1(&files);
    let pin = LockedPackage {
        source: GitSource { origin: "../source repo".to_owned(),
            package_path: normalize_package_path("packages/nested").unwrap() },
        revision, source_hash,
    };
    let next_lock = PackageLock { packages: BTreeMap::from([("nested".to_owned(), pin.clone())]) }.render();
    let old = b"[package]\nname = \"project\"\n";
    let new = b"[package]\nname = \"project\"\n[dependencies.nested]\ngit = \"../source repo\"\npath = \"packages/nested\"\n";
    let old_lock = PackageLock::default().render();
    std::fs::write(project.join(MANIFEST), old).unwrap();
    std::fs::write(project.join(LOCKFILE), &old_lock).unwrap();

    for refused in [true, false] {
        let writer = Snapshot::open(&project, true).unwrap();
        assert_eq!(identity(&writer.root).unwrap(), identity(&project_handle).unwrap());
        let old_descriptor = security(&writer.existing(LOCKFILE).unwrap()).unwrap();
        let result = publish_replacement_pair(&writer, old, Some(old_lock.as_bytes()),
            new, next_lock.as_bytes(), || if refused {
                Err(io::Error::other("ordinary commit refused"))
            } else { Ok(()) });
        if refused {
            assert_eq!(result.unwrap_err().to_string(), "ordinary commit refused");
        } else {
            result.unwrap();
        }
        drop(writer);
        let reader = Snapshot::open(&project, false).unwrap();
        let (manifest, lock) = observe_clean_pair(&reader).unwrap();
        let pins = lock.unwrap();
        assert_eq!(security(&reader.existing(LOCKFILE).unwrap()).unwrap(), old_descriptor);
        if refused {
            assert_eq!(manifest, old);
            assert_eq!(pins, old_lock.as_bytes());
        } else {
            assert_eq!(manifest, new);
            let parsed = PackageLock::parse(String::from_utf8(pins).unwrap()).unwrap();
            assert_eq!(parsed.packages.get("nested"), Some(&pin));
        }
    }
    drop((stage_handle, source_handle, project_handle, parent));
}
