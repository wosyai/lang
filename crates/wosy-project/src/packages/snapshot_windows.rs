#[path = "windows_native_git_backend.rs"]
pub(in crate::packages) mod native_git_backend;
#[path = "windows_native_git_selection.rs"]
pub(in crate::packages) mod native_git_selection;

use crate::packages::windows_fs::{child, nt_result, open_root_with_access, remove_owned, security};
use super::{LOCKFILE, MANIFEST};
use std::{
    fs::File,
    io::{self, Read, Write},
    mem::{offset_of, size_of},
    os::windows::{fs::MetadataExt, io::AsRawHandle},
    path::Path,
};
use windows_sys::{
    Wdk::Storage::FileSystem::{
        FILE_CREATE, FILE_NON_DIRECTORY_FILE, FILE_OPEN, FILE_RENAME_INFORMATION,
        FILE_RENAME_POSIX_SEMANTICS, FILE_RENAME_REPLACE_IF_EXISTS, FileRenameInformationEx,
        NtSetInformationFile,
    },
    Win32::{
        Foundation::{GENERIC_READ, GENERIC_WRITE, HANDLE},
        Storage::FileSystem::{
            DELETE, FILE_ADD_FILE, FILE_ATTRIBUTE_REPARSE_POINT, FILE_ID_INFO, FILE_READ_ATTRIBUTES,
            FILE_SHARE_DELETE, FILE_SHARE_READ, FILE_SHARE_WRITE, FILE_STANDARD_INFO, FileIdInfo,
            FileStandardInfo, GetFileInformationByHandleEx, LOCKFILE_EXCLUSIVE_LOCK, LockFileEx,
            READ_CONTROL, UnlockFileEx,
        },
        System::IO::{IO_STATUS_BLOCK, OVERLAPPED},
    },
};

const SHARE: u32 = FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE;
const READ: u32 = GENERIC_READ | READ_CONTROL;

pub(super) const PAIR_READY: &str = ".wosy-pair-ready";
pub(super) const PAIR_PREPARED: &str = ".wosy-pair-prepared";

pub(in crate::packages) struct Snapshot {
    root: File,
    manifest: Lease,
    write_descriptor: Option<Vec<u8>>,
}

impl Snapshot {
    pub(super) fn open(path: &Path, writer: bool) -> io::Result<Self> {
        let access = FILE_READ_ATTRIBUTES | if writer { FILE_ADD_FILE } else { 0 };
        Self::open_held(open_root_with_access(path, access)?, writer)
    }

    fn open_held(root: File, writer: bool) -> io::Result<Self> {
        loop {
            let manifest = Lease::acquire(open_metadata(&root, MANIFEST)?, writer, 0)?;
            // A waiting command may have opened the prior generation before
            // the previous writer atomically replaced it.
            if identity(&manifest.0)? == identity(&open_metadata(&root, MANIFEST)?)? {
                let write_descriptor = writer.then(|| security(&manifest.0)).transpose()?;
                return Ok(Self { root, manifest, write_descriptor });
            }
        }
    }

    // Cooperating commands always inspect the marker under the manifest
    // lease. This is deliberately not a recovery operation: only a caller
    // with authority over the pending transaction may mutate its files.
    pub(super) fn require_clean_pair(&self) -> io::Result<()> {
        for marker in [PAIR_READY, PAIR_PREPARED, native_git_backend::READY, native_git_backend::PREPARED] {
            match self.existing(marker) {
                Err(error) if error.kind() == io::ErrorKind::NotFound => (),
                Ok(_) => return Err(io::Error::other("Windows dependency metadata publication pending")),
                Err(error) => return Err(io::Error::new(error.kind(),
                    format!("cannot inspect Windows dependency transaction marker {marker}: {error}"))),
            }
        }
        Ok(())
    }

    pub(super) fn existing(&self, name: &str) -> io::Result<File> {
        open_metadata(&self.root, name)
    }

    pub(super) fn publish(&self, prior: &[u8], lock: Option<&[u8]>, content: &[u8]) -> io::Result<()> {
        let descriptor = self.write_descriptor.as_deref()
            .ok_or_else(|| io::Error::other("manifest publication needs an exclusive lease"))?;
        let candidate = loop {
            let name = format!(".wosy-manifest-{}", uuid::Uuid::now_v7());
            match child(&self.root, &name, READ | GENERIC_WRITE | DELETE, FILE_SHARE_READ | FILE_SHARE_DELETE,
                        FILE_CREATE, FILE_NON_DIRECTORY_FILE) {
                Ok(file) => break file,
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(error),
            }
        };
        // Keep our owning handle even if acquiring the candidate's lock fails;
        // cleanup is by handle, never by a path that could now name another file.
        let mut candidate = candidate;
        let result = (|| {
            let next = Lease::acquire(candidate.try_clone()?, true, 0)?;
            if security(&candidate)? != descriptor {
                return Err(io::Error::other("cannot preserve manifest owner and access permissions"));
            }
            candidate.write_all(content)?;
            // The lease serializes cooperating Wosy commands only. An outside
            // editor can still change the target after this final validation:
            // the OS rename is atomic, but validation and rename are not a CAS.
            let live = open_metadata(&self.root, MANIFEST)?;
            if identity(&live)? != identity(&self.manifest.0)? || security(&live)? != descriptor
                || read(live)? != prior || self.read_optional_lock()?.as_deref() != lock
            {
                return Err(io::Error::other("project manifest or lock changed during package operation"));
            }
            if security(&candidate)? != descriptor {
                return Err(io::Error::other("staged manifest owner or access permissions changed"));
            }
            replace(&next.0, &self.root)
        })();
        match result {
            Ok(()) => Ok(()),
            Err(error) => match remove_owned(&candidate) {
                Ok(()) => Err(error),
                Err(cleanup) => Err(io::Error::new(error.kind(),
                    format!("{error}; cannot remove owned manifest stage: {cleanup}"))),
            },
        }
    }

    fn read_optional_lock(&self) -> io::Result<Option<Vec<u8>>> {
        match self.existing(LOCKFILE) {
            Ok(file) => read(file).map(Some),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(error),
        }
    }
}

fn read(mut file: File) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes)?;
    Ok(bytes)
}

fn open_metadata(root: &File, name: &str) -> io::Result<File> {
    let file = child(root, name, READ, SHARE, FILE_OPEN, FILE_NON_DIRECTORY_FILE)?;
    if file.metadata()?.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "project metadata is a reparse point"));
    }
    let mut info = FILE_STANDARD_INFO::default();
    // SAFETY: Queries the live handle into a matching output buffer.
    if unsafe { GetFileInformationByHandleEx(file.as_raw_handle(), FileStandardInfo,
        (&mut info as *mut FILE_STANDARD_INFO).cast(), size_of::<FILE_STANDARD_INFO>() as u32) } == 0 {
        return Err(io::Error::last_os_error());
    }
    if info.NumberOfLinks != 1 {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "project metadata is not singly linked"));
    }
    Ok(file)
}

fn region() -> OVERLAPPED {
    // Lock one byte outside the manifest's data; reads on other handles do not
    // conflict with this coordination range.
    let mut region = OVERLAPPED::default();
    region.Anonymous.Anonymous.OffsetHigh = 0x7fff_ffff;
    region.Anonymous.Anonymous.Offset = 0xffff_fffe;
    region
}

struct Lease(File);
impl Lease {
    fn acquire(file: File, exclusive: bool, flags: u32) -> io::Result<Self> {
        let flags = flags | if exclusive { LOCKFILE_EXCLUSIVE_LOCK } else { 0 };
        // SAFETY: This synchronous handle and its offset buffer live across the call.
        if unsafe { LockFileEx(file.as_raw_handle(), flags, 0, 1, 0, &mut region()) } == 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(Self(file))
    }
}
impl Drop for Lease {
    fn drop(&mut self) {
        // SAFETY: Release the exact range on the still-owned synchronous handle.
        unsafe { UnlockFileEx(self.0.as_raw_handle(), 0, 1, 0, &mut region()) };
    }
}

pub(in crate::packages) fn identity(file: &File) -> io::Result<(u64, [u8; 16])> {
    let mut id = FILE_ID_INFO::default();
    // SAFETY: Queries the live handle into a matching output buffer.
    if unsafe { GetFileInformationByHandleEx(file.as_raw_handle(), FileIdInfo,
        (&mut id as *mut FILE_ID_INFO).cast(), size_of::<FILE_ID_INFO>() as u32) } == 0 {
        return Err(io::Error::last_os_error());
    }
    Ok((id.VolumeSerialNumber, id.FileId.Identifier))
}

fn replace(file: &File, directory: &File) -> io::Result<()> {
    replace_named(file, directory, MANIFEST)
}

fn replace_named(file: &File, directory: &File, name: &str) -> io::Result<()> {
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
        root: directory.as_raw_handle(), len: 0, name: [0; 16],
    };
    let encoded = name.encode_utf16();
    if encoded.clone().count() > info.name.len() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "rename component is too long"));
    }
    for (destination, unit) in info.name.iter_mut().zip(encoded) {
        *destination = unit;
        info.len += 2;
    }
    let mut status = IO_STATUS_BLOCK::default();
    // SAFETY: Aligned rename record, exact UTF-16 buffer, live handles and synchronous I/O.
    nt_result(unsafe {
        NtSetInformationFile(file.as_raw_handle(), &mut status, (&info as *const Rename).cast(),
            offset_of!(Rename, name) as u32 + info.len, FileRenameInformationEx)
    })
}

#[cfg(test)]
mod metadata_handoff_tests {
    use super::*;
    use windows_sys::Win32::{
        Foundation::ERROR_LOCK_VIOLATION,
        Storage::FileSystem::LOCKFILE_FAIL_IMMEDIATELY,
    };

    impl Lease {
        fn try_lock(file: File, exclusive: bool) -> io::Result<Self> {
            Self::acquire(file, exclusive, LOCKFILE_FAIL_IMMEDIATELY)
        }
    }
    #[test]
    fn windows_manifest_lock_handoff_preserves_identity_and_permissions() {
        let workspace = std::env::temp_dir().join(format!("wosy-lock-test-{}", uuid::Uuid::now_v7()));
        std::fs::create_dir(&workspace).unwrap();
        struct Scratch(std::path::PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
        }
        let scratch = Scratch(workspace);
        let dir = open_root_with_access(&scratch.0, FILE_READ_ATTRIBUTES | FILE_ADD_FILE).unwrap();
        let open = || child(&dir, MANIFEST, READ, SHARE, FILE_OPEN, FILE_NON_DIRECTORY_FILE).unwrap();
        let stage = |name| child(&dir, name, READ | GENERIC_WRITE | DELETE, SHARE,
                                 FILE_CREATE, FILE_NON_DIRECTORY_FILE).unwrap();
        let mut original = stage(MANIFEST);
        original.write_all(b"old").unwrap();
        drop(original);

        let reader_a = Lease::try_lock(open(), false).unwrap();
        let reader_b = Lease::try_lock(open(), false).unwrap();
        let rejected = Lease::try_lock(open(), true).err().unwrap();
        assert_eq!(rejected.raw_os_error(), Some(ERROR_LOCK_VIOLATION as i32));
        drop((reader_a, reader_b));

        let old = Lease::try_lock(open(), true).unwrap();
        let stale = open();
        let original_id = identity(&old.0).unwrap();
        let original_security = security(&old.0).unwrap();
        let mut candidate = stage("candidate");
        let mut bytes = String::new();
        assert!(crate::packages::windows_fs::rename_manifest(&candidate, &dir).is_err());
        open().read_to_string(&mut bytes).unwrap();
        assert_eq!(bytes, "old");
        candidate.write_all(b"new").unwrap();
        let new_id = identity(&candidate).unwrap();
        assert_ne!(original_id, new_id);
        assert_eq!(original_security, security(&candidate).unwrap());
        let next = Lease::try_lock(candidate, true).unwrap();

        replace(&next.0, &dir).unwrap();
        assert_eq!(identity(&stale).unwrap(), original_id);
        assert_eq!(identity(&open()).unwrap(), new_id);
        assert_eq!(security(&open()).unwrap(), original_security);
        let rejected = Lease::try_lock(open(), false).err().unwrap();
        assert_eq!(rejected.raw_os_error(), Some(ERROR_LOCK_VIOLATION as i32));
        drop(old);
        let stale = Lease::try_lock(stale, false).unwrap();
        assert_ne!(identity(&stale.0).unwrap(), identity(&open()).unwrap());
        drop((stale, next));

        let current = Lease::try_lock(open(), false).unwrap();
        bytes.clear();
        (&current.0).read_to_string(&mut bytes).unwrap();
        assert_eq!(bytes, "new");
    }

    #[test]
    fn windows_snapshot_publishes_manifest_but_not_lockfile() {
        let workspace = std::env::temp_dir().join(format!("wosy-snapshot-test-{}", uuid::Uuid::now_v7()));
        std::fs::create_dir(&workspace).unwrap();
        struct Scratch(std::path::PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
        }
        let scratch = Scratch(workspace);
        std::fs::write(scratch.0.join(MANIFEST), b"old").unwrap();
        std::fs::write(scratch.0.join(LOCKFILE), b"pins").unwrap();
        let reader = Snapshot::open(&scratch.0, false).unwrap();
        assert_eq!(read(reader.existing(MANIFEST).unwrap()).unwrap(), b"old");
        drop(reader);

        let writer = Snapshot::open(&scratch.0, true).unwrap();
        assert!(writer.publish(b"stale", Some(b"pins"), b"new").is_err());
        assert!(writer.publish(b"old", Some(b"stale"), b"new").is_err());
        assert_eq!(read(writer.existing(MANIFEST).unwrap()).unwrap(), b"old");
        assert_eq!(std::fs::read_dir(&scratch.0).unwrap().count(), 2);
        writer.publish(b"old", Some(b"pins"), b"new").unwrap();
        drop(writer);

        let reader = Snapshot::open(&scratch.0, false).unwrap();
        assert_eq!(read(reader.existing(MANIFEST).unwrap()).unwrap(), b"new");
        assert_eq!(read(reader.existing(LOCKFILE).unwrap()).unwrap(), b"pins");
        assert_eq!(std::fs::read_dir(&scratch.0).unwrap().count(), 2);
    }

}

#[test]
fn transaction_admission_refuses_prepared_markers_and_invalid_metadata() {
    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
    }
    let root = std::env::temp_dir().join(format!("wosy-pair-admission-{}", uuid::Uuid::now_v7()));
    std::fs::create_dir(&root).unwrap();
    let root = Scratch(root);
    std::fs::write(root.0.join(MANIFEST), b"[package]\nname = \"private\"\n").unwrap();
    std::fs::write(root.0.join(LOCKFILE), b"unchanged lock").unwrap();
    let open = |write| Snapshot::open(&root.0, write).unwrap();
    open(false).require_clean_pair().unwrap();

    let stage = root.0.join(PAIR_PREPARED);
    std::fs::write(&stage, b"not recovery authority").unwrap();
    for writer in [false, true] {
        assert!(open(writer).require_clean_pair().unwrap_err().to_string().contains("publication pending"));
    }
    assert_eq!(std::fs::read(&stage).unwrap(), b"not recovery authority");
    assert_eq!(std::fs::read(root.0.join(LOCKFILE)).unwrap(), b"unchanged lock");
    std::fs::remove_file(&stage).unwrap();
    std::fs::create_dir(&stage).unwrap();
    assert!(open(false).require_clean_pair().is_err());
    std::fs::remove_dir(&stage).unwrap();
    open(false).require_clean_pair().unwrap();
}

#[path = "windows_pair_journal_gate.rs"]
mod pair_journal_gate;

#[cfg(test)]
#[path = "windows_owned_deps_alias_gate.rs"]
mod owned_deps_alias_gate;
