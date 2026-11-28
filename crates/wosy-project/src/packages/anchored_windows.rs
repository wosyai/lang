//! Held Windows directory/source primitives, not dispatched by GitDirectory yet.
#![allow(dead_code)]
use super::*;
use crate::packages::windows_fs::{OwnedDescriptor, child, child_with_security, remove_owned};
use std::{ffi::OsString, mem::{offset_of, size_of}, os::windows::{ffi::OsStringExt,
    fs::MetadataExt, io::AsRawHandle}};
use windows_sys::{
    Wdk::Storage::FileSystem::{FILE_CREATE, FILE_DIRECTORY_FILE, FILE_OPEN},
    Win32::{
        Foundation::{ERROR_NO_MORE_FILES, GENERIC_READ},
        Storage::FileSystem::{
            DELETE, FILE_ADD_FILE, FILE_ADD_SUBDIRECTORY, FILE_ATTRIBUTE_REPARSE_POINT,
            FILE_ID_BOTH_DIR_INFO, FILE_ID_INFO, FILE_READ_ATTRIBUTES, FILE_SHARE_READ, FILE_SHARE_WRITE,
            FileIdBothDirectoryInfo, FileIdBothDirectoryRestartInfo, FileIdInfo, GetFileInformationByHandleEx,
            READ_CONTROL,
        },
    },
};

const SHARE: u32 = FILE_SHARE_READ | FILE_SHARE_WRITE;

// Relative NT calls must receive exactly one component; in particular they
// must never select an alternate stream or a reinterpret-able DOS leaf.
fn leaf(name: &std::ffi::OsStr) -> io::Result<&str> {
    let name = name.to_str().ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "non-UTF-8 Git path"))?;
    if name.is_empty() || matches!(name, "." | "..") || name.ends_with(['.', ' '])
        || name.contains(['\0', ':', '/', '\\'])
        || name.encode_utf16().count() > 255
    {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "invalid rooted Git component"));
    }
    Ok(name)
}

pub(super) fn open_relative(root: &File, path: &Path) -> io::Result<File> {
    let mut path = path.components().peekable();
    let mut directory = root.try_clone()?;
    if path.peek().is_none() {
        return Ok(directory);
    }
    while let Some(component) = path.next() {
        let Component::Normal(name) = component else {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a rooted relative Git path"));
        };
        let next = child(&directory, leaf(name)?, GENERIC_READ, SHARE, FILE_OPEN,
            if path.peek().is_some() { FILE_DIRECTORY_FILE } else { 0 })?;
        if next.metadata()?.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "Git tree entry is a reparse point"));
        }
        directory = next;
    }
    Ok(directory)
}

pub(super) fn directory_identity(dir: &File) -> io::Result<Vec<u8>> {
    let meta = dir.metadata()?;
    if !meta.is_dir() || meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected an ordinary held Git directory"));
    }
    let mut id = FILE_ID_INFO::default();
    // SAFETY: The handle and output struct are valid for this information class.
    let ok = unsafe { GetFileInformationByHandleEx(dir.as_raw_handle(), FileIdInfo,
        (&mut id as *mut FILE_ID_INFO).cast(), size_of::<FILE_ID_INFO>() as u32) };
    if ok == 0 { return Err(io::Error::last_os_error()); }
    let mut result = id.VolumeSerialNumber.to_le_bytes().to_vec();
    result.extend_from_slice(&id.FileId.Identifier);
    result.extend_from_slice(&meta.creation_time().to_le_bytes());
    Ok(result)
}

pub(super) fn visit_entries(dir: &File, mut visit: impl FnMut(OsString) -> io::Result<()>) -> io::Result<()> {
    // FILE_ID_BOTH_DIR_INFO requires aligned storage. Offsets and lengths
    // returned per record are checked before reading the variable name field.
    let mut buffer = [0u64; 1024];
    let mut class = FileIdBothDirectoryRestartInfo;
    let data_len = size_of::<[u64; 1024]>();
    let start = offset_of!(FILE_ID_BOTH_DIR_INFO, FileName);
    loop {
        // SAFETY: Aligned mutable output region and a live directory handle.
        let ok = unsafe { GetFileInformationByHandleEx(dir.as_raw_handle(), class,
            buffer.as_mut_ptr().cast(), data_len as u32) };
        if ok == 0 {
            let error = io::Error::last_os_error();
            if error.raw_os_error() == Some(ERROR_NO_MORE_FILES as i32) { return Ok(()); }
            return Err(error);
        }
        class = FileIdBothDirectoryInfo;
        // SAFETY: u64 buffer initialization covers the whole byte view.
        let bytes = unsafe { std::slice::from_raw_parts(buffer.as_ptr().cast::<u8>(), data_len) };
        let malformed = || io::Error::other("invalid Windows directory enumeration record");
        let mut offset = 0usize;
        loop {
            let record = bytes.get(offset..).ok_or_else(malformed)?;
            let read_u32 = |at: usize| -> io::Result<usize> {
                let raw = record.get(at..at + 4).ok_or_else(malformed)?;
                Ok(u32::from_le_bytes(raw.try_into().unwrap()) as usize)
            };
            let next = read_u32(offset_of!(FILE_ID_BOTH_DIR_INFO, NextEntryOffset))?;
            let length = read_u32(offset_of!(FILE_ID_BOTH_DIR_INFO, FileNameLength))?;
            let limit = if next == 0 { record.len() } else { next.min(record.len()) };
            let end = start.checked_add(length).ok_or_else(malformed)?;
            if length == 0 || length % 2 != 0 || end > limit {
                return Err(malformed());
            }
            let wide: Vec<_> = record[start..end].chunks_exact(2)
                .map(|pair| u16::from_le_bytes([pair[0], pair[1]])).collect();
            let name = OsString::from_wide(&wide);
            if name != "." && name != ".." {
                visit(name)?;
            }
            if next == 0 { break; }
            offset = offset.checked_add(next).ok_or_else(malformed)?;
        }
    }
}

pub(super) fn checked_held_path(file: &File) -> io::Result<PathBuf> {
    use crate::packages::windows_fs::open_root_with_access;
    use windows_sys::Win32::Storage::FileSystem::GetFinalPathNameByHandleW;
    // SAFETY: Live directory handle, canonical-name query with no buffer.
    let capacity = unsafe { GetFinalPathNameByHandleW(file.as_raw_handle(), std::ptr::null_mut(), 0, 0) };
    if capacity == 0 { return Err(io::Error::last_os_error()); }
    let mut wide = vec![0u16; capacity as usize];
    // SAFETY: Writable output of capacity UTF-16 units and live directory handle.
    let length = unsafe { GetFinalPathNameByHandleW(file.as_raw_handle(), wide.as_mut_ptr(), capacity, 0) };
    if length == 0 { return Err(io::Error::last_os_error()); }
    if length >= capacity { return Err(io::Error::other("held directory name changed while queried")); }
    use std::path::Prefix;
    let letters = &wide[..length as usize];
    let native = PathBuf::from(OsString::from_wide(letters));
    // This private local transport accepts the Win32 same-drive DOS spelling,
    // not a device or remote namespace, after checking both held identities.
    let git_path = match native.components().next() {
        Some(Component::Prefix(prefix)) => match prefix.kind() {
            Prefix::VerbatimDisk(_) => PathBuf::from(OsString::from_wide(&letters[4..])),
            Prefix::Disk(_) => native.clone(),
            _ => return Err(io::Error::other("expected the owned local DOS drive")),
        },
        _ => return Err(io::Error::other("held Windows path is not absolute")),
    };
    let rooted = directory_identity(file)?;
    for spelling in [&native, &git_path] {
        if directory_identity(&open_root_with_access(spelling, FILE_READ_ATTRIBUTES)?)? != rooted {
            return Err(io::Error::other("held directory name refers to different storage"));
        }
    }
    Ok(git_path)
}

#[derive(Debug)]
pub(super) struct PrivateStage(File);

impl PrivateStage {
    pub(super) fn create(root: &File, name: &std::ffi::OsStr) -> io::Result<Self> {
        let name = leaf(name)?;
        let descriptor = OwnedDescriptor::from_sddl("D:P(A;OICI;FA;;;OW)(A;OICI;FA;;;SY)")?;
        let file = child_with_security(root, name,
            GENERIC_READ | DELETE | READ_CONTROL | FILE_ADD_SUBDIRECTORY | FILE_ADD_FILE | FILE_READ_ATTRIBUTES,
            SHARE, FILE_CREATE, FILE_DIRECTORY_FILE, Some(&descriptor));
        file.map(Self)
    }

    pub(super) fn reopen(root: &File, name: &std::ffi::OsStr, expected: &[u8]) -> io::Result<Self> {
        let file = child(root, leaf(name)?, GENERIC_READ | DELETE | FILE_READ_ATTRIBUTES,
            SHARE, FILE_OPEN, FILE_DIRECTORY_FILE)?;
        if directory_identity(&file)? != expected {
            return Err(io::Error::other("retired generation directory identity differs"));
        }
        Ok(Self(file))
    }

    pub(super) fn file(&self) -> &File { &self.0 }

    // Removal is explicit, empty-only, rooted in this owned handle, and never
    // scans a path or recursively deletes data left by a failed operation.
    pub(super) fn remove_empty(self) -> io::Result<()> { remove_owned(&self.0) }

    /// Dispose of this private stage after all borrowers and child processes
    /// have finished. Each descendant is opened relative to its held parent.
    pub(super) fn remove_tree(self) -> io::Result<()> {
        struct Frame {
            file: File,
            remaining: std::vec::IntoIter<OsString>,
        }
        fn frame(file: File) -> io::Result<Frame> {
            let mut names = Vec::new();
            visit_entries(&file, |name| { names.push(name); Ok(()) })?;
            Ok(Frame { file, remaining: names.into_iter() })
        }
        let mut frames = vec![frame(self.0)?];
        while let Some(parent) = frames.last_mut() {
            let Some(name) = parent.remaining.next() else {
                let finished = frames.pop().expect("current directory frame");
                remove_owned(&finished.file)?;
                continue;
            };
            let name = leaf(&name)?;
            // Open for deletion without sharing delete/write. Metadata and
            // disposal use this exact handle, never a later path lookup.
            let owned = child(&parent.file, name, GENERIC_READ | DELETE,
                FILE_SHARE_READ, FILE_OPEN, 0)
                .map_err(|error| io::Error::new(error.kind(),
                    format!("cannot open private stage entry {name}: {error}")))?;
            let metadata = owned.metadata()?;
            if metadata.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
                return Err(io::Error::new(io::ErrorKind::InvalidInput,
                    "private stage entry is a reparse point; stage retained"));
            }
            if metadata.is_dir() {
                frames.push(frame(owned)?);
            } else if metadata.is_file() {
                let result = if metadata.permissions().readonly() {
                    remove_readonly_regular_residue(&owned)
                } else {
                    remove_owned(&owned)
                };
                result.map_err(|error| io::Error::new(error.kind(),
                    format!("cannot remove private stage file {name}: {error}")))?;
            } else {
                return Err(io::Error::new(io::ErrorKind::InvalidInput,
                    "private stage entry is not a directory or regular file; stage retained"));
            }
        }
        Ok(())
    }
}

// Git can leave read-only objects. Ignore the DOS attribute only for a
// regular residue file already opened for DELETE under the private stage;
// never modify the attribute or request altered ACLs.
fn remove_readonly_regular_residue(file: &File) -> io::Result<()> {
    use crate::packages::windows_fs::nt_result;
    use windows_sys::{
        Wdk::Storage::FileSystem::{
            FILE_DISPOSITION_DELETE, FILE_DISPOSITION_IGNORE_READONLY_ATTRIBUTE,
            FILE_DISPOSITION_INFORMATION_EX, FileDispositionInformationEx, NtSetInformationFile,
        },
        Win32::System::IO::IO_STATUS_BLOCK,
    };
    let info = FILE_DISPOSITION_INFORMATION_EX {
        Flags: FILE_DISPOSITION_DELETE | FILE_DISPOSITION_IGNORE_READONLY_ATTRIBUTE,
    };
    let mut status = IO_STATUS_BLOCK::default();
    // SAFETY: The synchronous, DELETE-authorized handle, status and exact
    // disposition record are live. No POSIX mode or permission changes.
    nt_result(unsafe { NtSetInformationFile(file.as_raw_handle(), &mut status,
        (&info as *const FILE_DISPOSITION_INFORMATION_EX).cast(),
        size_of::<FILE_DISPOSITION_INFORMATION_EX>() as u32, FileDispositionInformationEx) })
}

#[test]
fn windows_detached_rooted_read_and_private_empty_stage() {
    use crate::packages::windows_fs::open_root;
    use std::{ffi::OsStr, fs};
    struct Scratch(PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }
    let path = std::env::temp_dir().join(format!("wosy-anchored-gate-{}", uuid::Uuid::now_v7()));
    fs::create_dir(&path).unwrap();
    let scratch = Scratch(path);
    fs::create_dir(scratch.0.join("package")).unwrap();
    fs::write(scratch.0.join("package/code.wosy"), b"code").unwrap();
    let root = open_root(&scratch.0).unwrap();
    let package = open_relative(&root, Path::new("package")).unwrap();
    let mut entries = Vec::new();
    visit_entries(&package, |name| { entries.push(name); Ok(()) }).unwrap();
    assert_eq!(entries, [OsString::from("code.wosy")]);
    let mut source = open_relative(&root, Path::new("package/code.wosy")).unwrap();
    let mut bytes = Vec::new();
    source.read_to_end(&mut bytes).unwrap();
    assert_eq!(bytes, b"code");
    let stage = PrivateStage::create(&root, OsStr::new("private stage")).unwrap();
    assert!(stage.file().metadata().unwrap().is_dir());
    assert!(PrivateStage::create(&root, OsStr::new("private stage")).is_err());
    visit_entries(stage.file(), |_| Err(io::Error::other("new stage must be empty"))).unwrap();
    stage.remove_empty().unwrap();
    assert!(!scratch.0.join("private stage").exists());
}

#[test]
fn windows_detached_git_directory_routes_nested_reads_and_private_stage() {
    use crate::packages::windows_fs::open_root;
    use std::fs;
    struct Scratch(PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }
    let path = std::env::temp_dir().join(format!("wosy-gitdir-gate-{}", uuid::Uuid::now_v7()));
    fs::create_dir(&path).unwrap();
    let scratch = Scratch(path);
    fs::create_dir(scratch.0.join("pkg")).unwrap();
    fs::write(scratch.0.join("pkg/wosy.toml"), b"manifest").unwrap();
    let root = GitDirectory::new_detached_windows(open_root(&scratch.0).unwrap()).unwrap();
    let package = root.directory(Path::new("pkg")).unwrap().unwrap();
    assert_ne!(root, package);
    assert_eq!(package.entries().unwrap(), [OsString::from("wosy.toml")]);
    assert_eq!(package.read_text(Path::new("wosy.toml")).unwrap().as_deref(), Some("manifest"));
    let stage = root.detached_private_stage(Path::new("private stage")).unwrap();
    let stage_reader = stage.directory().unwrap();
    assert_eq!(stage_reader, stage.directory().unwrap());
    assert!(stage_reader.entries().unwrap().is_empty());
    drop(stage_reader);
    stage.remove_empty().unwrap();
    assert!(root.directory(Path::new("private stage")).unwrap().is_none());
}

#[test]
fn windows_detached_private_stage_removes_ordinary_nested_residue() {
    use crate::packages::windows_fs::open_root;
    use std::fs;
    struct Scratch(PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }
    let path = std::env::temp_dir().join(format!("wosy-git-stage-clean-{}", uuid::Uuid::now_v7()));
    fs::create_dir(&path).unwrap();
    let scratch = Scratch(path);
    fs::write(scratch.0.join("sibling"), b"outside stage").unwrap();
    let root = GitDirectory::new_detached_windows(open_root(&scratch.0).unwrap()).unwrap();
    let stage = root.detached_private_stage(Path::new("stage")).unwrap();
    let stage_path = scratch.0.join("stage");
    fs::create_dir_all(stage_path.join("objects/pack")).unwrap();
    fs::write(stage_path.join("objects/pack/scratch.pack"), b"residue").unwrap();
    let readonly = stage_path.join("objects/pack/scratch.pack");
    let mut permissions = fs::metadata(&readonly).unwrap().permissions();
    permissions.set_readonly(true);
    fs::set_permissions(&readonly, permissions).unwrap();
    assert!(fs::metadata(&readonly).unwrap().permissions().readonly());
    fs::write(stage_path.join("FETCH_HEAD"), b"ordinary residue").unwrap();
    let reader = stage.directory().unwrap();
    let file = reader.source(Path::new("objects/pack/scratch.pack")).unwrap().unwrap();
    assert_eq!(file.metadata().unwrap().len(), 7);
    drop((file, reader));
    stage.remove_tree().unwrap();
    assert!(root.directory(Path::new("stage")).unwrap().is_none());
    assert_eq!(root.read_text(Path::new("sibling")).unwrap().as_deref(), Some("outside stage"));
}

#[test]
fn windows_detached_private_git_fetch_cleans_held_stage() {
    use crate::packages::windows_fs::{
        open_root, windows_git_conformance::{git, private_root},
    };
    use std::{ffi::OsStr, fs};
    use windows_sys::Win32::Storage::FileSystem::GetFinalPathNameByHandleW;

    fn held_path(file: &File) -> io::Result<PathBuf> {
        // SAFETY: A live handle and zero buffer size request the required size.
        let capacity = unsafe { GetFinalPathNameByHandleW(file.as_raw_handle(),
            std::ptr::null_mut(), 0, 0) };
        if capacity == 0 { return Err(io::Error::last_os_error()); }
        let mut wide = vec![0u16; capacity as usize];
        // SAFETY: The allocated output buffer is writable for capacity elements.
        let written = unsafe { GetFinalPathNameByHandleW(file.as_raw_handle(),
            wide.as_mut_ptr(), capacity, 0) };
        if written == 0 { return Err(io::Error::last_os_error()); }
        if written >= capacity { return Err(io::Error::other("held stage path changed while queried")); }
        Ok(PathBuf::from(OsString::from_wide(&wide[..written as usize])))
    }

    struct Scratch(PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }
    let path = std::env::temp_dir().canonicalize().unwrap()
        .join(format!("wosy held fetch {}", uuid::Uuid::now_v7()));
    private_root(&path);
    let scratch = Scratch(path);
    let owner = open_root(&scratch.0).unwrap();
    let source_handle = child(&owner, "source repo", GENERIC_READ | FILE_ADD_FILE | FILE_ADD_SUBDIRECTORY,
        SHARE, FILE_CREATE, FILE_DIRECTORY_FILE).unwrap();
    let root = GitDirectory::new_detached_windows(owner).unwrap();
    let stage = root.detached_private_stage(Path::new("private stage")).unwrap();
    let stage_reader = stage.directory().unwrap();
    let stage_path = held_path(&stage_reader.file).unwrap();
    let source_path = held_path(&source_handle).unwrap();
    assert_eq!(stage_path.parent(), Some(scratch.0.as_path()));
    assert_eq!(source_path.parent(), Some(scratch.0.as_path()));
    assert_eq!(stage_path.file_name(), Some(OsStr::new("private stage")));
    assert_eq!(source_path.file_name(), Some(OsStr::new("source repo")));
    fs::write(scratch.0.join("outside"), b"not stage-owned").unwrap();

    let run = |cwd: &Path, args: &[&str]| git(cwd, &args.iter().map(OsStr::new).collect::<Vec<_>>());
    run(&source_path, &["init", "--quiet", "--template="]);
    fs::write(source_path.join("wosy.toml"), b"ordinary local package\n").unwrap();
    run(&source_path, &["add", "--", "wosy.toml"]);
    run(&source_path, &["-c", "user.name=Wosy fixture", "-c", "user.email=fixture@example.invalid",
        "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "fixture"]);
    let expected = run(&source_path, &["rev-parse", "HEAD"]);
    run(&stage_path, &["init", "--bare", "--quiet", "--template="]);
    run(&stage_path, &["fetch", "--quiet", "--no-tags", "--", "../source repo", "HEAD"]);
    assert_eq!(run(&stage_path, &["rev-parse", "FETCH_HEAD"]), expected);
    assert_eq!(run(&stage_path, &["cat-file", "blob", "FETCH_HEAD:wosy.toml"]), b"ordinary local package\n");
    assert!(stage_reader.directory(Path::new("objects")).unwrap().is_some());
    assert!(stage_reader.source(Path::new("FETCH_HEAD")).unwrap().is_some());

    // All subprocesses have returned, and all reader handles are closed before
    // the one owned stage is cleaned. Any disposal error fails this test.
    drop(stage_reader);
    stage.remove_tree().unwrap();
    assert!(root.directory(Path::new("private stage")).unwrap().is_none());
    assert_eq!(root.read_text(Path::new("outside")).unwrap().as_deref(), Some("not stage-owned"));
    assert_eq!(run(&source_path, &["rev-parse", "HEAD"]), expected);
}
