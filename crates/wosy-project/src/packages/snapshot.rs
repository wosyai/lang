#[cfg(any(target_os = "linux", target_os = "macos"))]
use super::GitDirectory;
use super::{GitProject, LockedPackage, PackageLock, LOCKFILE};
use super::graph::GitRequirement;
#[cfg(windows)]
#[path = "snapshot_windows.rs"]
pub(super) mod windows;
use std::cell::OnceCell;
use std::collections::BTreeSet;
use std::fs::File;
#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
use std::fs::{self, OpenOptions};
use std::io::{self, Read};
#[cfg(not(windows))]
use std::io::Write;
use std::path::{Path, PathBuf};
#[cfg(not(windows))]
use std::sync::atomic::{AtomicU64, Ordering};

pub(super) const MANIFEST: &str = "wosy.toml";

/// One project metadata generation for cooperating Wosy commands. The
/// caller retains the guard through planning or publication.
pub(crate) struct ProjectSnapshot {
    root: PathBuf,
    directory_lock: Option<File>,
    #[cfg(windows)]
    pub(super) windows: windows::Snapshot,
    lock: Result<Option<Vec<u8>>, String>,
    parsed: OnceCell<Result<Option<PackageLock>, String>>,
}

impl ProjectSnapshot {
    pub(crate) fn reader(root: &Path) -> Result<Self, String> {
        Self::open(root, false)
    }

    pub(super) fn writer(root: &Path) -> Result<Self, String> {
        #[cfg(windows)]
        {
            let _ = root;
            Err("this project metadata operation currently requires Unix".to_owned())
        }
        #[cfg(not(windows))]
        Self::open(root, true)
    }

    pub(super) fn add_writer(root: &Path) -> Result<Self, String> {
        #[cfg(windows)]
        return Self::open(root, true);
        #[cfg(not(windows))]
        Self::writer(root)
    }

    #[cfg(all(windows, test))]
    pub(super) fn held_windows_sync(root: &Path) -> Result<Self, String> {
        Self::open_windows(root, true, false)
    }

    #[cfg(windows)]
    fn open_windows(root: &Path, writer: bool, clean: bool) -> Result<Self, String> {
        let root = root.canonicalize()
            .map_err(|error| format!("cannot resolve project root {}: {error}", root.display()))?;
        let windows = windows::Snapshot::open(&root, writer)
            .map_err(|error| format!("cannot lock project metadata: {error}"))?;
        if clean { windows.require_clean_pair().map_err(|error| error.to_string())?; }
        Ok(Self { root, directory_lock: None, windows, lock: Ok(None), parsed: OnceCell::new() }.capture_lock())
    }

    #[cfg(windows)]
    pub(super) fn native_writer(root: &Path) -> Result<Self, String> {
        let root = root.canonicalize().map_err(|error| format!("cannot resolve project root: {error}"))?;
        let windows = windows::Snapshot::open(&root, true)
            .map_err(|error| format!("cannot lock project metadata: {error}"))?;
        windows::native_git_backend::resume(&windows, &root)?;
        windows.require_clean_pair().map_err(|error| error.to_string())?;
        Ok(Self { root, directory_lock: None, windows, lock: Ok(None), parsed: OnceCell::new() }.capture_lock())
    }

    pub(super) fn sync(root: &Path) -> Result<Self, String> {
        // Outside Unix only local, read-only behavior is inherited.
        Self::open(root, cfg!(unix))
    }

    #[cfg(windows)]
    fn open(root: &Path, writer: bool) -> Result<Self, String> {
        Self::open_windows(root, writer, true)
    }

    #[cfg(not(windows))]
    fn open(root: &Path, writer: bool) -> Result<Self, String> {
        let root = root.canonicalize()
            .map_err(|error| format!("cannot resolve project root {}: {error}", root.display()))?;

        let directory_lock = platform::lock_file(&root, writer)
            .map_err(|error| format!("cannot lock project metadata: {error}"))?;
        let snapshot = Self {
            root,
            directory_lock,

            lock: Ok(None),
            parsed: OnceCell::new(),
        };
        Ok(snapshot.capture_lock())
    }

    #[cfg(all(windows, test))]
    fn from_selected_windows_generation(root: PathBuf, windows: windows::Snapshot) -> Self {
        Self { root, directory_lock: None, windows, lock: Ok(None), parsed: OnceCell::new() }.capture_lock()
    }

    fn capture_lock(mut self) -> Self {
        // Capture the bytes under the guard, but do not treat unrelated legacy
        // files as Wosy pin data until the package graph makes them relevant.
        self.lock = self.read_bytes(LOCKFILE);
        self
    }

    pub(crate) fn manifest(&self) -> Result<String, String> {
        let bytes = self.read_bytes(MANIFEST)?.ok_or_else(|| format!("project has no {MANIFEST}"))?;
        String::from_utf8(bytes).map_err(|_| format!("{MANIFEST} is not UTF-8"))
    }

    pub(super) fn root(&self) -> &Path {
        &self.root
    }

    fn read_bytes(&self, name: &str) -> Result<Option<Vec<u8>>, String> {
        #[cfg(windows)]
        let opened = self.windows.existing(name);
        #[cfg(not(windows))]
        let opened = platform::existing(&self.root, self.directory_lock.as_ref(), name);
        let mut file = match opened {
            Ok(file) => file,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(format!("cannot open {name}: {error}")),
        };
        if !file.metadata().map_err(|error| error.to_string())?.is_file() {
            return Err(format!("{name} must be a regular file"));
        }
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes).map_err(|error| format!("cannot read {name}: {error}"))?;
        Ok(Some(bytes))
    }

    pub(super) fn lock_bytes(&self) -> Result<Option<&[u8]>, String> {
        self.lock.as_ref().map(|lock| lock.as_deref()).map_err(Clone::clone)
    }

    pub(super) fn parsed_lock(&self) -> Result<Option<&PackageLock>, String> {
        self.parsed.get_or_init(|| {
            self.lock_bytes()?.map(|bytes| {
                let text = std::str::from_utf8(bytes).map_err(|_| format!("invalid {LOCKFILE}: not UTF-8"))?;
                PackageLock::parse(text.to_owned()).map_err(|error| format!("invalid {LOCKFILE}: {error}"))
            }).transpose()
        }).as_ref().map(|lock| lock.as_ref()).map_err(Clone::clone)
    }

    pub(super) fn pin_for(&self, name: &str, requirement: &GitRequirement) -> Result<&LockedPackage, String> {
        let lock = self.parsed_lock()?
            .ok_or_else(|| format!("Git dependencies require {LOCKFILE}; dep sync does not select revisions"))?;
        lock.pin_for_requirement(name, requirement)
    }

    pub(super) fn check_reached(&self, reached: &BTreeSet<String>) -> Result<(), String> {
        match self.parsed_lock() {
            Ok(Some(lock)) => lock.check_reached(reached),
            Ok(None) => Ok(()),
            Err(_) if reached.is_empty() => Ok(()),
            Err(error) => Err(error),
        }
    }

    // Init needs a held project root, not a public Git transaction.
    #[cfg(target_os = "macos")]
    pub(super) fn scaffold_project(&self) -> Result<GitProject, String> {
        let file = self.directory_lock.as_ref().expect("Darwin directory lock").try_clone()
            .map_err(|error| format!("cannot clone Darwin project directory handle: {error}"))?;
        Ok(GitProject { root: self.root.clone(), directory: GitDirectory::new(file)? })
    }

    pub(super) fn git_project(&self) -> Result<GitProject, String> {
        #[cfg(target_os = "linux")]
        {
            let file = self.directory_lock.as_ref().expect("Linux directory lock").try_clone()
                .map_err(|error| format!("cannot clone project directory handle: {error}"))?;
            Ok(GitProject { root: self.root.clone(), directory: GitDirectory::new(file)? })
        }
        #[cfg(windows)]
        { windows::native_git_backend::read_project(&self.windows, &self.root) }
        #[cfg(all(test, target_os = "macos"))]
        {
            // Native qualification exercises the real transaction code. Do
            // not claim public support before the exact Darwin run passes.
            let file = self.directory_lock.as_ref().expect("Darwin directory lock").try_clone()
                .map_err(|error| format!("cannot clone Darwin project directory handle: {error}"))?;
            Ok(GitProject { root: self.root.clone(), directory: GitDirectory::new(file)? })
        }
        #[cfg(all(target_os = "macos", not(test)))]
        {
            Err("native macOS Git package transactions require Darwin qualification".to_owned())
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
        {
            Err("Git package transactions are unsupported on this host".to_owned())
        }
    }

    pub(super) fn require_unchanged(&self, manifest: &str) -> Result<(), String> {
        let lock_changed = match &self.lock {
            Ok(before) => self.read_bytes(LOCKFILE)? != *before,
            Err(_) => false,
        };
        if self.manifest()? != manifest || lock_changed {
            return Err("project manifest or lock changed during package operation; nothing was published".to_owned());
        }
        Ok(())
    }

    #[cfg(windows)]
    pub(super) fn replace_local_manifest(&self, prior: &str, content: &str) -> Result<(), String> {
        let lock = self.lock_bytes()?;
        self.windows.publish(prior.as_bytes(), lock, content.as_bytes())
            .map_err(|error| format!("cannot publish {MANIFEST}: {error}"))
    }

    #[cfg(not(windows))]
    pub(super) fn replace_local_manifest(&self, _prior: &str, content: &str) -> Result<(), String> {
        let permissions = platform::open_manifest_to_replace(&self.root, self.directory_lock.as_ref())
            .and_then(|file| file.metadata())
            .map_err(|error| format!("cannot replace {MANIFEST}: {error}"))?
            .permissions();
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let serial = NEXT.fetch_add(1, Ordering::Relaxed);
            let name = format!(".wosy-manifest-{}-{serial}", std::process::id());
            let mut file = match platform::create(&self.root, self.directory_lock.as_ref(), &name) {
                Ok(file) => file,
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(format!("cannot stage {MANIFEST}: {error}")),
            };
            let result = (|| {
                file.write_all(content.as_bytes())?;
                file.set_permissions(permissions.clone())?;
                drop(file);
                platform::replace(&self.root, self.directory_lock.as_ref(), &name, MANIFEST)
            })();
            if let Err(error) = result {
                let _ = platform::remove(&self.root, self.directory_lock.as_ref(), &name);
                return Err(format!("cannot publish {MANIFEST}: {error}"));
            }
            return Ok(());
        }
    }
}

impl Drop for ProjectSnapshot {
    fn drop(&mut self) {
        if let Some(file) = &self.directory_lock {
            let _ = file.unlock();
        }
    }
}

#[cfg(not(windows))]
mod platform {
    use super::*;

    #[cfg(unix)]
    pub(super) fn lock_file(root: &Path, writer: bool) -> io::Result<Option<File>> {
        #[cfg(target_os = "macos")]
        let file = {
            use std::os::unix::fs::OpenOptionsExt;
            std::fs::OpenOptions::new().read(true)
                .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW_ANY | libc::O_NONBLOCK)
                .open(root)?
        };
        #[cfg(not(target_os = "macos"))]
        let file = File::open(root)?;
        if writer { file.lock()?; } else { file.lock_shared()?; }
        Ok(Some(file))
    }

    #[cfg(not(any(unix, windows)))]
    pub(super) fn lock_file(_: &Path, writer: bool) -> io::Result<Option<File>> {
        if writer {
            Err(io::Error::new(io::ErrorKind::Unsupported, "project metadata writes require a directory lock"))
        } else {
            Ok(None)
        }
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    mod operations {
        use super::*;
        use std::ffi::CString;
        use std::os::fd::{AsRawFd, FromRawFd};

        fn name(component: &str) -> io::Result<CString> {
            CString::new(component).map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "file name contains NUL"))
        }

        fn open(directory: &File, component: &str, flags: i32) -> io::Result<File> {
            let component = name(component)?;
            // SAFETY: the fd and component are live. A successful openat owns
            // a new descriptor. Names are fixed or generated by this module.
            // Darwin mode_t is u16 and is promoted to C int for openat varargs.
            #[cfg(target_os = "macos")]
            let mode = 0o666 as libc::c_int;
            #[cfg(target_os = "linux")]
            let mode = 0o666 as libc::mode_t;
            let fd = unsafe {
                libc::openat(directory.as_raw_fd(), component.as_ptr(),
                    flags | libc::O_CLOEXEC | libc::O_NONBLOCK, mode)
            };
            if fd < 0 { Err(io::Error::last_os_error()) } else {
                Ok(unsafe { File::from_raw_fd(fd) })
            }
        }

        pub(in crate::packages::snapshot) fn existing(_: &Path, dir: Option<&File>, component: &str) -> io::Result<File> {
            let flags = if component == LOCKFILE { libc::O_NOFOLLOW } else { 0 };
            open(dir.expect("POSIX directory lock"), component, libc::O_RDONLY | flags)
        }
        pub(in crate::packages::snapshot) fn open_manifest_to_replace(_: &Path, dir: Option<&File>) -> io::Result<File> {
            open(dir.expect("POSIX directory lock"), MANIFEST, libc::O_RDONLY | libc::O_NOFOLLOW)
        }

        pub(in crate::packages::snapshot) fn create(_: &Path, dir: Option<&File>, component: &str) -> io::Result<File> {
            open(dir.expect("POSIX directory lock"), component, libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW)
        }
        pub(in crate::packages::snapshot) fn replace(_: &Path, dir: Option<&File>, from: &str, to: &str) -> io::Result<()> {
            let from = name(from)?;
            let to = name(to)?;
            // SAFETY: the fd and names are valid for the call.
            let dir = dir.expect("POSIX directory lock").as_raw_fd();
            let result = unsafe { libc::renameat(dir, from.as_ptr(), dir, to.as_ptr()) };
            if result == 0 { Ok(()) } else { Err(io::Error::last_os_error()) }
        }
        pub(in crate::packages::snapshot) fn remove(_: &Path, dir: Option<&File>, component: &str) -> io::Result<()> {
            let component = name(component)?;
            // SAFETY: the fd and name are valid for the call.
            let dir = dir.expect("POSIX directory lock").as_raw_fd();
            let result = unsafe { libc::unlinkat(dir, component.as_ptr(), 0) };
            if result == 0 { Ok(()) } else { Err(io::Error::last_os_error()) }
        }
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
    mod operations {
        use super::*;
        pub(in crate::packages::snapshot) fn existing(root: &Path, _: Option<&File>, name: &str) -> io::Result<File> {
            File::open(root.join(name))
        }
        pub(in crate::packages::snapshot) fn open_manifest_to_replace(root: &Path, _: Option<&File>) -> io::Result<File> {
            let manifest = root.join(MANIFEST);
            if fs::symlink_metadata(&manifest)?.file_type().is_symlink() {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, "manifest is a symlink"));
            }
            File::open(manifest)
        }
        pub(in crate::packages::snapshot) fn create(root: &Path, _: Option<&File>, name: &str) -> io::Result<File> {
            OpenOptions::new().write(true).create_new(true).open(root.join(name))
        }
        pub(in crate::packages::snapshot) fn replace(root: &Path, _: Option<&File>, from: &str, to: &str) -> io::Result<()> {
            fs::rename(root.join(from), root.join(to))
        }
        pub(in crate::packages::snapshot) fn remove(root: &Path, _: Option<&File>, name: &str) -> io::Result<()> {
            fs::remove_file(root.join(name))
        }
    }

    #[cfg(not(windows))]
    pub(super) use operations::{create, existing, open_manifest_to_replace, remove, replace};
}

#[cfg(all(test, target_os = "macos"))]
mod darwin_tests {
    use super::*;

    #[test]
    fn metadata_replacement_remains_at_the_held_directory() {
        let outer = std::env::temp_dir().join(format!("wosy-darwin-metadata-{}", uuid::Uuid::now_v7()));
        std::fs::create_dir(&outer).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(outer.clone());
        let root = outer.join("project");
        let moved = outer.join("moved");
        std::fs::create_dir(&root).unwrap();
        let original = "[package]\nname = \"original\"\n";
        let replacement = "[package]\nname = \"replacement\"\n";
        let revised = "[package]\nname = \"revised\"\n";
        std::fs::write(root.join(MANIFEST), original).unwrap();
        std::fs::write(root.join(LOCKFILE), "original-lock").unwrap();
        let snapshot = ProjectSnapshot::writer(&root).unwrap();
        std::fs::rename(&root, &moved).unwrap();
        std::fs::create_dir(&root).unwrap();
        std::fs::write(root.join(MANIFEST), replacement).unwrap();
        std::fs::write(root.join(LOCKFILE), "replacement-lock").unwrap();
        assert_eq!(snapshot.manifest().unwrap(), original);
        assert_eq!(snapshot.lock_bytes().unwrap(), Some(b"original-lock".as_slice()));
        snapshot.require_unchanged(original).unwrap();
        snapshot.replace_local_manifest(original, revised).unwrap();
        assert_eq!(std::fs::read_to_string(moved.join(MANIFEST)).unwrap(), revised);
        assert_eq!(std::fs::read_to_string(root.join(MANIFEST)).unwrap(), replacement);
        assert_eq!(std::fs::read_to_string(root.join(LOCKFILE)).unwrap(), "replacement-lock");
    }
}
