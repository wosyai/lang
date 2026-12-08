use std::fs::File;
use std::io::{self, Read};
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::sync::Arc;

#[cfg(windows)]
#[path = "anchored_windows.rs"]
mod windows_backend;

/// A directory already opened without following links. Clones retain that
/// same directory, not a path that could later name a different directory.
#[derive(Clone, Debug)]
pub struct GitDirectory {
    file: Arc<File>,
    identity: Vec<u8>,
    #[cfg(windows)]
    detached_windows: bool,
    #[cfg(windows)]
    windows_stage: Option<Arc<WindowsStageLease>>,
    #[cfg(windows)]
    windows_generation: Option<Arc<File>>,
}

impl PartialEq for GitDirectory {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity
    }
}
impl Eq for GitDirectory {}

impl GitDirectory {
    #[cfg(all(test, target_os = "linux"))]
    pub(super) fn project(root: &Path) -> Result<(PathBuf, Self), String> {
        let canonical = root
            .canonicalize()
            .map_err(|error| format!("cannot resolve Git project root {}: {error}", root.display()))?;
        let file = platform::open_absolute_directory(&canonical)
            .map_err(|error| format!("cannot open Git project root {}: {error}", canonical.display()))?;
        Ok((canonical, Self::new(file)?))
    }

    pub(super) fn new(file: File) -> Result<Self, String> {
        let identity = platform::identity(&file)
            .map_err(|error| format!("cannot identify Git directory: {error}"))?;
        Ok(Self {
            file: Arc::new(file), identity,
            #[cfg(windows)]
            detached_windows: false,
            #[cfg(windows)]
            windows_stage: None,
            #[cfg(windows)]
            windows_generation: None,
        })
    }

    #[cfg(windows)]
    #[allow(dead_code)]
    pub(super) fn new_detached_windows(file: File) -> Result<Self, String> {
        let identity = windows_backend::directory_identity(&file)
            .map_err(|error| format!("cannot identify held Windows Git directory: {error}"))?;
        Ok(Self { file: Arc::new(file), identity, detached_windows: true,
            windows_stage: None,
            #[cfg(windows)]
            windows_generation: None,
        })
    }

    #[cfg(windows)]
    pub(super) fn pin_windows_generation(mut self) -> Self {
        self.windows_generation = Some(self.file.clone());
        self
    }

    #[cfg(windows)]
    pub(super) fn dispose_retired_windows_generation(&self, label: &Path, expected: &[u8]) -> io::Result<()> {
        if !self.detached_windows {
            return Err(io::Error::other("native generation disposal requires a held Windows root"));
        }
        one_component(label)?;
        windows_backend::PrivateStage::reopen(&self.file, label.as_os_str(), expected)?.remove_tree()
    }

    pub(super) fn identity(&self) -> &[u8] {
        &self.identity
    }

    pub(crate) fn directory(&self, relative: &Path) -> Result<Option<Self>, String> {
        let Some(file) = self.open(relative)? else { return Ok(None) };
        if file.metadata().map_err(|error| describe(relative, error))?.is_dir() {
            self.with_opened_child(file).map(Some)
        } else {
            Err(format!("Git path {} must be a directory, not a symlink or file", relative.display()))
        }
    }

    pub(super) fn with_opened_child(&self, file: File) -> Result<Self, String> {
        #[cfg(windows)]
        if self.detached_windows {
            let child = Self::new_detached_windows(file)?;
            return Ok(Self { windows_stage: self.windows_stage.clone(),
                windows_generation: self.windows_generation.clone(), ..child });
        }
        Self::new(file)
    }

    /// Open an editable source without following links. The caller reads this
    /// exact opened handle; it must not reopen the path by name.
    pub fn source(&self, relative: &Path) -> Result<Option<File>, String> {
        let Some(file) = self.open(relative)? else { return Ok(None) };
        if file.metadata().map_err(|error| describe(relative, error))?.is_file() {
            Ok(Some(file))
        } else {
            Err(format!("Git path {} must be a regular file", relative.display()))
        }
    }

    /// List declared checker sources through the verified package handle.
    /// Display paths are relative labels only; no host path is opened.
    #[cfg(feature = "internal-checker")]
    #[doc(hidden)]
    pub fn declared_checker_sources(
        &self, source: &crate::PackageRelativePath,
    ) -> Result<Vec<crate::PackageRelativePath>, String> {
        let base = source.as_path();
        let reserved = |name: &std::ffi::OsStr| matches!(name.to_str(),
            Some(".git" | ".wosy" | "deps" | "patches" | "references"));
        if base.components().any(|part| matches!(part, Component::Normal(name) if reserved(name))) {
            return Err("declared package source root uses a reserved directory".to_owned());
        }
        let source_directory = self.directory(base)?.ok_or_else(|| "declared Git package source root is missing".to_owned())?;
        let mut paths = Vec::new();
        let mut pending = vec![(base.to_path_buf(), source_directory)];
        while let Some((path, directory)) = pending.pop() {
            if let Some(manifest) = directory.read_text(Path::new("wosy.toml"))? {
                crate::ProjectContext::package_identity_from_text(manifest)?;
                if path == base { return Err("declared package source root is a separate package".to_owned()); }
                continue;
            }
            let mut entries = directory.entries().map_err(|error| describe(&path, error))?;
            entries.sort();
            for name in entries {
                if reserved(&name) { continue; }
                let name = Path::new(&name);
                one_component(name).map_err(|error| describe(name, error))?;
                let child = path.join(name);
                let file = directory.open(name)?.ok_or_else(|| format!("Git package entry {} disappeared", child.display()))?;
                let ty = file.metadata().map_err(|error| describe(&child, error))?.file_type();
                if ty.is_dir() {
                    pending.push((child, directory.with_opened_child(file)?));
                } else if child.extension().is_some_and(|extension| extension == "w") {
                    if !ty.is_file() { return Err(format!("Git package source {} is not a regular file", child.display())); }
                    paths.push(crate::PackageRelativePath::source_file(child)?);
                }
            }
        }
        paths.sort_unstable();
        Ok(paths)
    }

    pub(crate) fn read_text(&self, relative: &Path) -> Result<Option<String>, String> {
        let Some(mut file) = self.source(relative)? else { return Ok(None) };
        let mut text = String::new();
        file.read_to_string(&mut text).map_err(|error| describe(relative, error))?;
        Ok(Some(text))
    }

    pub(super) fn open(&self, relative: &Path) -> Result<Option<File>, String> {
        crate::PackageRelativePath::new(relative.to_path_buf())?;
        #[cfg(windows)]
        let opened = if self.detached_windows {
            windows_backend::open_relative(&self.file, relative)
        } else {
            platform::open_relative(&self.file, relative)
        };
        #[cfg(not(windows))]
        let opened = platform::open_relative(&self.file, relative);
        match opened {
            Ok(file) => Ok(Some(file)),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(describe(relative, error)),
        }
    }

    pub(super) fn entries(&self) -> io::Result<Vec<std::ffi::OsString>> {
        #[cfg(windows)]
        if self.detached_windows {
            let mut names = Vec::new();
            windows_backend::visit_entries(&self.file, |name| { names.push(name); Ok(()) })?;
            return Ok(names);
        }
        platform::entries(&self.file)
    }

    #[cfg(windows)]
    #[allow(dead_code)]
    pub(super) fn detached_private_stage(&self, name: &Path) -> io::Result<DetachedWindowsStage> {
        if !self.detached_windows {
            return Err(io::Error::other("private stage requires detached Windows directory owner"));
        }
        one_component(name)?;
        windows_backend::PrivateStage::create(&self.file, name.as_os_str()).map(DetachedWindowsStage)
    }

    #[cfg(windows)]
    pub(super) fn detached_private_rename_target(&self, name: &Path) -> io::Result<DetachedWindowsStage> {
        if !self.detached_windows {
            return Err(io::Error::other("private generation requires detached Windows directory owner"));
        }
        one_component(name)?;
        windows_backend::PrivateStage::create_rename_target(&self.file, name.as_os_str())
            .map(DetachedWindowsStage)
    }

    #[cfg(windows)]
    pub(super) fn is_detached_windows(&self) -> bool { self.detached_windows }

    #[cfg(windows)]
    pub(super) fn owned_transport_stage(&self, name: &Path) -> Result<(Self, Arc<WindowsStageLease>), String> {
        let owner = self.detached_private_stage(name).map_err(|error| error.to_string())?;
        let dir = owner.directory()?;
        let lease = Arc::new(WindowsStageLease {
            owner: Some(owner), preserve: std::sync::atomic::AtomicBool::new(false),
        });
        Ok((Self { windows_stage: Some(lease.clone()), ..dir }, lease))
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    pub(super) fn entry_names(
        &self,
    ) -> io::Result<impl Iterator<Item = io::Result<std::ffi::OsString>>> {
        platform::entry_names(&self.file)
    }

    pub(super) fn mkdir(&self, name: &Path) -> io::Result<()> {
        one_component(name)?;
        platform::mkdir(&self.file, name, 0o777)
    }

    #[cfg(any(target_os = "macos", all(test, target_os = "linux")))]
    pub(super) fn create_private_file(&self, name: &Path) -> io::Result<File> {
        use std::ffi::CString;
        use std::os::fd::{AsRawFd, FromRawFd};
        use std::os::unix::ffi::OsStrExt;
        one_component(name)?;
        let name = CString::new(name.as_os_str().as_bytes())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "path contains NUL"))?;
        // SAFETY: the held directory and C basename are live; an initial file
        // must be created exclusively, never reopened or followed.
        // Darwin mode_t is u16 and is promoted to C int for openat varargs.
        #[cfg(target_os = "macos")]
        let mode = 0o666 as libc::c_int;
        #[cfg(target_os = "linux")]
        let mode = 0o666 as libc::mode_t;
        let fd = unsafe {
            libc::openat(self.file.as_raw_fd(), name.as_ptr(),
                libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                mode)
        };
        if fd < 0 { Err(io::Error::last_os_error()) } else {
            // SAFETY: openat created a fresh descriptor that we own.
            Ok(unsafe { File::from_raw_fd(fd) })
        }
    }

    pub(super) fn mkdir_private(&self, name: &Path) -> io::Result<()> {
        one_component(name)?;
        platform::mkdir(&self.file, name, 0o700)
    }

    pub(super) fn remove_empty_directory(&self, name: &Path) -> io::Result<()> {
        one_component(name)?;
        platform::remove_directory(&self.file, name)
    }

    pub(super) fn descriptor_path(&self) -> io::Result<PathBuf> {
        #[cfg(windows)]
        if self.detached_windows {
            return windows_backend::checked_held_path(&self.file);
        }
        platform::descriptor_path(&self.file)
    }

    pub(super) fn inherit_in(&self, command: &mut Command) -> io::Result<()> {
        #[cfg(windows)]
        if self.detached_windows && self.windows_stage.is_some() {
            // The verified Windows path is retained by our owning handle for
            // the whole child command; there is no /proc descriptor to inherit.
            return Ok(());
        }
        platform::inherit_in(&self.file, command)
    }


    #[cfg(any(target_os = "macos", all(test, target_os = "linux")))]
    pub(super) fn ensure_subdirectories(&self, path: &Path) -> Result<Self, String> {
        if path.as_os_str().is_empty() { return Ok(self.clone()); }
        crate::PackageRelativePath::new(path.to_path_buf())?;
        let mut parent = self.clone();
        for component in path.components() {
            let Component::Normal(name) = component else { continue };
            let name = Path::new(name);
            // The stage itself is owner-only. Preserve normal umask on
            // package directories that will later be published from it.
            match parent.mkdir(name) {
                Ok(()) => (),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => (),
                Err(error) => return Err(describe(name, error)),
            }
            parent = parent.directory(name)?
                .ok_or_else(|| format!("new staging directory {} disappeared", name.display()))?;
        }
        Ok(parent)
    }

    #[cfg(target_os = "macos")]
    pub(super) fn require_private_stage(&self) -> io::Result<()> {
        platform::require_private_stage(&self.file)
    }

    #[cfg(target_os = "macos")]
    pub(super) fn empty_private_tree(&self) -> Result<(), String> {
        for name in self.entries().map_err(|e| e.to_string())? {
            let name = Path::new(&name);
            // Never traverse a link. Only generated, held directories are
            // recursed. A changed or unfamiliar object is left for recovery.
            let Some(file) = self.open(name)? else { continue };
            let metadata = file.metadata().map_err(|error| describe(name, error))?;
            if metadata.is_dir() {
                let child = self.with_opened_child(file)?;
                child.empty_private_tree()?;
                if self.directory(name)?.as_ref() != Some(&child) {
                    return Err(format!("private stage entry {} changed", name.display()));
                }
                self.remove_empty_directory(name).map_err(|error| describe(name, error))?;
            } else if metadata.is_file() {
                let identity = platform::identity(&file).map_err(|error| describe(name, error))?;
                let current = self.source(name)?.ok_or_else(|| format!("staged file {} disappeared", name.display()))?;
                if platform::identity(&current).map_err(|error| describe(name, error))? != identity {
                    return Err(format!("private staged file {} changed", name.display()));
                }
                platform::remove_file(&self.file, name).map_err(|error| describe(name, error))?;
            } else {
                return Err(format!("unexpected object in held stage: {}", name.display()));
            }
        }
        Ok(())
    }

    #[cfg(any(target_os = "macos", all(test, target_os = "linux")))]
    pub(super) fn use_as_child_directory(&self, command: &mut Command) -> io::Result<()> {
        use std::os::fd::AsRawFd;
        use std::os::unix::process::CommandExt;

        let held = self.file.try_clone()?;
        // SAFETY: the captured File retains the original descriptor until
        // the command ends. The closure performs only fchdir and, on failure,
        // reads errno. The parent process never changes its cwd.
        unsafe {
            command.pre_exec(move || {
                if libc::fchdir(held.as_raw_fd()) == 0 {
                    Ok(())
                } else {
                    Err(io::Error::last_os_error())
                }
            });
        }
        Ok(())
    }

    pub(super) fn rename(&self, from: &Path, into: &Self, name: &Path) -> io::Result<()> {
        one_component(from)?;
        one_component(name)?;
        platform::rename(&self.file, from, &into.file, name, false)
    }

    pub(super) fn exchange(&self, from: &Path, into: &Self, name: &Path) -> io::Result<()> {
        one_component(from)?;
        one_component(name)?;
        platform::rename(&self.file, from, &into.file, name, true)
    }
}

#[cfg(windows)]
#[allow(dead_code)]
#[derive(Debug)]
pub(super) struct DetachedWindowsStage(windows_backend::PrivateStage);

#[cfg(windows)]
#[derive(Debug)]
pub(super) struct WindowsStageLease {
    owner: Option<DetachedWindowsStage>,
    preserve: std::sync::atomic::AtomicBool,
}

#[cfg(windows)]
impl WindowsStageLease {
    pub(super) fn preserve(&self) {
        self.preserve.store(true, std::sync::atomic::Ordering::Relaxed);
    }
}

#[cfg(windows)]
impl Drop for WindowsStageLease {
    fn drop(&mut self) {
        if !self.preserve.load(std::sync::atomic::Ordering::Relaxed) {
            if let Some(stage) = self.owner.take() { let _ = stage.remove_tree(); }
        }
    }
}

#[cfg(windows)]
#[allow(dead_code)]
impl DetachedWindowsStage {
    pub(super) fn file(&self) -> &File { self.0.file() }

    pub(super) fn directory(&self) -> Result<GitDirectory, String> {
        GitDirectory::new_detached_windows(self.0.file().try_clone().map_err(|error| error.to_string())?)
    }

    pub(super) fn remove_empty(self) -> io::Result<()> {
        self.0.remove_empty()
    }

    pub(super) fn remove_tree(self) -> io::Result<()> {
        self.0.remove_tree()
    }
}

fn one_component(path: &Path) -> io::Result<()> {
    if matches!(path.components().next(), Some(Component::Normal(name)) if name == path.as_os_str())
    {
        Ok(())
    } else {
        Err(io::Error::new(io::ErrorKind::InvalidInput, "expected one portable path component"))
    }
}

fn describe(relative: &Path, error: io::Error) -> String {
    #[cfg(target_os = "linux")]
    match error.raw_os_error() {
        Some(libc::ELOOP) => return format!("Git path {} must not traverse a symlink (not a symlink or file)", relative.display()),
        Some(libc::EXDEV) => return format!("Git path {} must stay inside its original filesystem", relative.display()),
        _ => {}
    }
    format!("cannot access Git path {}: {error}", relative.display())
}

#[cfg(target_os = "linux")]
mod platform {
    use super::*;
    use std::ffi::{CString, OsString};
    use std::os::fd::{AsRawFd, FromRawFd};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::MetadataExt;

    const NO_LINKS: u64 = libc::RESOLVE_NO_MAGICLINKS | libc::RESOLVE_NO_SYMLINKS;
    const FILE_FLAGS: i32 = libc::O_RDONLY | libc::O_CLOEXEC | libc::O_NONBLOCK | libc::O_NOCTTY;

    fn c_path(path: &Path) -> io::Result<CString> {
        CString::new(path.as_os_str().as_bytes())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "path contains NUL"))
    }

    fn openat2(dir: i32, path: &Path, flags: i32, resolve: u64) -> io::Result<File> {
        let path = c_path(path)?;
        // SAFETY: the kernel ABI record contains only integer fields, and
        // zero initialization also leaves any future extension fields unset.
        let mut how: libc::open_how = unsafe { std::mem::zeroed() };
        how.flags = flags as u64;
        how.resolve = resolve;
        // SAFETY: the path and open_how record are valid for this call. A
        // nonnegative result is a new descriptor owned by the caller.
        let fd = unsafe {
            libc::syscall(libc::SYS_openat2, dir, path.as_ptr(), &how, std::mem::size_of_val(&how))
        };
        if fd < 0 {
            let error = io::Error::last_os_error();
            if error.raw_os_error() == Some(libc::ENOSYS) {
                Err(io::Error::new(io::ErrorKind::Unsupported, "Git dependencies require Linux openat2 (kernel 5.6 or later)"))
            } else {
                Err(error)
            }
        } else {
            // SAFETY: openat2 returned a new live descriptor.
            Ok(unsafe { File::from_raw_fd(fd as i32) })
        }
    }

    #[cfg(test)]
    pub(super) fn open_absolute_directory(path: &Path) -> io::Result<File> {
        openat2(libc::AT_FDCWD, path, FILE_FLAGS | libc::O_DIRECTORY, NO_LINKS)
    }

    pub(super) fn open_relative(dir: &File, path: &Path) -> io::Result<File> {
        openat2(dir.as_raw_fd(), path, FILE_FLAGS, NO_LINKS | libc::RESOLVE_BENEATH | libc::RESOLVE_NO_XDEV)
    }

    pub(super) fn identity(file: &File) -> io::Result<Vec<u8>> {
        let metadata = file.metadata()?;
        let mut id = Vec::new();
        id.extend_from_slice(&metadata.dev().to_le_bytes());
        id.extend_from_slice(&metadata.ino().to_le_bytes());
        if let Some(time) = metadata.created().ok()
            .and_then(|time| time.duration_since(std::time::UNIX_EPOCH).ok())
        {
            id.extend_from_slice(&time.as_secs().to_le_bytes());
            id.extend_from_slice(&time.subsec_nanos().to_le_bytes());
        }
        Ok(id)
    }

    pub(super) fn descriptor_path(dir: &File) -> io::Result<PathBuf> {
        // The caller retains the descriptor throughout this path's lifetime.
        Ok(PathBuf::from(format!("/proc/self/fd/{}", dir.as_raw_fd())))
    }

    pub(super) fn inherit_in(dir: &File, command: &mut Command) -> io::Result<()> {
        use std::os::unix::process::CommandExt;
        let fd = dir.as_raw_fd();
        // SAFETY: the parent retains the descriptor until the child exits;
        // only the child's copy loses close-on-exec. fcntl is async-signal-safe
        // and the hook does not allocate or use parent-process locks.
        unsafe {
            command.pre_exec(move || {
                if libc::fcntl(fd, libc::F_SETFD, 0) < 0 {
                    Err(io::Error::last_os_error())
                } else {
                    Ok(())
                }
            });
        }
        Ok(())
    }

    pub(super) fn entry_names(
        dir: &File,
    ) -> io::Result<impl Iterator<Item = io::Result<OsString>>> {
        // /proc supplies names from the held descriptor, not from the original
        // checkout path. Actual file opens use openat2 relative to that handle.
        Ok(std::fs::read_dir(descriptor_path(dir)?)?
            .map(|entry| entry.map(|entry| entry.file_name())))
    }

    pub(super) fn entries(dir: &File) -> io::Result<Vec<OsString>> {
        entry_names(dir)?.collect()
    }

    pub(super) fn mkdir(dir: &File, name: &Path, mode: u32) -> io::Result<()> {
        let name = c_path(name)?;
        // SAFETY: dir and the NUL-terminated component are valid.
        let result = unsafe { libc::mkdirat(dir.as_raw_fd(), name.as_ptr(), mode as libc::mode_t) };
        if result == 0 { Ok(()) } else { Err(io::Error::last_os_error()) }
    }

    pub(super) fn remove_directory(dir: &File, name: &Path) -> io::Result<()> {
        let name = c_path(name)?;
        // SAFETY: dir and the NUL-terminated component are valid. unlinkat
        // does not follow a link and only removes an empty directory.
        let result = unsafe { libc::unlinkat(dir.as_raw_fd(), name.as_ptr(), libc::AT_REMOVEDIR) };
        if result == 0 { Ok(()) } else { Err(io::Error::last_os_error()) }
    }

    pub(super) fn rename(from: &File, path: &Path, into: &File, name: &Path, exchange: bool) -> io::Result<()> {
        let path = c_path(path)?;
        let name = c_path(name)?;
        // SAFETY: descriptors and both NUL-terminated components are valid.
        let result = unsafe {
            libc::syscall(
                libc::SYS_renameat2, from.as_raw_fd(), path.as_ptr(),
                into.as_raw_fd(), name.as_ptr(),
                if exchange { libc::RENAME_EXCHANGE } else { libc::RENAME_NOREPLACE },
            )
        };
        if result == 0 { Ok(()) } else { Err(io::Error::last_os_error()) }
    }
}

#[cfg(target_os = "macos")]
#[path = "anchored_darwin.rs"]
mod platform;

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
mod platform {
    use super::*;
    fn unsupported<T>() -> io::Result<T> {
        Err(io::Error::new(io::ErrorKind::Unsupported, "Git dependency sync and loading are currently supported only on Linux"))
    }
    pub(super) fn open_relative(_: &File, _: &Path) -> io::Result<File> { unsupported() }
    pub(super) fn identity(_: &File) -> io::Result<Vec<u8>> { unsupported() }
    pub(super) fn entries(_: &File) -> io::Result<Vec<std::ffi::OsString>> { unsupported() }
    pub(super) fn mkdir(_: &File, _: &Path, _: u32) -> io::Result<()> { unsupported() }
    pub(super) fn remove_directory(_: &File, _: &Path) -> io::Result<()> { unsupported() }
    pub(super) fn descriptor_path(_: &File) -> io::Result<PathBuf> { unsupported() }
    pub(super) fn inherit_in(_: &File, _: &mut Command) -> io::Result<()> { unsupported() }
    pub(super) fn rename(_: &File, _: &Path, _: &File, _: &Path, _: bool) -> io::Result<()> { unsupported() }
}


#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    #[test]
    fn an_open_directory_does_not_switch_to_a_replacement_path() {
        let root = std::env::temp_dir().join(format!(
            "wosy-anchored-checkout-{}-{}",
            std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        std::fs::create_dir_all(root.join("first")).unwrap();
        std::fs::write(root.join("first/source.w"), "first source").unwrap();
        let project = GitDirectory::project(&root).unwrap().1;
        let first = project.directory(Path::new("first")).unwrap().unwrap();
        std::fs::rename(root.join("first"), root.join("moved")).unwrap();
        std::fs::create_dir(root.join("first")).unwrap();
        std::fs::write(root.join("first/source.w"), "replacement source").unwrap();
        let text = first.read_text(Path::new("source.w")).unwrap().unwrap();
        let replacement = project.directory(Path::new("first")).unwrap().unwrap();
        assert_eq!(text, "first source");
        assert_ne!(first, replacement);
        std::fs::remove_dir_all(root).unwrap();
    }

}


#[cfg(all(test, any(target_os = "macos", target_os = "linux")))]
mod child_directory_tests {
    use super::*;

    #[test]
    fn child_command_uses_the_held_directory_without_changing_parent_cwd() {
        let label = format!("wosy-held-git-{}", uuid::Uuid::now_v7());
        let fixture = std::env::temp_dir().join(&label);
        std::fs::create_dir(&fixture).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
        }
        let cleanup = Cleanup(fixture.clone());
        std::fs::write(fixture.join("content"), b"held fixture").unwrap();
        let parent = std::env::current_dir().unwrap();
        let held = GitDirectory::new(File::open(&cleanup.0).unwrap()).unwrap();
        let mut cmd = Command::new("/bin/cat");
        held.use_as_child_directory(&mut cmd).unwrap();
        let result = cmd.arg("content").output().unwrap();
        assert!(result.status.success());
        assert_eq!(result.stdout, b"held fixture");
        assert_eq!(std::env::current_dir().unwrap(), parent);
    }
}
