//! Single-component operations on a held Darwin package directory.
//!
//! This is a prerequisite, not activation of Git transactions. Git's existing
//! stage still needs a pathname that can traverse the descriptor. Darwin
//! does not supply the Linux /proc bridge; returning F_GETPATH or a nominal
//! project path here would lose the held-directory guarantee.

use std::ffi::{CStr, CString, OsString};
use std::fs::File;
use std::io;
use std::os::fd::{AsRawFd, FromRawFd, IntoRawFd};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::Command;

const OPEN_READ: libc::c_int =
    libc::O_RDONLY | libc::O_CLOEXEC | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_NOCTTY;

fn component(path: &Path) -> io::Result<CString> {
    super::one_component(path)?;
    CString::new(path.as_os_str().as_bytes())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "path contains NUL"))
}

fn result(status: libc::c_int) -> io::Result<()> {
    if status == 0 { Ok(()) } else { Err(io::Error::last_os_error()) }
}

fn openat(dir: &File, path: &CStr, flags: libc::c_int) -> io::Result<File> {
    // SAFETY: the descriptor is borrowed and path is NUL-terminated.
    let fd = unsafe { libc::openat(dir.as_raw_fd(), path.as_ptr(), flags) };
    if fd < 0 { Err(io::Error::last_os_error()) } else {
        // SAFETY: a successful openat has returned a fresh owned descriptor.
        Ok(unsafe { File::from_raw_fd(fd) })
    }
}

// Darwin's public fcntl.h defines O_RESOLVE_BENEATH for descendant
// lookups, but the pinned libc crate does not export that constant.
const O_RESOLVE_BENEATH: libc::c_int = 0x0000_1000;

fn fstatfs(file: &File) -> io::Result<libc::statfs> {
    let mut state = std::mem::MaybeUninit::<libc::statfs>::zeroed();
    // SAFETY: the borrowed fd is live and state has the exact Darwin ABI.
    result(unsafe { libc::fstatfs(file.as_raw_fd(), state.as_mut_ptr()) })?;
    // SAFETY: the kernel initialized the structure; unused bytes were zeroed.
    Ok(unsafe { state.assume_init() })
}

fn same_mount(root: &libc::statfs, dev: u64, file: &File) -> io::Result<()> {
    let observed = fstatfs(file)?;
    // Require the same device and mount point. Do not accept a descendant
    // which walked onto another mount, even if it is later moved into view.
    if file.metadata()?.dev() != dev
        || observed.f_mntonname != root.f_mntonname
        || observed.f_mntfromname != root.f_mntfromname
    {
        return Err(io::Error::from_raw_os_error(libc::EXDEV));
    }
    Ok(())
}

pub(super) fn open_relative(dir: &File, path: &Path) -> io::Result<File> {
    let mut parts = path.components().peekable();
    if matches!(parts.peek(), Some(std::path::Component::CurDir)) { parts.next(); }
    if path == Path::new(".") { return openat(dir, c".", OPEN_READ | libc::O_DIRECTORY); }
    if parts.peek().is_none() || parts.clone().any(|item| !matches!(item, std::path::Component::Normal(_))) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "Darwin package path must stay beneath its held directory"));
    }
    let mount = fstatfs(dir)?;
    let dev = dir.metadata()?.dev();
    // An exact basename relative to a held directory cannot search through
    // ancestors. O_NOFOLLOW covers its only component; retain the same-mount check.
    if matches!(path.components().next(), Some(std::path::Component::Normal(name))
        if name == path.as_os_str()) {
        let leaf = component(path)?;
        let entry = openat(dir, &leaf, OPEN_READ)?;
        same_mount(&mount, dev, &entry)?;
        return Ok(entry);
    }
    let full = CString::new(path.as_os_str().as_bytes())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "path contains NUL"))?;
    // One kernel lookup for beneath/no-symlink confinement; the per-component
    // held walk independently refuses a mount crossing. Require both to see
    // exactly the same object. Never substitute a later path observation.
    let exact = openat(dir, &full, (OPEN_READ & !libc::O_NOFOLLOW) | libc::O_NOFOLLOW_ANY | O_RESOLVE_BENEATH)?;
    same_mount(&mount, dev, &exact)?;
    if parts.clone().count() == 1 { return Ok(exact); }
    let mut held = dir.try_clone()?;
    while let Some(part) = parts.next() {
        let std::path::Component::Normal(name) = part else { unreachable!("validated component"); };
        let name = component(Path::new(name))?;
        let flags = OPEN_READ | if parts.peek().is_some() { libc::O_DIRECTORY } else { 0 };
        let next = openat(&held, &name, flags)?;
        same_mount(&mount, dev, &next)?;
        held = next;
    }
    if identity(&held)? != identity(&exact)? {
        return Err(io::Error::other("Darwin package path changed during held lookup"));
    }
    Ok(exact)
}

pub(super) fn identity(file: &File) -> io::Result<Vec<u8>> {
    let metadata = file.metadata()?;
    let mut id = Vec::new();
    id.extend_from_slice(&metadata.dev().to_le_bytes());
    id.extend_from_slice(&metadata.ino().to_le_bytes());
    if let Some(birth) = metadata.created().ok()
        .and_then(|time| time.duration_since(std::time::UNIX_EPOCH).ok())
    {
        id.extend_from_slice(&birth.as_secs().to_le_bytes());
        id.extend_from_slice(&birth.subsec_nanos().to_le_bytes());
    }
    Ok(id)
}

pub(super) fn entries(dir: &File) -> io::Result<Vec<OsString>> {
    entry_names(dir)?.collect()
}

pub(super) fn entry_names(dir: &File) -> io::Result<impl Iterator<Item = io::Result<OsString>>> {
    // Reopen "." relative to this descriptor, not through an absolute path.
    // This obtains a fresh open file description with its own scan offset.
    let scan = openat(dir, c".", OPEN_READ | libc::O_DIRECTORY)?.into_raw_fd();
    // SAFETY: ownership of scan transfers only if fdopendir succeeds.
    let ptr = unsafe { libc::fdopendir(scan) };
    if ptr.is_null() {
        let error = io::Error::last_os_error();
        // SAFETY: fdopendir failed, scan is still our newly owned fd.
        unsafe { libc::close(scan); }
        return Err(error);
    }
    struct DirStream {
        ptr: *mut libc::DIR,
        done: bool,
    }

    impl Drop for DirStream {
        fn drop(&mut self) {
            // SAFETY: fdopendir succeeded; this closes the stream and its fd.
            unsafe { libc::closedir(self.ptr); }
        }
    }

    impl Iterator for DirStream {
        type Item = io::Result<OsString>;

        fn next(&mut self) -> Option<Self::Item> {
            if self.done { return None; }
            loop {
                // SAFETY: self owns the stream until Drop. errno is this
                // thread's slot; d_name remains live until the next read.
                let entry = unsafe {
                    *libc::__error() = 0;
                    libc::readdir(self.ptr)
                };
                if entry.is_null() {
                    let error = io::Error::last_os_error();
                    self.done = true;
                    return (error.raw_os_error() != Some(0)).then_some(Err(error));
                }
                // SAFETY: readdir returned a live NUL-terminated name.
                let name = unsafe { CStr::from_ptr((*entry).d_name.as_ptr()) }.to_bytes();
                if name != b"." && name != b".." {
                    return Some(Ok(OsString::from_vec(name.to_vec())));
                }
            }
        }
    }

    Ok(DirStream { ptr, done: false })
}

pub(super) fn mkdir(dir: &File, name: &Path, mode: u32) -> io::Result<()> {
    let name = component(name)?;
    // SAFETY: the held directory and basename are valid.
    result(unsafe { libc::mkdirat(dir.as_raw_fd(), name.as_ptr(), mode as libc::mode_t) })
}

pub(super) fn remove_directory(dir: &File, name: &Path) -> io::Result<()> {
    let name = component(name)?;
    // SAFETY: the held directory and basename are valid. AT_REMOVEDIR removes
    // only the named empty directory, with no symbolic link traversal.
    result(unsafe { libc::unlinkat(dir.as_raw_fd(), name.as_ptr(), libc::AT_REMOVEDIR) })
}

pub(super) fn require_private_stage(file: &File) -> io::Result<()> {
    // Darwin's ACL can grant access beyond POSIX mode bits. Reject a stage
    // with an inherited ACL before writing any user material there. Checking
    // by descriptor never changes the enclosing project's permissions.
    unsafe extern "C" {
        fn acl_get_fd(fd: libc::c_int) -> *mut libc::c_void;
        fn acl_get_entry(acl: *mut libc::c_void, id: libc::c_int, entry: *mut *mut libc::c_void) -> libc::c_int;
        fn acl_free(acl: *mut libc::c_void) -> libc::c_int;
    }
    let metadata = file.metadata()?;
    // SAFETY: geteuid takes no parameters and does not modify the process.
    if metadata.uid() != unsafe { libc::geteuid() } || metadata.mode() & 0o077 != 0 {
        return Err(io::Error::other("staging directory must be owned and private"));
    }
    // SAFETY: file is live. A non-null ACL belongs to this call.
    let acl = unsafe { acl_get_fd(file.as_raw_fd()) };
    if acl.is_null() {
        let error = io::Error::last_os_error();
        if error.raw_os_error() == Some(libc::ENOENT) { return Ok(()); }
        return Err(error);
    }
    let mut entry = std::ptr::null_mut();
    // SAFETY: acl and the output pointer are live. ACL_FIRST_ENTRY is 0
    // in Darwin's sys/acl.h. Preserve errno before releasing the ACL.
    let status = unsafe { acl_get_entry(acl, 0, &mut entry) };
    let error = io::Error::last_os_error();
    unsafe { acl_free(acl); }
    if status == 0 {
        return Err(io::Error::other("private Git staging does not accept inherited ACL entries"));
    }
    if error.raw_os_error() == Some(libc::EINVAL) { Ok(()) } else { Err(error) }
}

pub(super) fn remove_file(dir: &File, name: &Path) -> io::Result<()> {
    let name = component(name)?;
    // SAFETY: this is a basename relative to a held directory. unlinkat
    // removes the name itself and never traverses it.
    result(unsafe { libc::unlinkat(dir.as_raw_fd(), name.as_ptr(), 0) })
}

pub(super) fn rename(
    from: &File, path: &Path, into: &File, name: &Path, exchange: bool,
) -> io::Result<()> {
    let path = component(path)?;
    let name = component(name)?;
    let flags = if exchange { libc::RENAME_SWAP } else { libc::RENAME_EXCL };
    // SAFETY: descriptors and basenames are live. If this filesystem does not
    // support the exact atomic operation, propagate its error; no fallback.
    result(unsafe {
        libc::renameatx_np(from.as_raw_fd(), path.as_ptr(), into.as_raw_fd(), name.as_ptr(), flags)
    })
}

fn missing_stage_path<T>() -> io::Result<T> {
    Err(io::Error::new(io::ErrorKind::Unsupported,
        "Git pathname staging is not implemented on macOS"))
}

pub(super) fn descriptor_path(_: &File) -> io::Result<PathBuf> { missing_stage_path() }
pub(super) fn inherit_in(_: &File, _: &mut Command) -> io::Result<()> { missing_stage_path() }
