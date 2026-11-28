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

pub(super) fn open_relative(dir: &File, path: &Path) -> io::Result<File> {
    // Do not emulate a single, beneath/no-mount multifile lookup by chaining
    // separate lookups from movable parents. Admit a single basename only.
    let name = component(path)?;
    let file = openat(dir, &name, OPEN_READ)?;
    if file.metadata()?.dev() != dir.metadata()?.dev() {
        return Err(io::Error::from_raw_os_error(libc::EXDEV));
    }
    Ok(file)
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
    struct DirStream(*mut libc::DIR);
    impl Drop for DirStream {
        fn drop(&mut self) {
            // SAFETY: fdopendir succeeded; this closes the stream and its fd.
            unsafe { libc::closedir(self.0); }
        }
    }
    let stream = DirStream(ptr);
    let mut names = Vec::new();
    loop {
        // SAFETY: errno is this thread's slot and the stream is uniquely used
        // here. d_name is NUL-terminated and valid until the next call.
        let entry = unsafe {
            *libc::__error() = 0;
            libc::readdir(stream.0)
        };
        if entry.is_null() {
            let error = io::Error::last_os_error();
            return if error.raw_os_error() == Some(0) { Ok(names) } else { Err(error) };
        }
        // SAFETY: readdir returned a live entry as described above.
        let name = unsafe { CStr::from_ptr((*entry).d_name.as_ptr()) }.to_bytes();
        if name != b"." && name != b".." {
            names.push(OsString::from_vec(name.to_vec()));
        }
    }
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
