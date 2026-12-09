use super::*;
use std::os::windows::ffi::OsStrExt;
use windows_sys::{Wdk::Storage::FileSystem::FILE_DIRECTORY_FILE, Win32::System::IO::DeviceIoControl};

pub(super) const ALIAS: &str = "deps";
pub(super) const GEN_PREFIX: &str = ".wosy-deps-generation-";

pub(in crate::packages) fn generation_label() -> String {
    format!("{GEN_PREFIX}{}", uuid::Uuid::now_v7())
}

const MOUNT_TAG: u32 = 0xA000_0003;
const GET_REPARSE: u32 = 0x0009_00a8;
const SET_REPARSE: u32 = 0x0009_00a4;

pub(super) fn create_owned_alias(parent: &File, name: &str, bytes: &[u8]) -> io::Result<File> {
    let owned = child(parent, name, READ | GENERIC_WRITE | DELETE, SHARE, FILE_CREATE, FILE_DIRECTORY_FILE)?;
    let result = set_mount_payload(&owned, bytes);
    match result {
        Ok(()) => Ok(owned),
        Err(error) => match remove_owned(&owned) {
            Ok(()) => Err(error),
            Err(cleanup) => Err(io::Error::new(error.kind(), format!("{error}; owned alias cleanup pending: {cleanup}"))),
        },
    }
}

pub(in crate::packages) fn set_mount_payload(owned: &File, bytes: &[u8]) -> io::Result<()> {
    let len = u32::try_from(bytes.len()).map_err(io::Error::other)?;
    let mut returned = 0u32;
    // SAFETY: Held ordinary synchronous directory and live bounded input.
    let ok = unsafe { DeviceIoControl(owned.as_raw_handle(), SET_REPARSE, bytes.as_ptr().cast(),
        len, std::ptr::null_mut(), 0, &mut returned, std::ptr::null_mut()) };
    if ok == 0 { return Err(io::Error::last_os_error()); }
    if alias_payload(owned)? != bytes { return Err(io::Error::other("created dependency alias payload differs")); }
    Ok(())
}

pub(in crate::packages) fn mount_payload(target: &Path) -> io::Result<Vec<u8>> {
    let wide: Vec<_> = target.as_os_str().encode_wide().collect();
    let prefix: Vec<_> = r"\\?\".encode_utf16().collect();
    let print = wide.strip_prefix(prefix.as_slice()).ok_or_else(|| io::Error::other("expected held canonical Windows path"))?;
    let subst: Vec<_> = r"\??\".encode_utf16().chain(print.iter().copied()).collect();
    let subst_bytes = u16::try_from(subst.len() * 2).map_err(io::Error::other)?;
    let print_bytes = u16::try_from(print.len() * 2).map_err(io::Error::other)?;
    let payload_len = u16::try_from(12 + usize::from(subst_bytes) + usize::from(print_bytes))
        .map_err(io::Error::other)?;
    if usize::from(payload_len) + 8 > 16 * 1024 {
        return Err(io::Error::other("native dependency alias path is too long"));
    }
    let mut output = Vec::with_capacity(8 + usize::from(payload_len));
    output.extend_from_slice(&MOUNT_TAG.to_le_bytes());
    output.extend_from_slice(&payload_len.to_le_bytes());
    output.extend_from_slice(&0u16.to_le_bytes());
    output.extend_from_slice(&0u16.to_le_bytes());
    output.extend_from_slice(&subst_bytes.to_le_bytes());
    output.extend_from_slice(&(subst_bytes + 2).to_le_bytes());
    output.extend_from_slice(&print_bytes.to_le_bytes());
    for unit in subst.into_iter().chain([0]).chain(print.iter().copied()).chain([0]) {
        output.extend_from_slice(&unit.to_le_bytes());
    }
    Ok(output)
}

pub(in crate::packages) fn alias_payload(alias: &File) -> io::Result<Vec<u8>> {
    let attrs = alias.metadata()?.file_attributes();
    if attrs & FILE_ATTRIBUTE_REPARSE_POINT == 0 { return Err(io::Error::other("expected owned mount alias")); }
    let mut output = [0u8; 16 * 1024];
    let mut got = 0u32;
    // SAFETY: Existing synchronous held no-follow alias and exact bounded output buffer.
    let ok = unsafe { DeviceIoControl(alias.as_raw_handle(), GET_REPARSE, std::ptr::null(), 0,
        output.as_mut_ptr().cast(), output.len() as u32, &mut got, std::ptr::null_mut()) };
    if ok == 0 { return Err(io::Error::last_os_error()); }
    let out = output.get(..got as usize).ok_or_else(|| io::Error::other("invalid mount payload size"))?;
    if !out.starts_with(&MOUNT_TAG.to_le_bytes()) {
        return Err(io::Error::other("unexpected reparse tag"));
    }
    Ok(out.to_vec())
}

pub(super) fn open_alias(parent: &File, name: &str) -> io::Result<File> {
    // child() is rooted and always FILE_OPEN_REPARSE_POINT. Do not follow the
    // alias supplied by the filesystem. Read its own bytes and map to an
    // independently held same-volume target before reading any package.
    child(parent, name, FILE_READ_ATTRIBUTES, FILE_SHARE_READ, FILE_OPEN, FILE_DIRECTORY_FILE)
}
