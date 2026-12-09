use std::{
    fs::{File, OpenOptions},
    io,
    mem::size_of,
    os::windows::{
        fs::OpenOptionsExt,
        io::{AsRawHandle, FromRawHandle},
    },
    path::Path,
    ptr::{null, null_mut},
};
use windows_sys::{
    Wdk::{
        Foundation::OBJECT_ATTRIBUTES,
        Storage::FileSystem::{
            FILE_CREATE, FILE_DIRECTORY_FILE,
            FILE_OPEN_REPARSE_POINT, FILE_SYNCHRONOUS_IO_NONALERT,
            NtCreateFile,
        },
    },
    Win32::{
        Foundation::{
            HANDLE, LocalFree, OBJ_CASE_INSENSITIVE, RtlNtStatusToDosError,
            STATUS_PENDING, UNICODE_STRING,
        },
        Security::{
            Authorization::{
                ConvertStringSecurityDescriptorToSecurityDescriptorW, GetSecurityInfo,
                SDDL_REVISION_1, SE_FILE_OBJECT,
            }, DACL_SECURITY_INFORMATION,
            GetSecurityDescriptorLength, GROUP_SECURITY_INFORMATION, OWNER_SECURITY_INFORMATION,
        },
        Storage::FileSystem::{
            FILE_ADD_FILE, FILE_ADD_SUBDIRECTORY, FILE_ATTRIBUTE_DIRECTORY,
            FILE_ATTRIBUTE_REPARSE_POINT, FILE_ATTRIBUTE_TAG_INFO, FILE_DISPOSITION_INFO,
            FILE_FLAG_BACKUP_SEMANTICS, FILE_FLAG_OPEN_REPARSE_POINT, FILE_READ_ATTRIBUTES,
            FILE_SHARE_READ, FILE_SHARE_WRITE, FileAttributeTagInfo,
            FileDispositionInfo, GetFileInformationByHandleEx,
            SYNCHRONIZE, SetFileInformationByHandle,
        },
        System::IO::IO_STATUS_BLOCK,
    },
};

#[cfg(test)]
const DIRECTORY_ACCESS: u32 = FILE_ADD_FILE | FILE_ADD_SUBDIRECTORY | FILE_READ_ATTRIBUTES;

#[cfg(test)]
pub(in crate::packages) fn open_root(path: &Path) -> io::Result<File> {
    open_root_with_access(path, DIRECTORY_ACCESS)
}

pub(in crate::packages) fn open_root_with_access(path: &Path, access: u32) -> io::Result<File> {
    let file = OpenOptions::new()
        .access_mode(access | SYNCHRONIZE)
        .share_mode(FILE_SHARE_READ | FILE_SHARE_WRITE)
        .custom_flags(FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT)
        .open(path)?;
    let mut tag = FILE_ATTRIBUTE_TAG_INFO::default();
    // SAFETY: The handle is live and tag has the type and size for this query.
    let ok = unsafe {
        GetFileInformationByHandleEx(file.as_raw_handle(), FileAttributeTagInfo,
            (&mut tag as *mut FILE_ATTRIBUTE_TAG_INFO).cast(), size_of::<FILE_ATTRIBUTE_TAG_INFO>() as u32)
    };
    if ok == 0 {
        return Err(io::Error::last_os_error());
    }
    if tag.FileAttributes & FILE_ATTRIBUTE_DIRECTORY == 0
        || tag.FileAttributes & FILE_ATTRIBUTE_REPARSE_POINT != 0
    {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected an ordinary project directory"));
    }
    Ok(file)
}

pub(in crate::packages) fn child(root: &File, leaf: &str, access: u32, share: u32, disposition: u32, kind: u32) -> io::Result<File> {
    child_with_security(root, leaf, access, share, disposition, kind, None)
}

pub(in crate::packages) struct OwnedDescriptor(std::ptr::NonNull<core::ffi::c_void>);

impl OwnedDescriptor {
    pub(in crate::packages) fn from_sddl(sddl: &str) -> io::Result<Self> {
        let sddl: Vec<_> = sddl.encode_utf16().chain([0]).collect();
        let mut descriptor = null_mut();
        // SAFETY: Live terminated UTF-16 string and output pointer.
        let ok = unsafe { ConvertStringSecurityDescriptorToSecurityDescriptorW(
            sddl.as_ptr(), SDDL_REVISION_1, &mut descriptor, null_mut()) };
        if ok == 0 { return Err(io::Error::last_os_error()); }
        std::ptr::NonNull::new(descriptor).map(Self)
            .ok_or_else(|| io::Error::other("missing security descriptor"))
    }
}

impl Drop for OwnedDescriptor {
    fn drop(&mut self) {
        // SAFETY: The constructor received this descriptor from the LocalFree-owned API.
        unsafe { LocalFree(self.0.as_ptr()) };
    }
}

pub(in crate::packages) fn child_with_security(
    root: &File, leaf: &str, access: u32, share: u32, disposition: u32, kind: u32,
    descriptor: Option<&OwnedDescriptor>,
) -> io::Result<File> {
    // Callers supply one validated component and a live optional descriptor.
    let mut wide = leaf.encode_utf16().collect::<Vec<_>>();
    let bytes = (wide.len() * size_of::<u16>()) as u16;
    let mut name = UNICODE_STRING { Length: bytes, MaximumLength: bytes, Buffer: wide.as_mut_ptr() };
    let attributes = OBJECT_ATTRIBUTES {
        Length: size_of::<OBJECT_ATTRIBUTES>() as u32,
        RootDirectory: root.as_raw_handle(),
        ObjectName: &mut name,
        Attributes: OBJ_CASE_INSENSITIVE,
        SecurityDescriptor: descriptor.map_or(null(), |owned| owned.0.as_ptr().cast_const().cast()),
        SecurityQualityOfService: null_mut(),
    };
    let mut handle: HANDLE = null_mut();
    let mut status = IO_STATUS_BLOCK::default();
    // SAFETY: Buffers, rooted handle and UTF-16 name are live across this synchronous call.
    let result = unsafe {
        NtCreateFile(&mut handle, access | SYNCHRONIZE, &attributes, &mut status, null(),
            0, share, disposition, kind | FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
            null(), 0)
    };
    nt_result(result)?;
    // SAFETY: A successful create transferred ownership of the handle.
    Ok(unsafe { File::from_raw_handle(handle) })
}

#[cfg(test)]
pub(in crate::packages) fn rename_manifest(file: &File, root: &File) -> io::Result<()> {
    rename_owned_no_replace(file, root, super::snapshot::MANIFEST)
}

pub(in crate::packages) fn rename_owned_no_replace(file: &File, root: &File, name: &str) -> io::Result<()> {
    use std::mem::offset_of;
    use windows_sys::Wdk::Storage::FileSystem::{
        FILE_RENAME_INFORMATION, FileRenameInformation, NtSetInformationFile,
    };
    const MAX_LEAF_UNITS: usize = 255;
    #[repr(C)]
    struct Rename {
        flags: u32,
        root: HANDLE,
        len: u32,
        name: [u16; MAX_LEAF_UNITS],
    }
    const _: () = assert!(offset_of!(Rename, name) == offset_of!(FILE_RENAME_INFORMATION, FileName));
    let mut info = Rename { flags: 0, root: root.as_raw_handle(), len: 0, name: [0; MAX_LEAF_UNITS] };
    if name.is_empty() || name.encode_utf16().count() > info.name.len()
        || name.contains(['/', '\\', ':', '\0']) || matches!(name, "." | "..")
    {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "invalid rename leaf"));
    }
    for (i, unit) in name.encode_utf16().enumerate() {
        info.name[i] = unit;
        info.len += size_of::<u16>() as u32;
    }
    let mut status = IO_STATUS_BLOCK::default();
    // SAFETY: Valid source and root handles, aligned WDK-compatible layout,
    // and the exact portion of the UTF-16 name used by this call.
    let result = unsafe {
        NtSetInformationFile(file.as_raw_handle(), &mut status, (&info as *const Rename).cast(),
            offset_of!(Rename, name) as u32 + info.len, FileRenameInformation)
    };
    nt_result(result)
}

pub(in crate::packages) fn remove_owned(file: &File) -> io::Result<()> {
    let info = FILE_DISPOSITION_INFO { DeleteFile: true };
    // SAFETY: The exclusive handle refers to exactly the created object and
    // does not allow data writes or renames by another handle. NT refuses to
    // delete a nonempty directory; this does not walk or delete its children.
    let ok = unsafe {
        SetFileInformationByHandle(file.as_raw_handle(), FileDispositionInfo,
            (&info as *const FILE_DISPOSITION_INFO).cast(), size_of::<FILE_DISPOSITION_INFO>() as u32)
    };
    if ok == 0 { return Err(io::Error::last_os_error()); }
    Ok(())
}

pub(in crate::packages) fn security(file: &File) -> io::Result<Vec<u8>> {
    let mut descriptor = null_mut();
    // SAFETY: The handle and descriptor output are valid; optional report slots are null.
    let code = unsafe {
        GetSecurityInfo(file.as_raw_handle(), SE_FILE_OBJECT,
            OWNER_SECURITY_INFORMATION | GROUP_SECURITY_INFORMATION | DACL_SECURITY_INFORMATION,
            null_mut(), null_mut(), null_mut(), null_mut(), &mut descriptor)
    };
    if code != 0 { return Err(io::Error::from_raw_os_error(code as i32)); }
    if descriptor.is_null() { return Err(io::Error::other("missing security descriptor")); }
    // SAFETY: GetSecurityInfo returned a LocalFree-owned, self-relative descriptor.
    // Copy its bounded bytes before freeing it.
    let bytes = unsafe {
        let length = GetSecurityDescriptorLength(descriptor);
        let bytes = std::slice::from_raw_parts(descriptor.cast::<u8>(), length as usize).to_vec();
        LocalFree(descriptor);
        bytes
    };
    Ok(bytes)
}

pub(in crate::packages) fn nt_result(status: i32) -> io::Result<()> {
    if status == STATUS_PENDING {
        return Err(io::Error::other("unexpected asynchronous init I/O"));
    }
    if status < 0 {
        // SAFETY: This converts an NTSTATUS value to a Win32 error code.
        return Err(io::Error::from_raw_os_error(unsafe { RtlNtStatusToDosError(status) } as i32));
    }
    Ok(())
}

#[cfg(test)]
#[path = "windows_git_conformance.rs"]
pub(super) mod windows_git_conformance;
