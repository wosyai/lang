use super::{ROOT_ENTRIES, ScaffoldHost, scaffold_files, stdlib_receipt, valid_package_name};
use crate::packages::{
    GitDirectory, snapshot::windows::{identity, native_git_selection::{
        alias_payload, generation_label, mount_payload, set_mount_payload,
    }},
    windows_fs::{OwnedDescriptor, child, child_with_security, open_root_with_access, remove_owned,
        rename_owned_no_replace, security},
};
use std::{fs::File, io::{self, Read, Write}, os::windows::io::AsRawHandle, path::Path};
use windows_sys::{
    Wdk::Storage::FileSystem::{FILE_CREATE, FILE_DIRECTORY_FILE, FILE_NON_DIRECTORY_FILE, FILE_OPEN, NtSetSecurityObject},
    Win32::{
        Foundation::{GENERIC_READ, GENERIC_WRITE, RtlNtStatusToDosError},
        Security::{DACL_SECURITY_INFORMATION, PROTECTED_DACL_SECURITY_INFORMATION,
            UNPROTECTED_DACL_SECURITY_INFORMATION},
        Storage::FileSystem::{DELETE, FILE_ADD_FILE, FILE_ADD_SUBDIRECTORY, FILE_LIST_DIRECTORY,
            FILE_READ_ATTRIBUTES, FILE_SHARE_READ, FILE_SHARE_WRITE, WRITE_DAC},
    },
};

/// The operation retains this private directory without DELETE access.
/// Windows Server 2022 reopens a rename destination directory without
/// sharing DELETE; holding a DELETE-capable handle conflicts with that open.
/// This handle still denies sharing DELETE, keeping the directory anchored
/// while its children are prepared and published.
struct ScaffoldStage {
    handle: File,
    identity: (u64, [u8; 16]),
    access_snapshot: Vec<u8>,
}

impl ScaffoldStage {
    fn create(root: &File, label: &str) -> io::Result<Self> {
        let private = OwnedDescriptor::from_sddl("D:P(A;OICI;FA;;;OW)(A;OICI;FA;;;SY)")?;
        let handle = child_with_security(
            root, label, GENERIC_READ | FILE_ADD_FILE | FILE_ADD_SUBDIRECTORY,
            FILE_SHARE_READ | FILE_SHARE_WRITE, FILE_CREATE, FILE_DIRECTORY_FILE, Some(&private),
        )?;
        let identity = identity(&handle)?;
        let access_snapshot = security(&handle)?;
        Ok(Self { handle, identity, access_snapshot })
    }

    fn file(&self) -> &File { &self.handle }

    fn remove_empty(self, root: &File, label: &str) -> io::Result<()> {
        let Self { handle, identity: expected, access_snapshot } = self;
        // Do not give the active destination handle DELETE access. Reopen only
        // after it is no longer used for publication, from the still held root.
        drop(handle);
        let owned = child(root, label, GENERIC_READ | DELETE, FILE_SHARE_READ, FILE_OPEN, FILE_DIRECTORY_FILE)?;
        if identity(&owned)? != expected || security(&owned)? != access_snapshot {
            return Err(io::Error::other("staging directory identity or permissions changed; preserved"));
        }
        // Native disposition is empty-only for a directory. Never recurse.
        remove_owned(&owned)
    }
}

// GetSecurityInfo returns a self-relative SECURITY_DESCRIPTOR. Comparing
// offsets or unused ACL padding is not comparing access rules. Preserve owner,
// group, all control flags, presence/null ACL distinctions, revision and the
// full ordered ACEs. Only storage layout and unused backing bytes are ignored.
#[derive(Debug, Eq, PartialEq)]
struct DescriptorFingerprint<'a> {
    revision: u8,
    control: u16,
    resource_manager_control: Option<u8>,
    owner: Option<&'a [u8]>,
    group: Option<&'a [u8]>,
    sacl: Option<(u8, Vec<&'a [u8]>)>,
    dacl: Option<(u8, Vec<&'a [u8]>)>,
}

fn descriptor_fingerprint(bytes: &[u8]) -> io::Result<DescriptorFingerprint<'_>> {
    const SELF_RELATIVE: u16 = 0x8000;
    const RESOURCE_MANAGER_CONTROL_VALID: u16 = 0x4000;
    let invalid = || io::Error::other("invalid Windows self-relative security descriptor");
    let control = read_u16(bytes, 2).ok_or_else(invalid)?;
    if bytes.len() < 20 || bytes[0] != 1 || control & SELF_RELATIVE == 0 {
        return Err(invalid());
    }
    let component = |at: usize| -> io::Result<Option<&[u8]>> {
        let offset = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
        if offset == 0 { return Ok(None); }
        if offset < 20 || offset % 4 != 0 { return Err(invalid()); }
        bytes.get(offset..).map(Some).ok_or_else(invalid)
    };
    let sid = |at: usize| -> io::Result<Option<&[u8]>> {
        let Some(sid) = component(at)? else { return Ok(None) };
        if sid.first() != Some(&1) { return Err(invalid()); }
        let subauthorities = *sid.get(1).ok_or_else(invalid)? as usize;
        sid.get(..8 + subauthorities * 4).map(Some).ok_or_else(invalid)
    };
    let acl = |at: usize| -> io::Result<Option<(u8, Vec<&[u8]>)>> {
        let Some(acl) = component(at)? else { return Ok(None) };
        let length = read_u16(acl, 2).ok_or_else(invalid)? as usize;
        let count = read_u16(acl, 4).ok_or_else(invalid)? as usize;
        let acl = acl.get(..length).filter(|acl| acl.len() >= 8 && count <= (acl.len() - 8) / 4)
            .ok_or_else(invalid)?;
        let mut position = 8usize;
        let mut entries = Vec::with_capacity(count);
        for _ in 0..count {
            let size = read_u16(acl, position + 2).filter(|size| *size >= 4 && *size % 4 == 0)
                .ok_or_else(invalid)? as usize;
            let end = position + size;
            entries.push(acl.get(position..end).ok_or_else(invalid)?);
            position = end;
        }
        Ok(Some((acl[0], entries)))
    };
    Ok(DescriptorFingerprint {
        revision: bytes[0], control,
        resource_manager_control: (control & RESOURCE_MANAGER_CONTROL_VALID != 0).then_some(bytes[1]),
        owner: sid(4)?, group: sid(8)?, sacl: acl(12)?, dacl: acl(16)?,
    })
}

fn read_u16(bytes: &[u8], offset: usize) -> Option<u16> {
    Some(u16::from_le_bytes(bytes.get(offset..offset + 2)?.try_into().ok()?))
}

fn verify_inherited_descriptor(before: &[u8], after: &[u8]) -> io::Result<()> {
    let before = descriptor_fingerprint(before)?;
    let after = descriptor_fingerprint(after)?;
    if before != after {
        return Err(io::Error::other(format!(
            "scaffold entry has unexpected permissions (owner changed: {}; group changed: {}; control changed: {}; DACL changed: {}; SACL changed: {})",
            u8::from(before.owner != after.owner), u8::from(before.group != after.group),
            u8::from(before.control != after.control || before.resource_manager_control != after.resource_manager_control),
            u8::from(before.dacl != after.dacl), u8::from(before.sacl != after.sacl),
        )));
    }
    Ok(())
}

// Apply DACL to only this exact held object. The native SET_SECURITY request
// is object-local; no path lookup or descendant propagation is used. Each
// child we created is handled independently after its identity is checked.
fn restore_dacl(file: &File, expected: &[u8]) -> io::Result<()> {
    const DACL_PROTECTED: u16 = 0x1000;
    let observed = security(file)?;
    if verify_inherited_descriptor(expected, &observed).is_ok() {
        return Ok(());
    }
    let target = descriptor_fingerprint(expected)?;
    let actual = descriptor_fingerprint(&observed)?;
    if target.owner != actual.owner || target.group != actual.group || target.sacl != actual.sacl {
        return Err(io::Error::other("ownership or audit ACL changed; retained without rewriting"));
    }
    if target.dacl.is_none() {
        return Err(io::Error::other("refusing to set an absent or null discretionary ACL"));
    }
    let protection = if target.control & DACL_PROTECTED != 0 {
        PROTECTED_DACL_SECURITY_INFORMATION
    } else {
        UNPROTECTED_DACL_SECURITY_INFORMATION
    };
    let mut aligned = vec![0u32; expected.len().div_ceil(std::mem::size_of::<u32>())];
    // SAFETY: The initialized u32 buffer covers at least expected.len() bytes.
    // Its allocation remains live and properly aligned for the native call.
    unsafe {
        let buffer = std::slice::from_raw_parts_mut(aligned.as_mut_ptr().cast::<u8>(), expected.len());
        buffer.copy_from_slice(expected);
    }
    // SAFETY: The handle owns the exact entry created by this transaction.
    // The checked, self-relative descriptor is valid for the synchronous call.
    let status = unsafe {
        NtSetSecurityObject(file.as_raw_handle(), DACL_SECURITY_INFORMATION | protection,
            aligned.as_mut_ptr().cast())
    };
    if status < 0 {
        // SAFETY: Rtl translates the returned status and takes no pointers.
        return Err(io::Error::from_raw_os_error(unsafe { RtlNtStatusToDosError(status) } as i32));
    }
    verify_inherited_descriptor(expected, &security(file)?)
}

struct Entry {
    name: &'static str,
    publish_name: Option<String>,
    mount: Option<Vec<u8>>,
    handle: File,
    private_acl: Vec<u8>,
    public_acl: Vec<u8>,
    children: Vec<ChildReceipt>,
}

struct ChildReceipt {
    name: &'static str,
    identity: (u64, [u8; 16]),
    contents: Option<Vec<u8>>,
    children: Vec<ChildReceipt>,
    private_acl: Vec<u8>,
    public_acl: Vec<u8>,
}

enum ScaffoldPayload<'a> {
    File(&'a [u8]),
    Directory(Vec<ScaffoldNode<'a>>),
}

struct ScaffoldNode<'a> {
    name: &'static str,
    payload: ScaffoldPayload<'a>,
}

impl<'a> ScaffoldNode<'a> {
    fn insert(nodes: &mut Vec<Self>, path: &'static str, bytes: &'a [u8]) {
        if let Some((name, tail)) = path.split_once('/') {
            let index = nodes.iter().position(|node| node.name == name).unwrap_or_else(|| {
                nodes.push(Self { name, payload: ScaffoldPayload::Directory(Vec::new()) });
                nodes.len() - 1
            });
            let ScaffoldPayload::Directory(children) = &mut nodes[index].payload else {
                unreachable!("static scaffold directory cannot replace a file");
            };
            Self::insert(children, tail, bytes);
        } else {
            nodes.push(Self { name: path, payload: ScaffoldPayload::File(bytes) });
        }
    }
}

struct InheritedChild {
    acl: Vec<u8>,
    children: Vec<InheritedChild>,
}

fn inherited_children(parent: &File, nodes: &[ScaffoldNode<'_>]) -> io::Result<Vec<InheritedChild>> {
    nodes.iter().map(|node| {
        let (access, kind) = match &node.payload {
            ScaffoldPayload::File(_) => (GENERIC_READ | DELETE, FILE_NON_DIRECTORY_FILE),
            ScaffoldPayload::Directory(_) => (
                GENERIC_READ | DELETE | FILE_ADD_FILE | FILE_ADD_SUBDIRECTORY, FILE_DIRECTORY_FILE,
            ),
        };
        let prototype = child(parent, node.name, access, 0, FILE_CREATE, kind)?;
        let measured = (|| {
            let acl = security(&prototype)?;
            let children = match &node.payload {
                ScaffoldPayload::Directory(nodes) => inherited_children(&prototype, nodes)?,
                ScaffoldPayload::File(_) => Vec::new(),
            };
            Ok(InheritedChild { acl, children })
        })();
        let removed = remove_owned(&prototype);
        match (measured, removed) {
            (Ok(value), Ok(())) => Ok(value),
            (Err(error), _) | (_, Err(error)) => Err(error),
        }
    }).collect()
}

fn stage_children(parent: &File, nodes: &[ScaffoldNode<'_>], acls: Vec<InheritedChild>)
    -> io::Result<Vec<ChildReceipt>> {
    nodes.iter().zip(acls).map(|(node, inherited)| {
        let (file, contents, children) = match &node.payload {
            ScaffoldPayload::File(bytes) => (Entry::file(parent, node.name, bytes)?, Some(bytes.to_vec()), Vec::new()),
            ScaffoldPayload::Directory(nodes) => {
                let file = child(parent, node.name, GENERIC_READ | FILE_ADD_FILE | FILE_ADD_SUBDIRECTORY,
                    0, FILE_CREATE, FILE_DIRECTORY_FILE)?;
                let children = stage_children(&file, nodes, inherited.children)?;
                (file, None, children)
            }
        };
        Ok(ChildReceipt {
            name: node.name, identity: identity(&file)?, contents, children,
            private_acl: security(&file)?, public_acl: inherited.acl,
        })
    }).collect()
}

fn owned_child(parent: &File, receipt: &ChildReceipt, access: u32) -> Result<File, String> {
    let kind = if receipt.contents.is_some() { FILE_NON_DIRECTORY_FILE } else { FILE_DIRECTORY_FILE };
    let file = child(parent, receipt.name, access, FILE_SHARE_READ, FILE_OPEN, kind)
        .map_err(|error| error.to_string())?;
    if identity(&file).map_err(|error| error.to_string())? != receipt.identity {
        return Err(format!("{} identity changed", receipt.name));
    }
    Ok(file)
}

fn verify_children(parent: &File, children: &[ChildReceipt], published: Option<bool>) -> Result<(), String> {
    let directory = GitDirectory::new_detached_windows(parent.try_clone().map_err(|error| error.to_string())?)?;
    let names = directory.entries().map_err(|error| error.to_string())?;
    if names.len() != children.len() { return Err("unexpected directory entries".into()); }
    for receipt in children {
        if !names.iter().any(|observed| observed == receipt.name) {
            return Err(format!("expected scaffold entry {} is missing", receipt.name));
        }
        let file = owned_child(parent, receipt, GENERIC_READ)?;
        if let Some(published) = published {
            let acl = security(&file).map_err(|error| error.to_string())?;
            verify_inherited_descriptor(if published { &receipt.public_acl } else { &receipt.private_acl }, &acl)
                .map_err(|error| format!("{}: {error}", receipt.name))?;
        }
        if let Some(expected) = &receipt.contents {
            let mut bytes = Vec::new();
            file.take(expected.len() as u64 + 1).read_to_end(&mut bytes).map_err(|error| error.to_string())?;
            if bytes != *expected { return Err(format!("{} contents changed", receipt.name)); }
        } else {
            verify_children(&file, &receipt.children, published)?;
        }
    }
    Ok(())
}

fn reconcile_children(parent: &File, children: &[ChildReceipt], published: bool) -> Result<(), String> {
    for receipt in children {
        let file = owned_child(parent, receipt, GENERIC_READ | WRITE_DAC)?;
        restore_dacl(&file, if published { &receipt.public_acl } else { &receipt.private_acl })
            .map_err(|error| format!("{}: {error}", receipt.name))?;
        if receipt.contents.is_none() {
            reconcile_children(&file, &receipt.children, published)?;
        }
    }
    Ok(())
}

impl Entry {
    fn file(parent: &File, name: &str, bytes: &[u8]) -> io::Result<File> {
        let mut file = child(parent, name, GENERIC_READ | GENERIC_WRITE | DELETE, FILE_SHARE_READ,
            FILE_CREATE, FILE_NON_DIRECTORY_FILE)?;
        file.write_all(bytes)?;
        Ok(file)
    }

    // Measure the OS's real, ordinary inheritance at the project root. The
    // prototype is always an owned empty object: no scaffold data is written
    // outside the private stage, and its exact handle is disposed immediately.
    fn public_acl<T>(root: &File, access: u32, kind: u32, inspect: impl FnOnce(&File) -> io::Result<T>)
        -> Result<(Vec<u8>, T), String> {
        let label = format!(".wosy-init-acl-{}", uuid::Uuid::now_v7());
        let file = child(root, &label, access, 0, FILE_CREATE, kind)
            .map_err(|error| format!("cannot measure inherited permissions under {label}: {error}"))?;
        let measured = security(&file).and_then(|acl| inspect(&file).map(|value| (acl, value)));
        let removed = remove_owned(&file);
        match (measured, removed) {
            (Ok(value), Ok(())) => Ok(value),
            (Err(error), Ok(())) => Err(format!("cannot read inherited permissions: {error}")),
            (_, Err(error)) => Err(format!("empty permission prototype retained under {label}: {error}")),
        }
    }

    fn directory(root: &File, stage: &File, name: &'static str, children: &[ScaffoldNode<'_>])
        -> Result<Self, String> {
        let access = GENERIC_READ | DELETE | FILE_ADD_FILE | FILE_ADD_SUBDIRECTORY;
        let (public_acl, public_children) = Self::public_acl(root, access, FILE_DIRECTORY_FILE,
            |parent| inherited_children(parent, children))?;
        let handle = child(stage, name, access | WRITE_DAC, 0, FILE_CREATE, FILE_DIRECTORY_FILE)
            .map_err(|error| format!("cannot create private {name}: {error}"))?;
        let private_acl = security(&handle).map_err(|e| e.to_string())?;
        let children = stage_children(&handle, children, public_children).map_err(|error| error.to_string())?;
        Ok(Self { name, publish_name: None, mount: None, handle, private_acl, public_acl, children })
    }

    fn regular(root: &File, stage: &File, name: &'static str, bytes: &[u8]) -> Result<Self, String> {
        let access = GENERIC_READ | GENERIC_WRITE | DELETE;
        let (public_acl, ()) = Self::public_acl(root, access, FILE_NON_DIRECTORY_FILE, |_| Ok(()))?;
        let mut handle = child(stage, name, access | WRITE_DAC, 0, FILE_CREATE, FILE_NON_DIRECTORY_FILE)
            .map_err(|error| format!("cannot create private {name}: {error}"))?;
        handle.write_all(bytes).map_err(|error| format!("cannot write {name}: {error}"))?;
        let private_acl = security(&handle).map_err(|e| e.to_string())?;
        Ok(Self { name, publish_name: None, mount: None, handle, private_acl, public_acl, children: Vec::new() })
    }

    fn dependency_alias(root: &File, stage: &File, payload: Vec<u8>) -> Result<Self, String> {
        let access = GENERIC_READ | GENERIC_WRITE | DELETE;
        let (public_acl, ()) = Self::public_acl(root, access, FILE_DIRECTORY_FILE, |_| Ok(()))?;
        let name = "deps_alias";
        let handle = child(stage, name, access | WRITE_DAC, 0, FILE_CREATE, FILE_DIRECTORY_FILE)
            .map_err(|error| format!("cannot create private dependency alias: {error}"))?;
        let private_acl = security(&handle).map_err(|error| error.to_string())?;
        set_mount_payload(&handle, &payload).map_err(|error| error.to_string())?;
        Ok(Self { name, publish_name: Some("deps".into()), mount: Some(payload),
            handle, private_acl, public_acl, children: Vec::new() })
    }

    fn target(&self) -> &str { self.publish_name.as_deref().unwrap_or(self.name) }

    fn reconcile_access(&self, published: bool) -> Result<(), String> {
        self.verify(None)?;
        restore_dacl(&self.handle, if published { &self.public_acl } else { &self.private_acl })
            .map_err(|error| error.to_string())?;
        reconcile_children(&self.handle, &self.children, published)?;
        self.verify(Some(published))
    }

    fn verify(&self, published: Option<bool>) -> Result<(), String> {
        fn verify_acl(handle: &File, expected: &[u8]) -> Result<(), String> {
            let actual = security(handle).map_err(|error| error.to_string())?;
            verify_inherited_descriptor(expected, &actual).map_err(|error| error.to_string())
        }
        if let Some(published) = published {
            verify_acl(&self.handle, if published { &self.public_acl } else { &self.private_acl })?;
        }
        if let Some(expected) = self.mount.as_ref() {
            if alias_payload(&self.handle).map_err(|error| error.to_string())? != *expected {
                return Err("dependency alias payload changed".into());
            }
        }
        if self.children.is_empty() { return Ok(()); }
        verify_children(&self.handle, &self.children, published)

    }
}

pub(super) fn init_windows(root: &Path) -> Result<(), String> {

    let name = root.file_name().and_then(|name| name.to_str()).filter(|name| valid_package_name(name) && *name != "std")
        .ok_or("init needs a snake_case project directory name starting with a letter, other than std")?;
    let held = open_root_with_access(root, FILE_LIST_DIRECTORY | FILE_READ_ATTRIBUTES | FILE_ADD_FILE | FILE_ADD_SUBDIRECTORY)
        .map_err(|error| format!("cannot access project directory: {error}"))?;
    let canonical = root.canonicalize().map_err(|error| format!("cannot resolve project root: {error}"))?;
    let canonical_held = open_root_with_access(&canonical, FILE_READ_ATTRIBUTES).map_err(|error| error.to_string())?;
    if identity(&held).map_err(|error| error.to_string())?
        != identity(&canonical_held).map_err(|error| error.to_string())? {
        return Err("canonical dependency path does not identify the held project directory".into());
    }
    drop(canonical_held);
    for &entry in ROOT_ENTRIES {
        match child(&held, entry, FILE_READ_ATTRIBUTES, FILE_SHARE_READ, FILE_OPEN, 0) {
            Ok(_) => return Err(format!("cannot initialize project: {entry} already exists")),
            Err(error) if error.kind() == io::ErrorKind::NotFound => (),
            Err(error) => return Err(format!("cannot inspect {entry}: {error}")),
        }
    }
    let project_root = held;
    let label = format!(".wosy-init-{}", uuid::Uuid::now_v7());
    let stage = ScaffoldStage::create(&project_root, &label)
        .map_err(|error| format!("cannot create private scaffold stage {label}: {error}"))?;
    // A stage that contains an unexpected entry is never removed recursively.
    let mut entries = write_scaffold(&project_root, stage.file(), name, &canonical)
        .map_err(|error| format!("cannot stage project: {error}; recovery under {label}"))?;
    for (index, entry) in entries.iter().enumerate() {
        let publication = entry.verify(Some(false)).and_then(|()| {
            rename_owned_no_replace(&entry.handle, &project_root, entry.target())
                .map_err(|error| error.to_string())
        });
        let outcome = match publication {
            Ok(()) => entry.reconcile_access(true).map_err(|cause| {
                // This entry just moved, but has never been released. Return
                // it only after confirming identities/bytes independently of
                // the failed ACL check. Preserve any unexpected file in place.
                if let Err(error) = entry.verify(None) {
                    return format!("{}: {cause}; owned contents not confirmed; left in place: {error}", entry.name);
                }
                match rename_owned_no_replace(&entry.handle, stage.file(), entry.name) {
                    Ok(()) => match entry.reconcile_access(false) {
                        Ok(()) => format!("{}: {cause}; entry returned to private stage", entry.name),
                        Err(error) => format!("{}: {cause}; entry moved back but original private permissions were not confirmed: {error}", entry.name),
                    },
                    Err(error) => format!("{}: {cause}; could not return owned entry: {error}", entry.name),
                }
            }),
            Err(cause) => Err(cause),
        };
        if let Err(cause) = outcome {
            let mut notes = Vec::new();
            for prior in entries[..index].iter().rev() {
                if prior.verify(Some(true)).is_err() {
                    notes.push(format!("{} changed or could not be verified; left in place", prior.name));
                } else if let Err(error) = rename_owned_no_replace(&prior.handle, stage.file(), prior.name) {
                    notes.push(format!("{} was not moved: {error}", prior.name));
                } else if let Err(error) = prior.reconcile_access(false) {
                    notes.push(format!("{} moved back but original private permissions were not confirmed: {error}", prior.name));
                }
            }
            return Err(format!("cannot publish {}: {cause}; recovery under {label}{}",
                entry.name, notes.into_iter().map(|note| format!("; {note}")).collect::<String>()));
        }
    }
    // The manifest is the last ROOT_ENTRIES item; release it only after
    // the complete payload is published and its handles have been closed.
    let manifest = entries.pop().expect("scaffold has a manifest");
    debug_assert_eq!(manifest.name, super::MANIFEST);
    drop(entries);
    drop(manifest);
    stage.remove_empty(&project_root, &label)
        .map_err(|error| format!("project initialized; cannot remove empty stage {label}: {error}"))
}

fn write_scaffold(root: &File, stage: &File, name: &str, canonical: &Path) -> Result<Vec<Entry>, String> {
    let files = scaffold_files(name, ScaffoldHost::Windows);
    let mut nodes = Vec::new();
    for (path, data) in &files {
        ScaffoldNode::insert(&mut nodes, path, data.as_bytes());
    }
    let mut entries = Vec::new();
    for &name in ROOT_ENTRIES {
        let node = nodes.iter().find(|node| node.name == name).expect("stock scaffold entry");
        let entry = match &node.payload {
            ScaffoldPayload::File(bytes) => Entry::regular(root, stage, name, bytes)?,
            ScaffoldPayload::Directory(children) => Entry::directory(root, stage, name, children)?,
        };
        entries.push(entry);
    }
    let deps = entries.iter_mut().find(|entry| entry.name == "deps").expect("stock stdlib checkout");
    deps.verify(Some(false))?;
    let checkout = deps.children.iter().find(|entry| entry.name == "std").expect("stock stdlib directory");
    let checkout = GitDirectory::new_detached_windows(owned_child(&deps.handle, checkout, GENERIC_READ)?)?;
    let project = GitDirectory::new_detached_windows(root.try_clone().map_err(|error| error.to_string())?)?;
    let bytes = stdlib_receipt(&project, &checkout)?.into_bytes();
    let pins = deps.children.iter_mut().find(|entry| entry.name == ".wosy-pins").expect("seed receipt directory");
    let pins_dir = owned_child(&deps.handle, pins, GENERIC_READ)?;
    let receipt = pins.children.iter_mut().find(|entry| entry.name == "std").expect("seed receipt");
    let mut file = owned_child(&pins_dir, receipt, GENERIC_WRITE)?;
    file.write_all(&bytes).map_err(|error| error.to_string())?;
    receipt.contents = Some(bytes);
    drop(file);
    deps.verify(Some(false))?;

    // Match the dependency writer: publish the physical generation before
    // its junction, and the manifest only after both are in place.
    let label = generation_label();
    let payload = mount_payload(&canonical.join(&label)).map_err(|error| error.to_string())?;
    deps.publish_name = Some(label);
    let alias = Entry::dependency_alias(root, stage, payload)?;
    let deps_index = ROOT_ENTRIES.iter().position(|entry| *entry == "deps").expect("deps entry");
    entries.insert(deps_index + 1, alias);
    Ok(entries)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{fs, path::PathBuf};

    struct Scratch(PathBuf);

    impl Drop for Scratch {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }

    #[test]
    fn inherited_acl_comparison_ignores_layout_but_not_access_rules() {
        // Descriptors contain an empty owner/group set and one bounded ACE.
        fn descriptor(acl_start: usize, spare: usize, mask: u8) -> Vec<u8> {
            let mut result = vec![0; acl_start + 16 + spare];
            result[0] = 1;
            result[2..4].copy_from_slice(&0x8004u16.to_le_bytes());
            result[16..20].copy_from_slice(&(acl_start as u32).to_le_bytes());
            let acl = &mut result[acl_start..];
            acl[0] = 2;
            acl[2..4].copy_from_slice(&((16 + spare) as u16).to_le_bytes());
            acl[4..6].copy_from_slice(&1u16.to_le_bytes());
            acl[10..12].copy_from_slice(&8u16.to_le_bytes());
            acl[12] = mask;
            result
        }
        let first = descriptor(20, 0, 1);
        let mut repacked = descriptor(28, 8, 1);
        verify_inherited_descriptor(&first, &repacked).unwrap();
        assert!(verify_inherited_descriptor(&first, &descriptor(20, 0, 2)).is_err());
        repacked[3] ^= 0x10; // DACL protection must not silently change.
        assert!(verify_inherited_descriptor(&first, &repacked).is_err());
        assert!(verify_inherited_descriptor(&first, &first[..24]).is_err());
    }

    #[test]
    fn windows_init_seeds_the_generation_used_by_stock_dependency_sync() {
        use crate::packages::git_sync::sync_dependencies;
        let path = std::env::temp_dir().join(format!("stock_{}", uuid::Uuid::now_v7().simple()));
        fs::create_dir(&path).unwrap();
        let root = Scratch(path);
        init_windows(&root.0).expect("stock init");
        let canonical = root.0.canonicalize().unwrap();
        let held = open_root_with_access(&canonical, FILE_LIST_DIRECTORY | FILE_READ_ATTRIBUTES).unwrap();
        let observed = || {
            let alias = child(&held, "deps", FILE_READ_ATTRIBUTES, FILE_SHARE_READ,
                FILE_OPEN, FILE_DIRECTORY_FILE).unwrap();
            (identity(&alias).unwrap(), alias_payload(&alias).unwrap())
        };
        let seed = observed();
        sync_dependencies(&root.0).expect("first sync uses the init seed");
        sync_dependencies(&root.0).expect("repeated sync uses the same installed generation");
        assert_eq!(observed(), seed);
    }

    #[test]
    fn windows_init_publishes_scaffold_and_leaves_no_staging_entries() {
        let raw = uuid::Uuid::now_v7().simple().to_string();
        let path = std::env::temp_dir().join(format!("wosy_scaffold_{raw}"));
        fs::create_dir(&path).expect("create test project");
        let root = Scratch(path);
        let notes = root.0.join("notes.txt");
        fs::write(&notes, b"preserve").unwrap();
        let before_notes = security(&File::open(&notes).unwrap()).unwrap();

        init_windows(&root.0).expect("publish stock scaffold into an empty Windows project");

        assert!(root.0.join("src/main.w").is_file());
        assert!(root.0.join("scripts/run-program.ps1").is_file());
        assert!(root.0.join("wosy.toml").is_file());
        assert_eq!(fs::read(&notes).unwrap(), b"preserve");
        let after_notes = security(&File::open(&notes).unwrap()).unwrap();
        verify_inherited_descriptor(&before_notes, &after_notes).unwrap();
        for entry in fs::read_dir(&root.0).unwrap() {
            assert!(!entry.unwrap().file_name().to_string_lossy().starts_with(".wosy-init-"));
        }
    }
}
