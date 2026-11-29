use super::{ROOT_ENTRIES, valid_package_name};
use crate::packages::{
    GitDirectory, LOCKFILE, PackageLock, snapshot::{MANIFEST, windows::identity},
    windows_fs::{child, open_root_with_access, remove_owned, rename_owned_no_replace, security},
};
use std::{fs::File, io::{self, Read, Write}, path::Path};
use windows_sys::{
    Wdk::Storage::FileSystem::{FILE_CREATE, FILE_DIRECTORY_FILE, FILE_NON_DIRECTORY_FILE, FILE_OPEN},
    Win32::{
        Foundation::{GENERIC_READ, GENERIC_WRITE},
        Storage::FileSystem::{DELETE, FILE_ADD_FILE, FILE_ADD_SUBDIRECTORY, FILE_LIST_DIRECTORY,
            FILE_READ_ATTRIBUTES, FILE_SHARE_READ},
    },
};

struct Entry {
    name: &'static str,
    handle: File,
    children: Vec<(&'static str, (u64, [u8; 16]), Vec<u8>)>,
}

impl Entry {
    fn file(parent: &File, name: &str, bytes: &[u8]) -> io::Result<File> {
        let mut file = child(parent, name, GENERIC_READ | GENERIC_WRITE | DELETE, FILE_SHARE_READ,
            FILE_CREATE, FILE_NON_DIRECTORY_FILE)?;
        file.write_all(bytes)?;
        Ok(file)
    }


    // NTFS retains the source DACL on same-volume rename. Create an
    // empty entry directly under the destination to inherit its normal
    // ACL, then move the exact held object into the private stage before
    // writing any scaffold data. No existing object's permissions change.
    fn stage_inherited(root: &File, stage: &File, name: &str, access: u32, kind: u32)
        -> Result<File, String> {
        let scratch = format!(".wosy-init-acl-{}", uuid::Uuid::now_v7());
        let file = child(root, &scratch, access, 0, FILE_CREATE, kind)
            .map_err(|error| format!("cannot create inherited {name}: {error}"))?;
        let stage_empty = || -> io::Result<()> {
            let inherited = security(&file)?;
            rename_owned_no_replace(&file, stage, name)?;
            if security(&file)? != inherited {
                return Err(io::Error::other("staged entry did not retain the destination ACL"));
            }
            Ok(())
        };
        if let Err(cause) = stage_empty() {
            return Err(match remove_owned(&file) {
                Ok(()) => format!("cannot stage {name}: {cause}"),
                Err(cleanup) => format!("cannot stage {name}: {cause}; recovery under {scratch}: {cleanup}"),
            });
        }
        Ok(file)
    }

    fn directory(root: &File, stage: &File, name: &'static str, children: &'static [&'static str],
        files: &[&[u8]]) -> Result<Self, String> {
        let handle = Self::stage_inherited(root, stage, name, GENERIC_READ | DELETE | FILE_ADD_FILE,
            FILE_DIRECTORY_FILE)?;
        let directory = GitDirectory::new_detached_windows(handle.try_clone().map_err(|e| e.to_string())?)?;
        if !directory.entries().map_err(|e| e.to_string())?.is_empty() {
            return Err(format!("inherited directory {name} is not empty; preserved"));
        }
        let mut receipts = Vec::new();
        for (&name, bytes) in children.iter().zip(files) {
            let file = Self::file(&handle, name, bytes).map_err(|e| e.to_string())?;
            receipts.push((name, identity(&file).map_err(|e| e.to_string())?, bytes.to_vec()));
        }
        Ok(Self { name, handle, children: receipts })
    }

    fn still_owned(&self) -> Result<bool, String> {
        if self.children.is_empty() { return Ok(true); }
        let directory = GitDirectory::new_detached_windows(self.handle.try_clone()
            .map_err(|error| error.to_string())?)?;
        let names = directory.entries().map_err(|error| error.to_string())?;
        if names.len() != self.children.len() { return Ok(false); }
        for (name, original, expected) in &self.children {
            if !names.iter().any(|observed| observed == *name) { return Ok(false); }
            let file = child(&self.handle, name, GENERIC_READ, FILE_SHARE_READ,
                FILE_OPEN, FILE_NON_DIRECTORY_FILE).map_err(|error| error.to_string())?;
            if identity(&file).map_err(|error| error.to_string())? != *original { return Ok(false); }
            let mut bytes = Vec::new();
            file.take(expected.len() as u64 + 1).read_to_end(&mut bytes)
                .map_err(|error| error.to_string())?;
            if bytes != *expected { return Ok(false); }
        }
        Ok(true)
    }
}

pub(super) fn init_windows(root: &Path) -> Result<(), String> {
    let name = root.file_name().and_then(|name| name.to_str()).filter(|name| valid_package_name(name))
        .ok_or("init needs a snake_case project directory name starting with a letter")?;
    let held = open_root_with_access(root, FILE_LIST_DIRECTORY | FILE_READ_ATTRIBUTES | FILE_ADD_FILE | FILE_ADD_SUBDIRECTORY)
        .map_err(|error| format!("cannot access project directory: {error}"))?;
    for &entry in ROOT_ENTRIES {
        match child(&held, entry, FILE_READ_ATTRIBUTES, FILE_SHARE_READ, FILE_OPEN, 0) {
            Ok(_) => return Err(format!("cannot initialize project: {entry} already exists")),
            Err(error) if error.kind() == io::ErrorKind::NotFound => (),
            Err(error) => return Err(format!("cannot inspect {entry}: {error}")),
        }
    }
    let project_root = held.try_clone().map_err(|error| error.to_string())?;
    let project = GitDirectory::new_detached_windows(held)?;
    let label = format!(".wosy-init-{}", uuid::Uuid::now_v7());
    let stage = project.detached_private_stage(Path::new(&label)).map_err(|error| error.to_string())?;
    // A stage that contains an unexpected entry is never removed recursively.
    let entries = write_scaffold(&project_root, stage.file(), name)
        .map_err(|error| format!("cannot stage project: {error}; recovery under {label}"))?;
    for (index, entry) in entries.iter().enumerate() {
        if let Err(cause) = rename_owned_no_replace(&entry.handle, &project_root, entry.name) {
            // The exact file/directory handles deny replacement and writes to
            // their entries. Never recursively remove formerly live data.
            let mut notes = Vec::new();
            for prior in entries[..index].iter().rev() {
                if !prior.still_owned().unwrap_or(false) {
                    notes.push(format!("{} has unexpected entries; left in place", prior.name));
                } else if let Err(error) = rename_owned_no_replace(&prior.handle, stage.file(), prior.name) {
                    notes.push(format!("{} was not moved: {error}", prior.name));
                } else if !prior.still_owned().unwrap_or(false) {
                    match rename_owned_no_replace(&prior.handle, &project_root, prior.name) {
                        Ok(()) => notes.push(format!("{} changed; restored in place", prior.name)),
                        Err(error) => notes.push(format!("{} could not be restored: {error}", prior.name)),
                    }
                }
            }
            return Err(format!("cannot publish {}: {cause}; recovery under {label}{}",
                entry.name, notes.into_iter().map(|note| format!("; {note}")).collect::<String>()));
        }
    }
    drop(entries);
    stage.remove_empty().map_err(|error| format!("project initialized; cannot remove empty stage {label}: {error}"))
}

fn write_scaffold(root: &File, stage: &File, name: &str) -> Result<Vec<Entry>, String> {
    let mut entries = vec![
        Entry::directory(root, stage, "src", &["main.w"], &[include_bytes!("init_templates/main.w")])?,
        Entry::directory(root, stage, "scripts",
            &["build-native.ps1", "run-native.ps1", "build-wasm.ps1", "run-wasmtime.ps1", "start.ll"],
            &[include_bytes!("init_templates/build-native.ps1"), include_bytes!("init_templates/run-native.ps1"),
                include_bytes!("init_templates/build-wasm.ps1"), include_bytes!("init_templates/run-wasmtime.ps1"),
                include_bytes!("init_templates/start.ll")])?,
    ];
    let manifest = ["build-native", "run-native", "build-wasm", "run-wasmtime"].into_iter().fold(
        include_str!("init_templates/project.toml").replace("@package@", name),
        |manifest, script| {
            let template = format!(r#"["python3", "scripts/{script}"]"#);
            let command = format!(r#"["powershell.exe", "-NoProfile", "-NonInteractive", "-File", "scripts/{script}.ps1"]"#);
            manifest.replace(&template, &command)
        },
    );
    for (name, bytes) in [
        (".gitignore", b"/deps/\n/.wosy/\n/references/wosy/\n".as_slice()),
        (LOCKFILE, PackageLock::default().render().as_bytes()),
        ("wosy.meta.json", b"{}\n"),
        (MANIFEST, manifest.as_bytes()),
    ] {
        let mut handle = Entry::stage_inherited(root, stage, name, GENERIC_READ | GENERIC_WRITE | DELETE,
            FILE_NON_DIRECTORY_FILE)?;
        handle.write_all(bytes).map_err(|error| format!("cannot write {name}: {error}"))?;
        entries.push(Entry { name, handle, children: Vec::new() });
    }
    Ok(entries)
}
