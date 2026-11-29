use super::{ROOT_ENTRIES, valid_package_name};
use crate::packages::{
    GitDirectory, LOCKFILE, PackageLock, snapshot::{MANIFEST, windows::identity},
    windows_fs::{child, open_root_with_access, rename_owned_no_replace},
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

    fn directory(parent: &File, name: &'static str, children: &'static [&'static str],
        files: &[&[u8]]) -> io::Result<Self> {
        let handle = child(parent, name, GENERIC_READ | DELETE | FILE_ADD_FILE,
            FILE_SHARE_READ, FILE_CREATE, FILE_DIRECTORY_FILE)?;
        let mut receipts = Vec::new();
        for (&name, bytes) in children.iter().zip(files) {
            let file = Self::file(&handle, name, bytes)?;
            receipts.push((name, identity(&file)?, bytes.to_vec()));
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
    let entries = match write_scaffold(stage.file(), name) {
        Ok(entries) => entries,
        Err(error) => {
            return Err(match stage.remove_tree() {
                Ok(()) => format!("cannot stage project: {error}"),
                Err(cleanup) => format!("cannot stage project: {error}; recovery under {label}: {cleanup}"),
            });
        }
    };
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

fn write_scaffold(stage: &File, name: &str) -> io::Result<Vec<Entry>> {
    let mut entries = vec![
        Entry::directory(stage, "src", &["main.w"], &[include_bytes!("init_templates/main.w")])?,
        Entry::directory(stage, "scripts",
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
        entries.push(Entry { name, handle: Entry::file(stage, name, bytes)?, children: Vec::new() });
    }
    Ok(entries)
}