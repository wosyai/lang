use super::{ROOT_ENTRIES, ScaffoldHost, scaffold_files, valid_package_name};
use crate::packages::{
    GitDirectory, snapshot::windows::identity,
    windows_fs::{OwnedDescriptor, child, child_with_security, open_root_with_access, remove_owned,
        rename_owned_no_replace, security},
};
use std::{fs::File, io::{self, Read, Write}, path::Path};
use windows_sys::{
    Wdk::Storage::FileSystem::{FILE_CREATE, FILE_DIRECTORY_FILE, FILE_NON_DIRECTORY_FILE, FILE_OPEN},
    Win32::{
        Foundation::{GENERIC_READ, GENERIC_WRITE},
        Storage::FileSystem::{DELETE, FILE_ADD_FILE, FILE_ADD_SUBDIRECTORY, FILE_LIST_DIRECTORY,
            FILE_READ_ATTRIBUTES, FILE_SHARE_READ, FILE_SHARE_WRITE},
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

struct Entry {
    name: &'static str,
    handle: File,
    access_snapshot: Vec<u8>,
    children: Vec<ChildReceipt>,
}

struct ChildReceipt {
    name: &'static str,
    identity: (u64, [u8; 16]),
    contents: Vec<u8>,
    access_snapshot: Vec<u8>,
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
            receipts.push(ChildReceipt {
                name,
                identity: identity(&file).map_err(|e| e.to_string())?,
                contents: bytes.to_vec(),
                access_snapshot: security(&file).map_err(|e| e.to_string())?,
            });
        }
        let access_snapshot = security(&handle).map_err(|e| e.to_string())?;
        Ok(Self { name, handle, access_snapshot, children: receipts })
    }

    fn still_owned(&self) -> Result<bool, String> {
        if security(&self.handle).map_err(|error| error.to_string())? != self.access_snapshot {
            return Ok(false);
        }
        if self.children.is_empty() { return Ok(true); }
        let directory = GitDirectory::new_detached_windows(self.handle.try_clone()
            .map_err(|error| error.to_string())?)?;
        let names = directory.entries().map_err(|error| error.to_string())?;
        if names.len() != self.children.len() { return Ok(false); }
        for receipt in &self.children {
            if !names.iter().any(|observed| observed == receipt.name) { return Ok(false); }
            let file = child(&self.handle, receipt.name, GENERIC_READ, FILE_SHARE_READ,
                FILE_OPEN, FILE_NON_DIRECTORY_FILE).map_err(|error| error.to_string())?;
            if identity(&file).map_err(|error| error.to_string())? != receipt.identity
                || security(&file).map_err(|error| error.to_string())? != receipt.access_snapshot
            {
                return Ok(false);
            }
            let mut bytes = Vec::new();
            file.take(receipt.contents.len() as u64 + 1).read_to_end(&mut bytes)
                .map_err(|error| error.to_string())?;
            if bytes != receipt.contents { return Ok(false); }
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
    let project_root = held;
    let label = format!(".wosy-init-{}", uuid::Uuid::now_v7());
    let stage = ScaffoldStage::create(&project_root, &label)
        .map_err(|error| format!("cannot create private scaffold stage {label}: {error}"))?;
    // A stage that contains an unexpected entry is never removed recursively.
    let mut entries = write_scaffold(&project_root, stage.file(), name)
        .map_err(|error| format!("cannot stage project: {error}; recovery under {label}"))?;
    for (index, entry) in entries.iter().enumerate() {
        if let Err(cause) = rename_owned_no_replace(&entry.handle, &project_root, entry.name) {
            // The exact file/directory handles deny replacement and writes to
            // their entries. Never recursively remove formerly live data.
            let mut notes = Vec::new();
            for prior in entries[..index].iter().rev() {
                if !prior.still_owned().unwrap_or(false) {
                    notes.push(format!("{} changed or could not be verified; left in place", prior.name));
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
    // The manifest is the last ROOT_ENTRIES item; release it only after
    // the complete payload is published and its handles have been closed.
    let manifest = entries.pop().expect("scaffold has a manifest");
    debug_assert_eq!(manifest.name, super::MANIFEST);
    drop(entries);
    drop(manifest);
    stage.remove_empty(&project_root, &label)
        .map_err(|error| format!("project initialized; cannot remove empty stage {label}: {error}"))
}

fn write_scaffold(root: &File, stage: &File, name: &str) -> Result<Vec<Entry>, String> {
    let files = scaffold_files(name, ScaffoldHost::Windows);
    let get = |path| files.iter().find(|(entry, _)| *entry == path)
        .expect("stock Windows scaffold entry").1.as_bytes();
    let mut entries = vec![
        Entry::directory(root, stage, "src", &["main.w"], &[get("src/main.w")])?,
        Entry::directory(root, stage, "scripts",
            &["build-native.ps1", "run-native.ps1", "build-wasm.ps1", "run-wasmtime.ps1", "run-program.ps1", "start.ll"],
            &[get("scripts/build-native.ps1"), get("scripts/run-native.ps1"), get("scripts/build-wasm.ps1"),
                get("scripts/run-wasmtime.ps1"), get("scripts/run-program.ps1"), get("scripts/start.ll")])?,
    ];
    for &name in &ROOT_ENTRIES[2..] {
        let mut handle = Entry::stage_inherited(root, stage, name, GENERIC_READ | GENERIC_WRITE | DELETE,
            FILE_NON_DIRECTORY_FILE)?;
        handle.write_all(get(name)).map_err(|error| format!("cannot write {name}: {error}"))?;
        let access_snapshot = security(&handle).map_err(|error| error.to_string())?;
        entries.push(Entry { name, handle, access_snapshot, children: Vec::new() });
    }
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
    fn windows_init_publishes_scaffold_and_leaves_no_staging_entries() {
        let raw = uuid::Uuid::now_v7().simple().to_string();
        let path = std::env::temp_dir().join(format!("wosy_scaffold_{raw}"));
        fs::create_dir(&path).expect("create test project");
        let root = Scratch(path);
        fs::write(root.0.join("notes.txt"), b"preserve").unwrap();

        init_windows(&root.0).expect("publish stock scaffold into an empty Windows project");

        assert!(root.0.join("src/main.w").is_file());
        assert!(root.0.join("scripts/run-program.ps1").is_file());
        assert!(root.0.join("wosy.toml").is_file());
        assert_eq!(fs::read(root.0.join("notes.txt")).unwrap(), b"preserve");
        for entry in fs::read_dir(&root.0).unwrap() {
            assert!(!entry.unwrap().file_name().to_string_lossy().starts_with(".wosy-init-"));
        }
    }
}
