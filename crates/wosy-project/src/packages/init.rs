use std::path::Path;

#[cfg(windows)]
#[path = "init_windows.rs"]
mod windows;

#[cfg(any(windows, target_os = "macos"))]
use super::valid_package_name;
#[cfg(target_os = "macos")]
use super::GitDirectory;

#[cfg(target_os = "linux")]
use super::{
    git_sync::{Stage, Staging},
    valid_package_name, GitDirectory, ProjectSnapshot,
};
#[cfg(any(target_os = "linux", target_os = "macos", windows, test))]
use super::{snapshot::MANIFEST, LockedPackage, PackageLock, LOCKFILE};
#[cfg(any(target_os = "linux", target_os = "macos"))]
use std::{
    ffi::OsString,
    fs,
    io::{self, Read},
    os::unix::fs::MetadataExt,
};

// Seed bytes are installed by Init only. These are exactly the stdlib subtree
// of this reviewed public release input; Build never consumes the embedded copy.
#[cfg(any(target_os = "linux", target_os = "macos", windows, test))]
const SEED_REVISION: &str = "fda843019e1fd4d25c041b38a98288f4a91d45c1";
#[cfg(any(target_os = "linux", target_os = "macos", windows, test))]
const SEED_ORIGIN: &str = "https://github.com/wosyai/lang.git";
#[cfg(any(target_os = "linux", target_os = "macos", windows, test))]
const SEED_FILES: &[(&str, &str)] = &[
    (".gitignore", include_str!("../../../../stdlib/.gitignore")),
    ("scripts/build-wasm", include_str!("../../../../stdlib/scripts/build-wasm")),
    ("scripts/run-wasmtime", include_str!("../../../../stdlib/scripts/run-wasmtime")),
    ("scripts/start.ll", include_str!("../../../../stdlib/scripts/start.ll")),
    ("src/bootstrap.w", include_str!("../../../../stdlib/src/bootstrap.w")),
    ("src/checked_access.w", include_str!("../../../../stdlib/src/checked_access.w")),
    ("src/integer_modes.w", include_str!("../../../../stdlib/src/integer_modes.w")),
    ("src/wasi/preview1.w", include_str!("../../../../stdlib/src/wasi/preview1.w")),
    ("tests/smoke.w", include_str!("../../../../stdlib/tests/smoke.w")),
    ("wosy.lock", include_str!("../../../../stdlib/wosy.lock")),
    ("wosy.meta.json", include_str!("../../../../stdlib/wosy.meta.json")),
    ("wosy.toml", include_str!("../../../../stdlib/wosy.toml")),
];

#[cfg(any(target_os = "linux", target_os = "macos", windows, test))]
fn stdlib_lock() -> PackageLock {
    let mut hash = blake3::Hasher::new();
    hash.update(b"wosy-package-source-v1\0");
    for (path, data) in SEED_FILES {
        hash.update(&(path.len() as u64).to_le_bytes());
        hash.update(path.as_bytes());
        hash.update(blake3::hash(data.as_bytes()).as_bytes());
    }
    let pin = LockedPackage {
        source: crate::GitSource { origin: SEED_ORIGIN.into(), package_path: "stdlib".into() },
        revision: super::git_wire::GitOid::parse(SEED_REVISION).expect("reviewed stdlib Git revision"),
        source_hash: hash.finalize().to_hex().to_string(),
    };
    let mut lock = PackageLock::default();
    lock.packages.insert("std".into(), pin);
    lock
}

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn stdlib_receipt(project: &super::GitDirectory, checkout: &super::GitDirectory) -> Result<String, String> {
    let lock = stdlib_lock();
    let pin = &lock.packages["std"];
    let tree = super::git_sync::tree_identity(checkout)?;
    if tree.original_v1 != pin.source_hash {
        return Err("embedded stdlib bytes do not match the init pin".into());
    }
    super::git_sync::overlay_receipt(
        project, checkout, "std", pin, super::patches::PatchStack::empty().identity(),
        tree.working, &super::git_sync::FrozenRoutes::capture(&Default::default()),
    )
}

/// Write the supported base-language project scaffold into an existing
/// directory, with no implicit package resolution or tooling invocation.
pub fn init_project(root: &Path) -> Result<(), String> {
    #[cfg(target_os = "linux")]
    {
        init_linux(root)
    }
    #[cfg(windows)]
    {
        windows::init_windows(root)
    }
    #[cfg(target_os = "macos")]
    {
        init_darwin(root)
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
    {
        let _ = root;
        Err("wosy init currently requires Linux".to_owned())
    }
}

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
const ROOT_ENTRIES: &[&str] = &[
    "src",
    "scripts",
    "deps",
    ".gitignore",
    LOCKFILE,
    "wosy.meta.json",
    MANIFEST,
];

#[cfg(target_os = "linux")]
fn init_linux(root: &Path) -> Result<(), String> {
    let snapshot = ProjectSnapshot::writer(root)?;
    let name = snapshot
        .root()
        .file_name()
        .and_then(|name| name.to_str())
        .filter(|name| valid_package_name(name) && *name != "std")
        .ok_or_else(|| "init needs a snake_case project directory name starting with a letter, other than std".to_owned())?;
    let project = snapshot.git_project()?;
    let physical = project
        .directory
        .descriptor_path()
        .map_err(|error| format!("cannot access project directory: {error}"))?;

    for entry in ROOT_ENTRIES {
        match fs::symlink_metadata(physical.join(entry)) {
            Ok(_) => return Err(format!("cannot initialize project: {entry} already exists")),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(format!("cannot inspect {entry}: {error}")),
        }
    }

    // Share the anchored, private staging directory with package commands.
    // Git is not invoked. Publish the manifest last so readers cannot
    // discover a project before all of its inputs have been put in place.
    let mut staging = Staging::default();
    let stage = staging.workspace(&project)?;
    write_posix_scaffold(&stage.handle, &project.directory, name)?;
    publish_scaffold(stage, &project.directory, |_| {})
}

#[cfg(any(target_os = "linux", target_os = "macos", windows, test))]
#[derive(Clone, Copy)]
enum ScaffoldHost {
    #[cfg(any(target_os = "linux", target_os = "macos", test))]
    Posix,
    #[cfg(any(windows, test))]
    Windows,
}

#[cfg(any(target_os = "linux", target_os = "macos", windows, test))]
fn scaffold_files(name: &str, host: ScaffoldHost) -> Vec<(&'static str, String)> {
    let (command, suffix, transport) = match host {
        #[cfg(any(target_os = "linux", target_os = "macos", test))]
        ScaffoldHost::Posix => (r#""sh""#, "", ""),
        #[cfg(any(windows, test))]
        ScaffoldHost::Windows => (
            r#""powershell.exe", "-NoProfile", "-NonInteractive", "-File""#,
            ".ps1",
            "\nargv_transport = \"powershell-file-v1\"",
        ),
    };
    let manifest = include_str!("init_templates/project.toml")
        .replace("@package@", name)
        .replace("@stdlib_origin@", SEED_ORIGIN)
        .replace("@script_command@", command)
        .replace("@script_suffix@", suffix)
        .replace("@argv_transport@", transport);
    let mut files = vec![
        (MANIFEST, manifest),
        (LOCKFILE, stdlib_lock().render()),
        ("wosy.meta.json", "{}\n".into()),
        (".gitignore", "/deps/\n/.wosy/\n/references/wosy/\n".into()),
        ("src/main.w", include_str!("init_templates/main.w").into()),
        ("scripts/start.ll", include_str!("init_templates/start.ll").into()),
    ];
    let scripts: &[(&str, &str)] = match host {
        #[cfg(any(target_os = "linux", target_os = "macos", test))]
        ScaffoldHost::Posix => &[
            ("scripts/build-native", include_str!("init_templates/build-native")),
            ("scripts/run-native", include_str!("init_templates/run-native")),
            ("scripts/build-wasm", include_str!("init_templates/build-wasm")),
            ("scripts/run-wasmtime", include_str!("init_templates/run-wasmtime")),
        ],
        #[cfg(any(windows, test))]
        ScaffoldHost::Windows => &[
            ("scripts/build-native.ps1", include_str!("init_templates/build-native.ps1")),
            ("scripts/run-native.ps1", include_str!("init_templates/run-native.ps1")),
            ("scripts/build-wasm.ps1", include_str!("init_templates/build-wasm.ps1")),
            ("scripts/run-wasmtime.ps1", include_str!("init_templates/run-wasmtime.ps1")),
            ("scripts/run-program.ps1", include_str!("init_templates/run-program.ps1")),
        ],
    };
    files.extend(scripts.iter().copied().map(|(path, text)| (path, text.into())));
    files.extend([
        ("deps/std/.gitignore", SEED_FILES[0].1.to_owned()),
        ("deps/std/scripts/build-wasm", SEED_FILES[1].1.to_owned()),
        ("deps/std/scripts/run-wasmtime", SEED_FILES[2].1.to_owned()),
        ("deps/std/scripts/start.ll", SEED_FILES[3].1.to_owned()),
        ("deps/std/src/bootstrap.w", SEED_FILES[4].1.to_owned()),
        ("deps/std/src/checked_access.w", SEED_FILES[5].1.to_owned()),
        ("deps/std/src/integer_modes.w", SEED_FILES[6].1.to_owned()),
        ("deps/std/src/wasi/preview1.w", SEED_FILES[7].1.to_owned()),
        ("deps/std/tests/smoke.w", SEED_FILES[8].1.to_owned()),
        ("deps/std/wosy.lock", SEED_FILES[9].1.to_owned()),
        ("deps/std/wosy.meta.json", SEED_FILES[10].1.to_owned()),
        ("deps/std/wosy.toml", SEED_FILES[11].1.to_owned()),
        ("deps/.wosy-pins/std", String::new()),
    ]);
    files
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn write_posix_scaffold(stage: &GitDirectory, project: &GitDirectory, name: &str) -> Result<(), String> {
    use std::io::Write;
    for (path, mut text) in scaffold_files(name, ScaffoldHost::Posix) {
        if path == "deps/.wosy-pins/std" {
            let checkout = stage.directory(Path::new("deps/std"))?.ok_or("private std checkout disappeared")?;
            text = stdlib_receipt(project, &checkout)?;
        }
        let path = Path::new(path);
        let parent = stage.ensure_subdirectories(path.parent().expect("static scaffold path"))?;
        parent.create_private_file(Path::new(path.file_name().expect("static scaffold filename")))
            .and_then(|mut file| file.write_all(text.as_bytes()))
            .map_err(|error| format!("cannot stage {}: {error}", path.display()))?;
    }
    Ok(())
}

#[cfg(test)]
mod scaffold_tests {
    use super::*;

    #[test]
    #[cfg(target_os = "linux")]
    fn init_publishes_a_resolvable_std_pin_with_verified_installed_sources() {
        let temp = std::env::temp_dir().join(format!("wosy-stdlib-seed-{}", uuid::Uuid::now_v7()));
        let root = temp.join("seeded_app");
        fs::create_dir_all(&root).unwrap();
        init_project(&root).expect("seed a stock project without Git commands");
        let config = crate::ProjectConfiguration::load_with_manifest(&root).unwrap().0;
        let (_, checkout) = config.git_package("std").unwrap().expect("ordinary locked Git std");
        for (path, expected) in SEED_FILES {
            assert_eq!(checkout.read_text(Path::new(path)).unwrap().as_deref(), Some(*expected));
        }
        drop(config);
        super::super::sync_dependencies(&root).expect("unchanged stock std must need no network");
        fs::remove_dir_all(temp).unwrap();
    }

    #[test]
    fn custom_runners_do_not_use_stock_powershell_transport() {
        let raw = r#"[runners.custom]
command = ["powershell.exe", "-NoProfile", "-NonInteractive", "-File", "scripts/custom.ps1"]
"#;
        let custom = raw.parse::<toml_edit::DocumentMut>().unwrap();
        let runners = crate::named_runners(custom.get("runners")).unwrap();
        assert_eq!(runners["custom"].argv_transport, None);
        assert!(!serde_json::to_string(&runners["custom"]).unwrap().contains("argv_transport"));
        let with_transport = format!("{raw}argv_transport = \"powershell-file-v1\"\n");
        let marked = with_transport.parse::<toml_edit::DocumentMut>().unwrap();
        assert!(crate::named_runners(marked.get("runners")).is_err());
    }

    #[test]
    fn stock_scripts_match_their_host_manifest() {
        for (host, prefix, suffix) in [
            (ScaffoldHost::Posix, &["sh"][..], ""),
            (ScaffoldHost::Windows, &["powershell.exe", "-NoProfile", "-NonInteractive", "-File"][..], ".ps1"),
        ] {
            let files = scaffold_files("test_app", host);
            let content = |path: &str| {
                files.iter().find(|(name, _)| *name == path).unwrap().1.as_str()
            };
            let manifest = content(MANIFEST).parse::<toml_edit::DocumentMut>().unwrap();
            assert_eq!(manifest["package"]["name"].as_str(), Some("test_app"));
            let parsed_runners = crate::named_runners(manifest.get("runners")).unwrap();
            for runner in parsed_runners.values() {
                let expected = if suffix == ".ps1" {
                    Some(crate::RunnerArgvTransport::PowerShellFileV1)
                } else {
                    None
                };
                assert_eq!(runner.argv_transport, expected);
            }
            assert_eq!(content(LOCKFILE), stdlib_lock().render());
            assert_eq!(manifest["dependencies"]["std"]["git"].as_str(), Some(SEED_ORIGIN));
            assert_eq!(content("wosy.meta.json"), "{}\n");
            assert_eq!(manifest["targets"]["app"]["artifacts"]["main"]["profiles"]["dev"]["output"].as_str(), Some("native"));
            assert_eq!(manifest["targets"]["app"]["artifacts"]["main"]["profiles"]["wasm"]["output"].as_str(), Some("wasm-wasip1"));
            for (section, profile, name) in [
                ("builders", "native", "build-native"),
                ("builders", "llvm_wasm", "build-wasm"),
                ("runners", "native", "run-native"),
                ("runners", "wasmtime", "run-wasmtime"),
            ] {
                let path = format!("scripts/{name}{suffix}");
                let command = manifest[section][profile]["command"].as_array().unwrap();
                let actual = command.iter().map(|value| value.as_str().unwrap()).collect::<Vec<_>>();
                let expected = prefix.iter().copied().chain([path.as_str()]).collect::<Vec<_>>();
                assert_eq!(actual, expected);
                assert!(!content(&path).is_empty());
            }
        }
        for (path, text) in scaffold_files("test_app", ScaffoldHost::Windows) {
            if path.starts_with("scripts/build-") {
                assert!(text.contains("$Artifact.executable"));
            } else if path == "scripts/run-native.ps1" || path == "scripts/run-wasmtime.ps1" {
                assert!(text.contains("$env:WOSY_ARTIFACT_EXECUTABLE"));
                assert!(text.contains("Get-WosyProgramArguments"));
            }
        }
    }
}


#[cfg(target_os = "macos")]
fn init_darwin(root: &Path) -> Result<(), String> {
    use std::{cell::Cell, os::unix::fs::OpenOptionsExt, sync::atomic::{AtomicU64, Ordering}};

    let physical = root.canonicalize().map_err(|error| format!("cannot resolve project root: {error}"))?;
    let name = physical.file_name().and_then(|name| name.to_str())
        .filter(|name| valid_package_name(name) && *name != "std")
        .ok_or("init needs a snake_case project directory name starting with a letter, other than std")?;
    let held = fs::OpenOptions::new().read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW_ANY | libc::O_NONBLOCK)
        .open(&physical).map_err(|error| format!("cannot open project directory: {error}"))?;
    held.lock().map_err(|error| format!("cannot lock project directory: {error}"))?;
    let project = GitDirectory::new(held)?;
    for entry in ROOT_ENTRIES {
        match project.open(Path::new(entry)) {
            Ok(None) => (),
            Ok(Some(_)) => return Err(format!("cannot initialize project: {entry} already exists")),
            Err(error) => return Err(format!("cannot inspect {entry}: {error}")),
        }
    }
    static SERIAL: AtomicU64 = AtomicU64::new(0);
    let stage_name = loop {
        let stage_name = format!(".wosy-init-{}-{}", std::process::id(), SERIAL.fetch_add(1, Ordering::Relaxed));
        match project.mkdir_private(Path::new(&stage_name)) {
            Ok(()) => break stage_name,
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => (),
            Err(error) => return Err(format!("cannot create private stage: {error}")),
        }
    };
    let leaf = Path::new(&stage_name);
    let display = physical.join(leaf);
    let stage = project.directory(leaf)?.ok_or("private init stage disappeared")?;
    write_posix_scaffold(&stage, &project, name)
        .map_err(|error| format!("{error}; recovery under {}", display.display()))?;
    let preserve = Cell::new(false);
    publish_held_scaffold(&stage, &display, &preserve, &project, |_| {})
        .map_err(|error| if preserve.get() { error } else { format!("{error}; recovery under {}", display.display()) })?;
    if project.directory(leaf)?.as_ref() != Some(&stage) {
        return Err("project initialized; the original stage name changed".into());
    }
    project.remove_empty_directory(leaf)
        .map_err(|error| format!("project initialized; cannot remove empty stage {}: {error}", display.display()))
}
// A rename does not change file identity, mode or contents. Remember the
// exact staged entries so rollback can distinguish outside work from ours.
#[cfg(any(target_os = "linux", target_os = "macos"))]
struct EntryReceipt {
    // Keep the original inode alive even if another writer removes its name.
    _original: fs::File,
    metadata: fs::Metadata,
    payload: PayloadReceipt,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
enum PayloadReceipt {
    File(Vec<u8>),
    Directory(Vec<(OsString, EntryReceipt)>),
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl EntryReceipt {
    fn capture(parent: &GitDirectory, name: &Path, allowed_depth: usize) -> Result<Self, String> {
        let mut file = parent
            .open(name)?
            .ok_or_else(|| format!("staged entry {} disappeared", name.display()))?;
        let metadata = file.metadata().map_err(|error| error.to_string())?;
        let original = file.try_clone().map_err(|error| error.to_string())?;
        let payload = if metadata.is_dir() && allowed_depth > 0 {
            let directory = GitDirectory::new(file)?;
            let mut names = directory.entries().map_err(|error| error.to_string())?;
            names.sort_unstable();
            let files = names
                .into_iter()
                .map(|name| {
                    let receipt = Self::capture(&directory, Path::new(&name), allowed_depth - 1)?;
                    Ok((name, receipt))
                })
                .collect::<Result<Vec<_>, String>>()?;
            PayloadReceipt::Directory(files)
        } else if metadata.is_file() {
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes)
                .map_err(|error| error.to_string())?;
            PayloadReceipt::File(bytes)
        } else {
            return Err(format!("unexpected staged entry {}", name.display()));
        };
        Ok(Self {
            _original: original,
            metadata,
            payload,
        })
    }

    fn matches(&self, parent: &GitDirectory, name: &Path) -> Result<bool, String> {
        let Some(file) = parent.open(name)? else {
            return Ok(false);
        };
        let now = file.metadata().map_err(|error| error.to_string())?;
        let identity = |m: &fs::Metadata| {
            (m.dev(), m.ino(), m.mode(), m.uid(), m.gid(), m.mtime(), m.mtime_nsec())
        };
        if identity(&now) != identity(&self.metadata) {
            return Ok(false);
        }
        match &self.payload {
            PayloadReceipt::File(contents) => {
                if now.len() != contents.len() as u64 {
                    return Ok(false);
                }
                let mut bytes = Vec::new();
                file.take(now.len() + 1)
                    .read_to_end(&mut bytes)
                    .map_err(|error| error.to_string())?;
                Ok(bytes == *contents)
            }
            PayloadReceipt::Directory(receipts) => {
                let directory = GitDirectory::new(file)?;
                // The private receipt names are sorted. Walk live names
                // lazily; there is no need to list or sort a user directory.
                let mut seen = vec![false; receipts.len()];
                for name in directory.entry_names().map_err(|error| error.to_string())? {
                    let name = name.map_err(|error| error.to_string())?;
                    let Ok(index) = receipts.binary_search_by(|(expected, _)| expected.cmp(&name))
                    else {
                        return Ok(false);
                    };
                    if std::mem::replace(&mut seen[index], true) {
                        return Ok(false);
                    }
                }
                if seen.contains(&false) {
                    return Ok(false);
                }
                for (name, receipt) in receipts {
                    if !receipt.matches(&directory, Path::new(name))? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
    }
}

#[cfg(target_os = "linux")]
fn publish_scaffold(
    stage: &Stage,
    project: &GitDirectory,
    before_publish: impl Fn(&str),
) -> Result<(), String> {
    publish_held_scaffold(&stage.handle, &stage.display, &stage.preserve, project, before_publish)
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn publish_held_scaffold(
    stage: &GitDirectory,
    display: &Path,
    preserve: &std::cell::Cell<bool>,
    project: &GitDirectory,
    before_publish: impl Fn(&str),
) -> Result<(), String> {
    let receipts = ROOT_ENTRIES
        .iter()
        .map(|entry| EntryReceipt::capture(stage, Path::new(entry), if *entry == "deps" { 4 } else { 1 }))
        .collect::<Result<Vec<_>, _>>()?;
    for (index, entry) in ROOT_ENTRIES.iter().enumerate() {
        before_publish(entry);
        let name = Path::new(entry);
        if let Err(cause) = stage.rename(name, project, name) {
            let mut notes = Vec::new();
            for (published, receipt) in ROOT_ENTRIES[..index].iter().zip(&receipts).rev() {
                let path = Path::new(published);
                if !receipt.matches(project, path).unwrap_or(false) {
                    notes.push(format!(
                        "{published} no longer matches scaffold; left in place"
                    ));
                    continue;
                }
                if let Err(error) = project.rename(path, stage, path) {
                    notes.push(format!("{published} was not moved: {error}"));
                    continue;
                }
                // A non-cooperating writer could swap or change the entry
                // between the comparison and rename. Restore a mismatch
                // without replacing anything newly present at the live path.
                // Never recursively delete a formerly live entry: an editor
                // may even have an open descriptor to it after both checks.
                preserve.set(true);
                if !receipt.matches(stage, path).unwrap_or(false) {
                    match stage.rename(path, project, path) {
                        Ok(()) => notes.push(format!("{published} changed; restored in place")),
                        Err(error) => notes.push(format!("{published} could not be restored: {error}")),
                    }
                }
            }
            if preserve.get() {
                notes.push(format!("recovery under {}", display.display()));
            }
            let detail = notes
                .into_iter()
                .map(|note| format!("; {note}"))
                .collect::<String>();
            return Err(format!("cannot publish {entry}: {cause}{detail}"));
        }
    }
    Ok(())
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use std::{
        env,
        path::PathBuf,
        time::{SystemTime, UNIX_EPOCH},
    };

    struct Temp(PathBuf);

    impl Drop for Temp {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn with_scaffold(action: impl FnOnce(&Path, &Stage, &GitDirectory)) {
        let time = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root = Temp(env::temp_dir().join(format!(
            "wosy-init-rollback-{}-{time}",
            std::process::id()
        )));
        fs::create_dir(&root.0).unwrap();
        let snapshot = ProjectSnapshot::writer(&root.0).unwrap();
        let project = snapshot.git_project().unwrap();
        let mut staging = Staging::default();
        let stage = staging.workspace(&project).unwrap();
        write_posix_scaffold(&stage.handle, &project.directory, "test_app").unwrap();
        let display = stage.display.clone();
        action(&root.0, stage, &project.directory);
        drop(staging);
        assert!(display.is_dir(), "named recovery must outlive staging");
    }

    #[test]
    fn late_manifest_collision_recovers_every_unmodified_published_entry() {
        with_scaffold(|root, stage, project| {
            let error = publish_scaffold(stage, project, |entry| {
                if entry == MANIFEST {
                    fs::write(root.join(MANIFEST), b"existing project").unwrap();
                }
            })
            .unwrap_err();
            assert!(error.contains("cannot publish wosy.toml"), "{error}");
            assert!(error.contains(stage.display.to_string_lossy().as_ref()), "{error}");
            assert_eq!(fs::read(root.join(MANIFEST)).unwrap(), b"existing project");
            assert!(ROOT_ENTRIES[..ROOT_ENTRIES.len() - 1]
                .iter()
                .all(|entry| !root.join(entry).exists()));
            assert!(ROOT_ENTRIES.iter().all(|entry| stage.path.join(entry).exists()));
            assert_eq!(fs::read_dir(root).unwrap().count(), 2);
        });
    }

    #[test]
    fn rollback_leaves_replaced_entry_and_added_directory_child_in_place() {
        with_scaffold(|root, stage, project| {
            let error = publish_scaffold(stage, project, |entry| {
                if entry == MANIFEST {
                    fs::rename(root.join("src"), root.join("saved_src")).unwrap();
                    fs::create_dir(root.join("src")).unwrap();
                    fs::write(root.join("src/user.w"), b"user replacement").unwrap();
                    fs::write(root.join("scripts/user.txt"), b"user addition").unwrap();
                    fs::write(root.join(MANIFEST), b"existing project").unwrap();
                }
            })
            .unwrap_err();
            assert!(error.contains("scripts no longer matches scaffold; left in place"), "{error}");
            assert!(error.contains("src no longer matches scaffold; left in place"), "{error}");
            assert_eq!(fs::read(root.join("src/user.w")).unwrap(), b"user replacement");
            assert_eq!(fs::read(root.join("scripts/user.txt")).unwrap(), b"user addition");
            assert_eq!(
                fs::read(root.join("saved_src/main.w")).unwrap(),
                include_bytes!("init_templates/main.w"),
            );
            assert_eq!(fs::read(root.join(MANIFEST)).unwrap(), b"existing project");
            assert!(!root.join(LOCKFILE).exists());
            assert!(stage.path.join(LOCKFILE).is_file());
            assert!(!stage.path.join("src").exists());
            assert!(!stage.path.join("scripts").exists());
        });
    }
}
