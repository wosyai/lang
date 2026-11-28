#![cfg(windows)]

use std::{
    fs,
    os::windows::fs::MetadataExt,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    time::{SystemTime, UNIX_EPOCH},
};

const MANIFEST: &str = r#"[package]
name = "app"
source_root = "src"
default_target = "app"

[comments]
categories = []

[builders.native]
command = ["powershell.exe", "-NoProfile", "-NonInteractive", "-File", "scripts/build.ps1"]
toolchain_identity = "llvm-18.1.x"

[runners.native]
command = ["powershell.exe", "-NoProfile", "-NonInteractive", "-File", "scripts/run.ps1"]

[targets.app]
root = "src/main.w"
default_profile = "dev"

[targets.app.artifacts.main]
artifact = "Main"

[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "native"
builder = "native"
run_runner = "native"

[targets.app.profiles.dev]
main_artifact = "main"
"#;

const MAIN: &str = r#"%%start
sample = namespace sample "value.w";
i32 observed = sample.value;
if (observed != 17 && observed != 42) { core.system_panic(); };
%%end
"#;

const BUILD: &str = r#"param($Partition, $OutputDirectory, $Manifest, $Runtime)
$ErrorActionPreference = 'Stop'
$Artifact = Get-Content -LiteralPath $Manifest -Raw -Encoding UTF8 | ConvertFrom-Json
& $env:WOSY_WINDOWS_FIXTURE_CLANG -x ir $Partition $Runtime -o $Artifact.executable
exit $LASTEXITCODE
"#;

const RUN: &str = r#"$ErrorActionPreference = 'Stop'
$Artifact = Get-Content -LiteralPath $args[0] -Raw -Encoding UTF8 | ConvertFrom-Json
& $Artifact.executable
$Code = $LASTEXITCODE
if ($Code -eq 0) { Write-Output 'wosy-native-fixture-ran' }
exit $Code
"#;

const HELD_LOCK: &str = "wosy.lock";
const REPARSE: u32 = 0x0400;

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        for name in ["deps", ".wosy-native-next-alias"] {
            let candidate = self.0.join(name);
            match fs::symlink_metadata(&candidate) {
                Ok(metadata) if metadata.file_attributes() & REPARSE != 0 => {
                    // Remove the junction object without traversing its target.
                    if fs::remove_dir(&candidate).is_err() { return; }
                }
                Ok(_) => return,
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => (),
                Err(_) => return,
            }
        }
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn checked(output: Output, args: &[&str]) -> Output {
    assert!(output.status.success(), "{args:?}: {}\nstdout: {}\nstderr: {}",
        output.status, String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    output
}

fn git(root: &Path, args: &[&str]) -> Output {
    let mut command = Command::new("git");
    command.current_dir(root).args(args).stdin(Stdio::null())
        .env("GIT_ALLOW_PROTOCOL", "file").env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_CONFIG_NOSYSTEM", "1").env("GIT_CONFIG_GLOBAL", "NUL");
    for key in ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_CONFIG_COUNT",
        "GIT_CONFIG_PARAMETERS", "GIT_CONFIG_SYSTEM", "GIT_CONFIG", "GIT_TEMPLATE_DIR"] {
        command.env_remove(key);
    }
    checked(command.output().unwrap(), args)
}

fn commit(root: &Path, name: &str, path: &Path, program: &str) -> String {
    fs::write(root.join(path), program).unwrap();
    git(root, &["add", "--", "."]);
    git(root, &["update-index", "--chmod=+x", "--", "source/value.w"]);
    git(root, &["-c", "user.name=Wosy Native QA", "-c", "user.email=fixture@example.invalid",
        "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", name]);
    String::from_utf8(git(root, &["rev-parse", "HEAD"]).stdout).unwrap().trim().into()
}

fn fixture_clang() -> PathBuf {
    let supplied = std::env::var_os("WOSY_WINDOWS_FIXTURE_CLANG").map(PathBuf::from).or_else(|| {
        std::env::var_os("LLVM_SYS_181_PREFIX").map(|root| PathBuf::from(root).join("bin").join("clang.exe"))
    }).expect("set WOSY_WINDOWS_FIXTURE_CLANG to the existing LLVM 18 clang.exe");
    let clang = supplied.canonicalize().expect("existing Windows LLVM 18 clang.exe");
    assert!(clang.is_file() && clang.extension().and_then(|ext| ext.to_str()) == Some("exe"));
    clang
}

#[test]
fn released_cli_pins_syncs_updates_builds_and_runs_local_git_dependency() {
    let short = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().subsec_nanos();
    let scratch = std::env::temp_dir().canonicalize().unwrap()
        .join(format!("wg-{:x}-{short:08x}", std::process::id()));
    fs::create_dir(&scratch).unwrap();
    let scratch = Scratch(scratch);
    let root = &scratch.0;
    let clang = fixture_clang();
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(root)
            .args(args).stdin(Stdio::null()).env("NO_COLOR", "1")
            .env("GIT_ALLOW_PROTOCOL", "file").env("WOSY_WINDOWS_FIXTURE_CLANG", &clang)
            .output().unwrap()
    };
    let success = |args: &[&str]| checked(cli(args), args);
    let read = |path: &Path| fs::read(path).unwrap();
    let root_manifest = root.join("wosy.toml");
    let lock = root.join(HELD_LOCK);
    fs::create_dir(root.join("src")).unwrap();
    fs::create_dir(root.join("scripts")).unwrap();
    fs::write(&root_manifest, MANIFEST).unwrap();
    fs::write(root.join("src/main.w"), MAIN).unwrap();
    fs::write(root.join("scripts/build.ps1"), BUILD).unwrap();
    fs::write(root.join("scripts/run.ps1"), RUN).unwrap();
    let origin = root.join("up");
    fs::create_dir_all(origin.join("source")).unwrap();
    git(&origin, &["init", "--quiet", "--template="]);
    fs::write(origin.join("wosy.toml"), "[package]\nname = \"sample\"\nsource_root = \"source\"\n").unwrap();
    let source = Path::new("source/value.w");
    let first = "%%start\ni32 value = 17;\n%%end\n";
    let after = "%%start\ni32 value = 42;\n%%end\n";
    let first_pin = commit(&origin, "pinned", source, first);
    let remote = cli(&["dep", "add", "http://example.invalid/unsupported", "--path", "."]);
    assert!(!remote.status.success());
    assert!(String::from_utf8_lossy(&remote.stderr).contains("owned project-relative"));
    assert_eq!(&read(&root_manifest), MANIFEST.as_bytes());
    assert!(!lock.exists());

    success(&["dep", "add", "./up", "--path", "."]);
    let pinned = read(&lock);
    assert!(String::from_utf8_lossy(&pinned).contains(&first_pin));
    assert!(!root.join("deps").exists(), "add is metadata-only");
    let second_pin = commit(&origin, "successor", source, after);
    let visible = root.join("deps/sample").join(source);
    success(&["dep", "sync"]);
    assert_eq!(read(&visible), first.as_bytes());
    assert_eq!(read(&lock), pinned);
    success(&["dep", "sync"]);
    assert_eq!(read(&lock), pinned);

    success(&["build"]);
    let ran = success(&["run"]);
    assert!(String::from_utf8_lossy(&ran.stdout).contains("wosy-native-fixture-ran"));

    fs::write(&visible, b"dirty edit\n").unwrap();
    let dirty = cli(&["dep", "update"]);
    assert!(!dirty.status.success());
    assert!(String::from_utf8_lossy(&dirty.stderr).contains("unsnapshotted edits"));
    assert_eq!(read(&visible), b"dirty edit\n");
    assert_eq!(read(&lock), pinned);
    fs::write(&visible, first).unwrap();

    success(&["dep", "update"]);
    assert_eq!(read(&visible), after.as_bytes());
    let advanced = read(&lock);
    assert!(String::from_utf8_lossy(&advanced).contains(&second_pin));
    assert_ne!(advanced, pinned);
    let stale = cli(&["run"]);
    assert!(!stale.status.success());
    assert!(String::from_utf8_lossy(&stale.stderr).contains("artifact manifest is stale"));
    success(&["dep", "update"]);
    assert_eq!(read(&lock), advanced);
    success(&["build"]);
    let ran = success(&["run"]);
    assert!(String::from_utf8_lossy(&ran.stdout).contains("wosy-native-fixture-ran"));
}

const PACKAGE_PATH: &str = "modules/selected";
const PACKAGE_MANIFEST: &[u8] = b"[package]\nname = \"actual\"\nsource_root = \"source\"\n";
const INITIAL_SOURCE: &[u8] = b"%%start\ni32 value = 17;\n%%end\n";
const ADVANCED_SOURCE: &[u8] = b"%%start\ni32 value = 42;\n%%end\n";

fn transport_scratch() -> Scratch {
    let short = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().subsec_nanos();
    let scratch = std::env::temp_dir().canonicalize().unwrap()
        .join(format!("wt-{:x}-{short:08x}", std::process::id()));
    fs::create_dir(&scratch).unwrap();
    fs::write(scratch.join("wosy.toml"), b"[package]\nname = \"app\"\n").unwrap();
    Scratch(scratch)
}

fn transport_cli(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(root).args(args).stdin(Stdio::null())
        .env("NO_COLOR", "1").output().unwrap()
}

fn assert_selected_package(root: &Path, origin: &str, revision: &str) {
    use toml_edit::DocumentMut;
    let manifest = fs::read_to_string(root.join("wosy.toml")).unwrap().parse::<DocumentMut>().unwrap();
    let dependencies = manifest["dependencies"].as_table().unwrap();
    assert_eq!(dependencies.len(), 1);
    assert_eq!(dependencies["actual"]["git"].as_str(), Some(origin));
    assert_eq!(dependencies["actual"]["path"].as_str(), Some(PACKAGE_PATH));
    let lock = fs::read_to_string(root.join(HELD_LOCK)).unwrap().parse::<DocumentMut>().unwrap();
    let packages = lock["packages"].as_table().unwrap();
    assert_eq!(packages.len(), 1);
    assert_eq!(packages["actual"]["git"].as_str(), Some(origin));
    assert_eq!(packages["actual"]["rev"].as_str(), Some(revision));
    assert_eq!(packages["actual"]["path"].as_str(), Some(PACKAGE_PATH));
}

#[test]
fn git_transport_refuses_unsupported_origins_and_uses_tree_path_not_repository_basename() {
    let scratch = transport_scratch();
    let root = &scratch.0;
    let original = fs::read(root.join("wosy.toml")).unwrap();
    for source in [
        "http://example.invalid/a.git",
        "ssh://example.invalid/a.git",
        "https://fixture-user:fixture-secret@example.invalid/a.git",
        "https://example.invalid/a%2fb.git",
    ] {
        // None of these are admissible. The fake hostname is never contacted.
        let rejected = transport_cli(root, &["dep", "add", source, "--path", PACKAGE_PATH]);
        let error = String::from_utf8_lossy(&rejected.stderr);
        assert!(!rejected.status.success());
        assert!(error.contains("anonymous HTTPS"), "{error}");
        assert!(!error.contains("fixture-secret"));
        assert_eq!(fs::read(root.join("wosy.toml")).unwrap(), original);
        assert!(!root.join(HELD_LOCK).exists() && !root.join("deps").exists());
    }
    let origin = root.join("box");
    let selected = origin.join(PACKAGE_PATH);
    fs::create_dir_all(selected.join("source")).unwrap();
    git(&origin, &["init", "--quiet", "--template="]);
    fs::write(origin.join("wosy.toml"), b"[package]\nname = \"not_selected\"\n").unwrap();
    fs::write(selected.join("wosy.toml"), PACKAGE_MANIFEST).unwrap();
    fs::write(selected.join("source/value.w"), INITIAL_SOURCE).unwrap();
    git(&origin, &["add", "--", "."]);
    git(&origin, &["-c", "user.name=Wosy Native QA", "-c", "user.email=fixture@example.invalid",
        "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "selected subtree"]);
    let pin = String::from_utf8(git(&origin, &["rev-parse", "HEAD"]).stdout).unwrap();
    // Windows input spelling is allowed, but Git and wosy.lock use the same
    // portable literal tree selector as Linux.
    let args = ["dep", "add", "./box", "--path", r"modules\selected"];
    checked(transport_cli(root, &args), &args);
    assert_selected_package(root, "./box", pin.trim());
    let sync = ["dep", "sync"];
    checked(transport_cli(root, &sync), &sync);
    assert_eq!(fs::read(root.join("deps/actual/source/value.w")).unwrap(), INITIAL_SOURCE);
    assert!(!root.join("deps/box").exists() && !root.join("deps/not_selected").exists());
}

fn expected_initial_hash() -> String {
    let mut digest = blake3::Hasher::new();
    digest.update(b"wosy-package-source-v1\0");
    for (path, bytes) in [("source/value.w", INITIAL_SOURCE), ("wosy.toml", PACKAGE_MANIFEST)] {
        digest.update(&(path.len() as u64).to_le_bytes());
        digest.update(path.as_bytes());
        digest.update(blake3::hash(bytes).as_bytes());
    }
    digest.finalize().to_hex().to_string()
}

#[test]
#[ignore = "Requires a separately approved owner-controlled anonymous HTTPS fixture; never part of offline QA"]
fn approved_https_provider_preserves_exact_pin_tree_and_transactional_update() {
    use toml_edit::{DocumentMut, value};
    // Provision only in a separately authorized fixture service. The
    // published HEAD must advance OLD, with exactly PACKAGE_MANIFEST and
    // INITIAL_SOURCE/ADVANCED_SOURCE under PACKAGE_PATH at those revisions.
    let required = |name| std::env::var(name).unwrap_or_else(|_| panic!("set approved fixture {name}"));
    let origin = required("WOSY_WINDOWS_QA_HTTPS_ORIGIN");
    let old = required("WOSY_WINDOWS_QA_HTTPS_OLD");
    let head = required("WOSY_WINDOWS_QA_HTTPS_HEAD");
    assert!(origin.starts_with("https://") && !origin.contains('@'));
    assert_ne!(old, head);
    for pin in [&old, &head] {
        assert!(matches!(pin.len(), 40 | 64) && pin.bytes().all(|byte|
            matches!(byte, b'0'..=b'9' | b'a'..=b'f')));
    }
    let scratch = transport_scratch();
    let root = &scratch.0;
    let call = |args: &[&str]| checked(transport_cli(root, args), args);
    call(&["dep", "add", &origin, "--path", PACKAGE_PATH]);
    assert_selected_package(root, &origin, &head);
    assert!(!root.join("deps").exists(), "remote add pins, but does not install");
    let lock_path = root.join(HELD_LOCK);
    let mut lock = fs::read_to_string(&lock_path).unwrap().parse::<DocumentMut>().unwrap();
    lock["packages"]["actual"]["rev"] = value(&old);
    lock["packages"]["actual"]["source_hash"] = value("0".repeat(64));
    let rejected_lock = lock.to_string();
    fs::write(&lock_path, &rejected_lock).unwrap();
    let sync = ["dep", "sync"];
    let rejected = transport_cli(root, &sync);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("source hash mismatch"));
    assert_eq!(fs::read_to_string(&lock_path).unwrap(), rejected_lock);
    assert!(!root.join("deps").exists());

    lock["packages"]["actual"]["source_hash"] = value(expected_initial_hash());
    let original = lock.to_string();
    fs::write(&lock_path, &original).unwrap();
    let visible = root.join("deps/actual/source/value.w");
    call(&sync);
    assert_eq!(fs::read(&visible).unwrap(), INITIAL_SOURCE);
    assert_selected_package(root, &origin, &old);
    call(&sync);
    assert_eq!(fs::read_to_string(&lock_path).unwrap(), original);

    let update = ["dep", "update"];
    call(&update);
    assert_selected_package(root, &origin, &head);
    assert_eq!(fs::read(&visible).unwrap(), ADVANCED_SOURCE);
    let advanced = fs::read(&lock_path).unwrap();
    call(&update);
    assert_eq!(fs::read(&lock_path).unwrap(), advanced);
}
