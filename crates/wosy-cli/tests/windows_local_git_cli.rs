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
    let remote = cli(&["dep", "add", "https://example.invalid/unsupported", "--path", "."]);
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
