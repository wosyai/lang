#![cfg(target_os = "linux")]
use std::{fmt::Write as _, fs, path::{Path, PathBuf}, process::{Command, Output}};

const MANIFEST: &str = r#"
[package]
name = "app"
default_target = "app"
[comments]
categories = []
[builders.evaluator]
command = ["python3", "evaluator.py", "build"]
toolchain_identity = "deep-evaluator-fixture"
[builders.ordinary]
command = ["python3", "final.py", "build"]
toolchain_identity = "deep-ordinary-fixture"
[runners.evaluator]
command = ["python3", "evaluator.py", "run"]
[runners.ordinary]
command = ["python3", "final.py", "run"]
[targets.app]
root = "src/main.w"
[targets.app.artifacts.main]
artifact = "Main"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "wasm-wasip1"
builder = "ordinary"
run_runner = "ordinary"
[targets.app.profiles.dev]
main_artifact = "main"
comptime_builder = "evaluator"
comptime_runner = "evaluator"
"#;

fn fixture_source(depth: usize, leaf: u32) -> String {
    let mut text = "%%start
struct copy Level0 { u32 value; }
".to_owned();
    for index in 1..depth {
        writeln!(text, "struct copy Level{index} {{ Level{} next; }}", index - 1).unwrap();
    }
    writeln!(text, "Level{} result = comptime solve {{", depth - 1).unwrap();
    writeln!(text, "u32 seed = {leaf};
Level0 layer0 = {{ .value = seed ^ 0; }};").unwrap();
    for index in 1..depth {
        writeln!(text, "Level{index} layer{index} = {{ .next = layer{}; }};", index - 1).unwrap();
    }
    writeln!(text, "layer{}
}};", depth - 1).unwrap();
    text.push_str(r#"observation = extern wasm "observation" { u32(u32) probe; };"#);
    text.push('\n');
    for index in (0..depth - 1).rev() {
        let parent = if index == depth - 2 { "result".to_owned() } else { format!("observed{}", index + 1) };
        writeln!(text, "Level{index} observed{index} = {parent}.next;").unwrap();
    }
    text.push_str("observation.probe(observed0.value);
%%end
");
    text
}

fn cli(root: &Path, command: &str, opted_in: bool) -> Output {
    let mut process = Command::new(env!("CARGO_BIN_EXE_wosy"));
    process.current_dir(root).args([command, "app", "--profile", "dev"]).env_remove("WOSY_INCREMENTAL");
    if opted_in { process.env("WOSY_INCREMENTAL", "1"); }
    process.output().unwrap()
}

#[test]
#[ignore = "uses existing local external WASI build and run tools"]
fn ordinary_frontdoor_authenticates_deep_result_and_refuses_stale_run() {
    struct Scratch(PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = Scratch(std::env::temp_dir().join(format!("wosy-deep-ordinary-{}-{now}", std::process::id())));
    fs::create_dir(&root.0).unwrap();
    fs::create_dir(root.0.join("src")).unwrap();
    fs::write(root.0.join("evaluator.py"), include_str!("fixtures/ordinary_wasip1_pair.py")).unwrap();
    fs::write(root.0.join("final.py"), include_str!("fixtures/ordinary_typed_final.py")).unwrap();
    fs::write(root.0.join("audit-compiler-reuse"), "count") .unwrap();
    fs::write(root.0.join("wosy.toml"), MANIFEST).unwrap();
    let source = root.0.join("src/main.w");
    let store = root.0.join(".wosy/artifacts/app/dev/main/incremental");
    let mut old_identity = None;
    for (depth, leaf) in [(72, 7), (96, 13)] {
        fs::write(&source, fixture_source(depth, leaf)).unwrap();
        if old_identity.is_some() {
            let refused = cli(&root.0, "run", true);
            assert!(!refused.status.success());
            assert!(String::from_utf8_lossy(&refused.stderr).contains("stale"), "{refused:?}");
        }
        let built = cli(&root.0, "build", true);
        assert!(built.status.success(), "{built:?}");
        let selected = wosy_project::SelectedArtifactGeneration::open(&store).unwrap().unwrap();
        selected.verify_committed_builder_output().unwrap();
        let receipt = selected.manifest().comptime.as_ref().unwrap();
        assert_eq!(receipt.site, "solve");
        assert_eq!(receipt.observed_evaluators.len(), 1);
        let terminal = format!("{}{leaf}{}
", "[".repeat(depth), "]".repeat(depth));
        assert_eq!(receipt.observed_evaluators[0].terminal, *blake3::hash(terminal.as_bytes()).as_bytes());
        assert_ne!(old_identity.replace(receipt.result_root), Some(receipt.result_root));
        assert!(!cli(&root.0, "run", false).status.success(), "default Run observed private opt-in output");
        let ran = cli(&root.0, "run", true);
        assert!(ran.status.success(), "{ran:?}");
        assert_eq!(String::from_utf8(ran.stdout).unwrap().trim(), leaf.to_string());
        eprintln!("ordinary non-test frontdoor depth={depth} observed leaf={leaf}");
    }
    assert_eq!(fs::read_to_string(root.0.join("evaluator-builds")).unwrap(), "build
build
");
}

#[test]
#[ignore = "uses existing local external WASI build and run tools"]
fn ordinary_frontdoor_binds_two_independent_typed_sites() {
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    struct Scratch(PathBuf);
    impl Drop for Scratch { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }
    let root = Scratch(std::env::temp_dir().join(format!("wosy-two-typed-{}-{now}", std::process::id())));
    fs::create_dir(&root.0).unwrap();
    fs::create_dir(root.0.join("src")).unwrap();
    let manifest = MANIFEST.replace(r#"["python3", "evaluator.py", "run"]"#,
        r#"["python3", "evaluator.py", "ordered-run"]"#);
    fs::write(root.0.join("wosy.toml"), format!("{manifest}\n[comptime.first]\nwatch = [\"interlock.txt\"]\n[comptime.second]\nwatch = [\"second.txt\"]\n")).unwrap();
    fs::write(root.0.join("interlock.txt"), "first observation\n").unwrap();
    fs::write(root.0.join("second.txt"), "second observation\n").unwrap();
    fs::write(root.0.join("evaluator.py"), include_str!("fixtures/ordinary_wasip1_pair.py")).unwrap();
    fs::write(root.0.join("final.py"), include_str!("fixtures/ordinary_typed_final.py")).unwrap();
    fs::write(root.0.join("audit-compiler-reuse"), "count").unwrap();
    fs::write(root.0.join("src/main.w"), r#"%%start
struct copy Leaf { u32 value; }
struct copy Wrap { Leaf next; }
Wrap a = comptime first { u32 seed = 7; Leaf x = { .value = seed ^ 0; }; { .next = x; } };
Wrap b = comptime second { u32 seed = 13; Leaf x = { .value = seed ^ 0; }; { .next = x; } };
observation = extern wasm "observation" { u32(u32) probe; };
Leaf fa = a.next;
Leaf fb = b.next;
observation.probe(fa.value);
observation.probe(fb.value);
%%end
"#).unwrap();
    let built = cli(&root.0, "build", true);
    assert!(built.status.success(), "{built:?}");
    let store = root.0.join(".wosy/artifacts/app/dev/main/incremental");
    let generation = wosy_project::SelectedArtifactGeneration::open(&store).unwrap().unwrap();
    generation.verify_committed_builder_output().unwrap();
    let receipt = generation.manifest().comptime.as_ref().unwrap();
    assert_eq!(receipt.site, "first");
    assert_eq!(receipt.additional_sites.len(), 1);
    assert_eq!(receipt.additional_sites[0].site, "second");
    assert!(!receipt.additional_sites[0].watches.is_empty());
    assert_eq!(receipt.observed_evaluators.len(), 2);
    assert_ne!(receipt.observed_evaluators[0].key, receipt.observed_evaluators[1].key);
    for (observer, terminal) in receipt.observed_evaluators.iter().zip([b"[[7]]\n".as_slice(), b"[[13]]\n".as_slice()]) {
        assert_eq!(observer.terminal, *blake3::hash(terminal).as_bytes());
    }
    let ran = cli(&root.0, "run", true);
    assert!(ran.status.success(), "{ran:?}");
    assert_eq!(String::from_utf8(ran.stdout).unwrap().trim(), "713");
    assert!(!cli(&root.0, "run", false).status.success());
    fs::write(root.0.join("second.txt"), "changed after Build\n").unwrap();
    let stale = cli(&root.0, "run", true);
    assert!(!stale.status.success());
    assert!(String::from_utf8_lossy(&stale.stderr).contains("comptime inputs are stale"), "{stale:?}");
    assert_eq!(fs::read_to_string(root.0.join("evaluator-builds")).unwrap(), "build\nbuild\n");

    // The later evaluator edits a file watched by the earlier one; neither
    // individual second-site receipt nor first-site execution is sufficient.
    fs::write(root.0.join("second.txt"), "second observation\n").unwrap();
    fs::write(root.0.join("edit-watch-at-evaluator-output"), "[[13]]\n").unwrap();
    let pointer = store.join("artifact-manifest.json");
    let before = fs::read(&pointer).unwrap();
    let interrupted = cli(&root.0, "build", true);
    assert!(!interrupted.status.success(), "{interrupted:?}");
    assert_eq!(fs::read(&pointer).unwrap(), before);
    assert_eq!(fs::read_to_string(root.0.join("evaluator-builds")).unwrap(), "build\nbuild\nbuild\nbuild\n");
    assert!(String::from_utf8_lossy(&cli(&root.0, "run", true).stderr).contains("comptime inputs are stale"));
}

#[test]
#[ignore = "uses real local CLI processes and existing external WASI tools"]
fn ordinary_frontdoor_preserves_contending_and_cancelled_typed_generations() {
    use std::{process::Stdio, thread, time::{Duration, Instant, SystemTime, UNIX_EPOCH}};
    struct Scratch(PathBuf);
    impl Drop for Scratch { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let root = Scratch(std::env::temp_dir().join(format!("wosy-typed-queue-{}-{now}", std::process::id())));
    fs::create_dir(&root.0).unwrap();
    fs::create_dir(root.0.join("src")).unwrap();
    let manifest = MANIFEST.replace(r#"["python3", "evaluator.py", "run"]"#,
        r#"["python3", "held_runner.py"]"#);
    fs::write(root.0.join("wosy.toml"), manifest).unwrap();
    fs::write(root.0.join("evaluator.py"), include_str!("fixtures/ordinary_wasip1_pair.py")).unwrap();
    fs::write(root.0.join("final.py"), include_str!("fixtures/ordinary_typed_final.py")).unwrap();
    fs::write(root.0.join("audit-compiler-reuse"), "count").unwrap();
    fs::write(root.0.join("held_runner.py"), r#"
import json
import os
from pathlib import Path
import subprocess
import sys
import time
if os.environ.get("WOSY_QUEUE_FIXTURE_LEADER") == "1":
    Path("leader-in-evaluator").write_text("ready")
    deadline = time.monotonic() + 15
    while not Path("release-leader").exists():
        if time.monotonic() >= deadline:
            sys.exit(70)
        time.sleep(.005)
record = json.loads(Path(sys.argv[1]).read_text())
sys.exit(subprocess.run(["wasmtime", "run", "-C", "cache=n", record["executable"]]).returncode)
"#).unwrap();
    let src = root.0.join("src/main.w");
    let pointer = root.0.join(".wosy/artifacts/app/dev/main/incremental/artifact-manifest.json");
    fs::write(&src, fixture_source(72, 7)).unwrap();
    fs::create_dir(root.0.join(".wosy")).unwrap();
    let coordinator = fs::File::open(root.0.join(".wosy")).unwrap();
    coordinator.lock().unwrap();
    let busy = cli(&root.0, "build", true);
    assert!(!busy.status.success());
    assert!(String::from_utf8_lossy(&busy.stderr).contains("source store is busy; retry Build"), "{busy:?}");
    assert!(!pointer.exists());
    assert!(!root.0.join("evaluator-builds").exists());
    drop(coordinator);

    let build = |leader: bool| {
        Command::new(env!("CARGO_BIN_EXE_wosy")).args(["build", "app", "--profile", "dev"])
            .current_dir(&root.0).env("WOSY_INCREMENTAL", "1")
            .env("WOSY_QUEUE_FIXTURE_LEADER", if leader { "1" } else { "0" })
            .stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap()
    };
    let wait_for_leader = || {
        let deadline = Instant::now() + Duration::from_secs(10);
        while !root.0.join("leader-in-evaluator").exists() {
            assert!(Instant::now() < deadline, "leader did not enter evaluator");
            thread::sleep(Duration::from_millis(5));
        }
    };
    let run_case = |edit: bool| {
        fs::write(&src, fixture_source(72, 7)).unwrap();
        let leader = build(true);
        wait_for_leader();
        if edit { fs::write(&src, fixture_source(96, 13)).unwrap(); }
        let mut follower = build(false);
        let deadline = Instant::now() + Duration::from_secs(10);
        while follower.try_wait().unwrap().is_none() {
            assert!(Instant::now() < deadline, "contender could not finish while previous evaluator was held");
            thread::sleep(Duration::from_millis(5));
        }
        let b = follower.wait_with_output().unwrap();
        assert!(b.status.success(), "{b:?}");
        let successor = fs::read(&pointer).unwrap();
        fs::write(root.0.join("release-leader"), "go").unwrap();
        let a = leader.wait_with_output().unwrap();
        assert_eq!(a.status.success(), !edit, "{a:?}");
        let latest = fs::read(&pointer).unwrap();
        if edit {
            assert_eq!(latest, successor, "superseded evaluator replaced the current generation");
        } else {
            let observed = |bytes: &[u8]| serde_json::from_slice::<wosy_project::ArtifactManifest>(bytes)
                .unwrap().comptime.unwrap().result_root;
            assert_eq!(observed(&latest), observed(&successor), "same source/terminal root diverged under contention");
        }
        let ran = cli(&root.0, "run", true);
        assert!(ran.status.success(), "{ran:?}");
        assert_eq!(String::from_utf8(ran.stdout).unwrap().trim(), if edit { "13" } else { "7" });
        fs::remove_file(root.0.join("leader-in-evaluator")).unwrap();
        fs::remove_file(root.0.join("release-leader")).unwrap();
    };
    run_case(false);
    run_case(true);
    // A killed request cannot update the published pointer. The explicit
    // fixture release lets its external child exit without a leaked wait.
    let published_before_interrupt = fs::read(&pointer).unwrap();
    fs::write(&src, fixture_source(72, 11)).unwrap();
    let mut interrupted = build(true);
    wait_for_leader();
    interrupted.kill().unwrap();
    fs::write(root.0.join("release-leader"), "go").unwrap();
    assert!(!interrupted.wait_with_output().unwrap().status.success());
    assert_eq!(fs::read(&pointer).unwrap(), published_before_interrupt);
    assert!(!cli(&root.0, "run", true).status.success());
    fs::write(&src, fixture_source(96, 17)).unwrap();
    let resumed = build(false).wait_with_output().unwrap();
    assert!(resumed.status.success(), "{resumed:?}");
    let selected = cli(&root.0, "run", true);
    assert!(selected.status.success(), "{selected:?}");
    assert_eq!(selected.stdout, b"17\n");
    assert_eq!(fs::read_to_string(root.0.join("evaluator-builds")).unwrap(), "build\n".repeat(6));
    assert!(!cli(&root.0, "run", false).status.success());
}

#[test]
#[ignore = "uses real local CLI and existing external WASI tools"]
fn ordinary_frontdoor_rebuilds_invalid_retained_provenance() {
    use std::{time::{SystemTime, UNIX_EPOCH}};
    struct Scratch(PathBuf);
    impl Drop for Scratch { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let root = Scratch(std::env::temp_dir().join(format!("wosy-receipt-recovery-{}-{now}", std::process::id())));
    fs::create_dir(&root.0).unwrap();
    fs::create_dir(root.0.join("src")).unwrap();
    fs::write(root.0.join("wosy.toml"), MANIFEST).unwrap();
    fs::write(root.0.join("evaluator.py"), include_str!("fixtures/ordinary_wasip1_pair.py")).unwrap();
    fs::write(root.0.join("final.py"), include_str!("fixtures/ordinary_typed_final.py")).unwrap();
    fs::write(root.0.join("audit-compiler-reuse"), "count").unwrap();
    fs::write(root.0.join("src/main.w"), fixture_source(72, 7)).unwrap();
    let store = root.0.join(".wosy/artifacts/app/dev/main/incremental");
    let pointer = store.join("artifact-manifest.json");
    let recover = || {
        let built = cli(&root.0, "build", true);
        assert!(built.status.success(), "{built:?}");
        let generation = wosy_project::SelectedArtifactGeneration::open(&store).unwrap().unwrap();
        assert!(generation.manifest().identity.compiler_identity.contains(":typed-terminal-receipt-v1:"));
        generation.verify_committed_builder_output().unwrap();
        let ran = cli(&root.0, "run", true);
        assert!(ran.status.success(), "{ran:?}");
        assert_eq!(ran.stdout, b"7\n");
        generation.manifest_path().to_owned()
    };
    let mut prior = recover();
    for damage in ["truncated-pointer", "truncated-retained-copy", "observer-digest", "missing-observer"] {
        let mut data = fs::read(&pointer).unwrap();
        match damage {
            "truncated-pointer" => {
                data.truncate(data.len() / 2);
                fs::write(&pointer, &data).unwrap();
            }
            "truncated-retained-copy" => {
                data.truncate(data.len() / 2);
                fs::write(&prior, &data).unwrap();
            }
            "observer-digest" | "missing-observer" => {
                // Both copies can be readable and equal, but are still not
                // an internally consistent receipt for this generation.
                let mut json: serde_json::Value = serde_json::from_slice(&data).unwrap();
                let observers = json["comptime"]["observed_evaluators"].as_array_mut().unwrap();
                if damage == "observer-digest" {
                    let terminal = &mut observers[0]["terminal"][0];
                    *terminal = serde_json::json!(terminal.as_u64().unwrap() ^ 1);
                } else {
                    observers.clear();
                }
                let corrupt = serde_json::to_vec_pretty(&json).unwrap();
                fs::write(&pointer, &corrupt).unwrap();
                fs::write(&prior, &corrupt).unwrap();
            }
            _ => unreachable!(),
        }
        let refused = cli(&root.0, "run", true);
        assert!(!refused.status.success(), "{damage}: {refused:?}");
        assert!(refused.stdout.is_empty(), "runner saw {damage} before provenance validation");
        let next = recover();
        assert_ne!(next, prior);
        prior = next;
        eprintln!("retained provenance {damage}: rejected, rebuilt, resumed");
    }
    assert_eq!(fs::read_to_string(root.0.join("evaluator-builds")).unwrap(), "build\n".repeat(5));
    assert!(!cli(&root.0, "run", false).status.success());
}

#[test]
#[ignore = "uses real local CLI and existing external WASI tools"]
fn ordinary_frontdoor_reuses_typed_compiler_partition_across_exact_rollbacks() {
    use std::time::{SystemTime, UNIX_EPOCH};
    struct Scratch(PathBuf);
    impl Drop for Scratch { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let root = Scratch(std::env::temp_dir().join(format!("wosy-typed-rollback-{}-{now}", std::process::id())));
    fs::create_dir(&root.0).unwrap();
    fs::create_dir(root.0.join("src")).unwrap();
    fs::write(root.0.join("wosy.toml"), MANIFEST).unwrap();
    fs::write(root.0.join("evaluator.py"), include_str!("fixtures/ordinary_wasip1_pair.py")).unwrap();
    fs::write(root.0.join("final.py"), include_str!("fixtures/ordinary_typed_final.py")).unwrap();
    fs::write(root.0.join("audit-compiler-reuse"), "count").unwrap();
    let source = root.0.join("src/main.w");
    fs::write(&source, fixture_source(72, 7)).unwrap();
    let store = root.0.join(".wosy/artifacts/app/dev/main/incremental");
    let check = |expected: u32, reused: bool| {
        let built = cli(&root.0, "build", true);
        assert!(built.status.success(), "{built:?}");
        let diagnostics = String::from_utf8_lossy(&built.stderr);
        let compiler = if reused { "reused" } else { "compiled" };
        assert!(diagnostics.contains(&format!("{compiler} compiler LLVM after executing current comptime")), "{diagnostics}");
        let generation = wosy_project::SelectedArtifactGeneration::open(&store).unwrap().unwrap();
        generation.verify_committed_builder_output().unwrap();
        let ran = cli(&root.0, "run", true);
        assert!(ran.status.success(), "{ran:?}");
        assert_eq!(ran.stdout, format!("{expected}\n").as_bytes());
        eprintln!("typed rollback guest={expected} expected LLVM phase={compiler}: {}", diagnostics.trim());
        generation.manifest_path().parent().unwrap().join("partition.ll")
    };
    check(7, false);
    check(7, true);
    fs::write(&source, fixture_source(72, 13)).unwrap();
    assert!(!cli(&root.0, "run", true).status.success());
    check(13, false);
    fs::write(&source, fixture_source(72, 7)).unwrap();
    assert!(!cli(&root.0, "run", true).status.success());
    check(7, true);
    let external = root.0.join("ordinary-typed-test-world-result");
    fs::write(&external, "19").unwrap();
    check(19, false);
    check(19, true);
    fs::remove_file(external).unwrap();
    let current = check(7, true);
    // Corrupt every former source of this exact LLVM result so neither the
    // current pointer nor its exact predecessor can admit it as a hit.
    let expected = fs::read(&current).unwrap();
    for entry in fs::read_dir(&store).unwrap() {
        let path = entry.unwrap().path().join("partition.ll");
        if fs::read(&path).is_ok_and(|bytes| bytes == expected) {
            let mut changed = expected.clone();
            changed[0] ^= 1;
            fs::write(path, changed).unwrap();
        }
    }
    check(7, false);
    for file in ["evaluator-builds", "final-builds"] {
        assert_eq!(fs::read_to_string(root.0.join(file)).unwrap(), "build\n".repeat(8));
    }
    assert!(!cli(&root.0, "run", false).status.success());
}
