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
