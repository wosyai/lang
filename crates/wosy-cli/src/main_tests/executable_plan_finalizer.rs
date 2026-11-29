use super::*;
use std::{num::NonZeroUsize, os::unix::fs::DirBuilderExt, sync::Arc, time::Duration};
use wosy_cli::{
    artifact_inputs::ExecutedOrdinaryGeneration,
    source_recovery::ClientSourceLimits,
    source_state::{AcknowledgedOrdinaryLlvm, AuthorizedOrdinaryBuilderPeer, ReplaySource, SqliteSourceState},
};
use wosy_daemon::{BaseCstAdmissionLimits, BuildSessionEnd, SourceStorageWorker, SourceStore};

#[test]
fn only_a_valid_local_fixture_plan_reaches_the_single_finalizer() {
    let scratch = snapshot_test_path("executable-plan-finalizer").with_extension("");
    fs::create_dir(&scratch).unwrap();
    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let scratch = Scratch(scratch);
    let root = scratch.0.join("project");
    fs::create_dir(&root).unwrap();
    fs::write(root.join("main.w"), "%%start\ni32 answer = 42;\n%%end\n").unwrap();
    // Sentinel builder checks that the sole production finalizer passes the
    // literal arguments and exactly four materialized inputs, once.
    fs::write(root.join("builder.sh"), r#"
set -eu
test "$#" = 5
test "$1" = selected
test -s "$2"
test -s "$4"
test -s "$5"
printf 'invoked\n' >> builder.invocations
if [ -e fail-generation ]; then
    printf 'partial' > "$3/main"
    exit 72
fi
printf 'fixture artifact' > "$3/main"
"#).unwrap();
    fs::write(root.join("wosy.toml"), r#"
[package]
name = "app"
default_target = "app"
[comments]
categories = []
[builders.fixture]
command = ["/bin/sh", "builder.sh"]
args = ["selected"]
toolchain_identity = "sentinel fixture"
[runners.fixture]
command = ["/bin/false"]
[targets.app]
root = "main.w"
[targets.app.artifacts.main]
artifact = "Main"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "native"
builder = "fixture"
run_runner = "fixture"
[targets.app.profiles.dev]
main_artifact = "main"
"#).unwrap();
    let output = root.join(".wosy/artifacts/app/dev/main");
    let correct = AuthorizedOrdinaryBuilderPeer::from_open_executable(fs::File::open("/proc/self/exe").unwrap()).unwrap();
    let wrong = AuthorizedOrdinaryBuilderPeer::from_open_executable(fs::File::open(root.join("builder.sh")).unwrap()).unwrap();

    let limits = BaseCstAdmissionLimits {
        records: 1_000, record_bytes: 1 << 20, graph_edges: 1_000, expanded_record_bytes: 1 << 20,
        cst_occurrences: 1_000, cst_depth: 128, authored_bytes: 1 << 20,
    };
    let ttl = Duration::from_secs(30);
    tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap().block_on(async {
        let store = Arc::new(SourceStore::open(&scratch.0.join("store"), 8 << 20).unwrap());
        let one = NonZeroUsize::new(1).unwrap();
        let worker = SourceStorageWorker::new(Arc::clone(&store), tokio::runtime::Handle::current(), one, one, one).unwrap();
        let mut client = SqliteSourceState::open(&root, ClientSourceLimits { nodes: 1_000, encoded_bytes: 1 << 20 }).unwrap();
        let base = client.stage("app").unwrap();
        let pending = client.replay("app", ReplaySource::Pending).unwrap().unwrap();
        store.publish(base.root, &pending.source.delta).await.unwrap();
        assert!(client.acknowledge("app", base.pending.unwrap()).unwrap());
        let selected = client.acknowledged_build_source("app").unwrap().unwrap();

        for (expected, valid) in [(&wrong, false), (&correct, true)] {
            // Both stream ends and the actual daemon worker belong to this
            // fixture. The digest check is not transport authentication.
            let (ours, theirs) = tokio::io::duplex(512);
            let mut ours = Some(ours);
            let client_plan = client.live_executable_builder_inputs("app", "dev", ttl, 1 << 20, 1 << 20, expected,
                output.clone(), |capture| {
                    assert_eq!(capture, selected);
                    std::future::ready(Ok(ours.take().expect("opens once")))
                });
            let (plan, end) = tokio::join!(client_plan,
                worker.serve_known_executable_builder_input_session(theirs, selected.clone(), limits, 1 << 20, ttl));
            assert_eq!(end.unwrap(), BuildSessionEnd::Disconnected);
            assert!(!output.exists() && !root.join("builder.invocations").exists());
            if !valid {
                assert!(plan.err().unwrap().to_string().contains("different compiler image"));
                continue;
            }
            let AcknowledgedOrdinaryLlvm::Partition(plan) = plan.unwrap() else { panic!("expected live fixture plan"); };
            assert_eq!(plan.source().selection(), &selected);
            assert_eq!(plan.project(), root);
            assert_eq!(plan.paths().output, output);
            let inputs = plan.inputs();
            assert_eq!(inputs.manifest.executable, output.join("main"));
            assert_eq!(inputs.manifest.identity.artifact_identity, "app:dev:Main");
            assert_eq!(inputs.builder.command, ["/bin/sh", "builder.sh"]);
            assert_eq!(inputs.builder.args, ["selected"]);
            let digest = plan.executable_partition_digest().expect("V3 comparison digest");
            assert_eq!(digest.hex(), inputs.manifest.identity.llvm_input_identity);
            assert_eq!(blake3::hash(plan.partition().as_bytes()).to_hex().as_str(), digest.hex());
            let paths = BuilderInputPaths::new(output.clone());
            fs::create_dir_all(&paths.output).unwrap();
            fs::write(&paths.partition, plan.partition()).unwrap();
            fs::write(&paths.runtime, plan.runtime()).unwrap();
            finalize_ordinary_build(&root, paths, PendingBuilderInputs {
                manifest: inputs.manifest.clone(), builder: inputs.builder.clone(),
            }).unwrap();
            assert_eq!(fs::read(root.join("builder.invocations")).unwrap(), b"invoked\n");
            assert_eq!(fs::read(output.join("main")).unwrap(), b"fixture artifact");
            assert_eq!(load_artifact_manifest(&output.join("artifact-manifest.json")).unwrap(), inputs.manifest);
            assert!(!output.join("artifact-manifest.pending.json").exists());

            let generations = output.join("incremental");
            fs::DirBuilder::new().mode(0o700).create(&generations).unwrap();
            let stage = || wosy_project::StagedArtifactGeneration::create(&generations).unwrap();
            let pending = |stage: &wosy_project::StagedArtifactGeneration| {
                let mut manifest = inputs.manifest.clone();
                manifest.executable = stage.output_dir().join("main");
                PendingBuilderInputs { manifest, builder: inputs.builder.clone() }
            };
            let verified = plan.verified_executable_partition().unwrap();
            let run = |source: Option<wosy_cli::source_state::AcknowledgedSourceGeneration>, stage: wosy_project::StagedArtifactGeneration| {
                let inputs = pending(&stage);
                let authority = source.as_ref().map(|_| &verified);
                ExecutedOrdinaryGeneration::execute(&root, stage, inputs, Some(plan.partition().as_bytes()), "dev", source, authority)
            };
            let selected_generation = plan.source().clone();
            let candidate = stage();
            let mismatched = pending(&candidate);
            assert!(ExecutedOrdinaryGeneration::execute(&root, candidate, mismatched, Some(b"wrong partition"), "dev",
                Some(selected_generation.clone()), Some(&verified)).err().unwrap().contains("LLVM identity"));
            // A caller can make its mutable manifest and supplied LLVM
            // agree with each other, but cannot reissue the compiler proof.
            let modified = stage();
            let mut unproven = pending(&modified);
            unproven.manifest.identity.llvm_input_identity = blake3::hash(b"wrong partition").to_hex().to_string();
            assert!(ExecutedOrdinaryGeneration::execute(&root, modified, unproven, Some(b"wrong partition"), "dev",
                Some(selected_generation.clone()), Some(&verified)).err().unwrap().contains("verified compiler projection"));
            assert_eq!(fs::read(root.join("builder.invocations")).unwrap(), b"invoked\n");
            let first = run(Some(selected_generation.clone()), stage()).unwrap();
            let first = client.publish_ordinary_build_generation("dev", first, ttl, 1 << 20).unwrap().unwrap();
            let reader = wosy_project::SelectedArtifactGeneration::open(&generations).unwrap().unwrap();
            assert_eq!(reader.manifest_path(), first);
            let retained_binary = reader.manifest().executable.clone();

            let replaced = stage();
            let replaced_path = replaced.output_dir().join("main");
            let completed = run(Some(selected_generation.clone()), replaced).unwrap();
            let incoming = root.join("replacement");
            fs::write(&incoming, b"fixture artifact").unwrap();
            fs::rename(incoming, replaced_path).unwrap();
            assert!(client.publish_ordinary_build_generation("dev", completed, ttl, 1 << 20)
                .err().unwrap().to_string().contains("output changed"));
            assert_eq!(wosy_project::SelectedArtifactGeneration::open(&generations).unwrap().unwrap().manifest_path(), first);

            let replaced_inputs = stage();
            let runtime_path = replaced_inputs.output_dir().join("runtime.ll");
            let completed = run(Some(selected_generation.clone()), replaced_inputs).unwrap();
            let incoming = root.join("same-runtime-replacement");
            fs::write(&incoming, fs::read(&runtime_path).unwrap()).unwrap();
            fs::rename(incoming, runtime_path).unwrap();
            assert!(client.publish_ordinary_build_generation("dev", completed, ttl, 1 << 20)
                .err().unwrap().to_string().contains("staged builder input runtime.ll changed"));
            assert_eq!(wosy_project::SelectedArtifactGeneration::open(&generations).unwrap().unwrap().manifest_path(), first);

            fs::write(root.join("fail-generation"), "").unwrap();
            assert!(run(Some(selected_generation.clone()), stage()).err().unwrap().contains("72"));
            fs::remove_file(root.join("fail-generation")).unwrap();
            let stale = run(Some(selected_generation.clone()), stage()).unwrap();
            for contents in ["%%start\ni32 answer = 43;\n%%end\n", "%%start\ni32 answer = 42;\n%%end\n"] {
                fs::write(root.join("main.w"), contents).unwrap();
                let cut = client.stage("app").unwrap();
                let pending = client.replay("app", ReplaySource::Pending).unwrap().unwrap();
                store.publish(cut.root, &pending.source.delta).await.unwrap();
                assert!(client.acknowledge("app", cut.pending.unwrap()).unwrap());
            }
            let again = client.capture_acknowledged_source("app").unwrap().unwrap();
            assert_eq!(again.selection(), selected_generation.selection());
            assert_ne!(again.generation(), selected_generation.generation());
            assert!(client.publish_ordinary_build_generation("dev", stale, ttl, 1 << 20).unwrap().is_none());
            assert_eq!(wosy_project::SelectedArtifactGeneration::open(&generations).unwrap().unwrap().manifest_path(), first);
            assert_eq!(fs::read(&retained_binary).unwrap(), b"fixture artifact");

            let stale_fallback = run(None, stage()).unwrap();
            fs::write(root.join("main.w"), "%%start\ni32 answer = 43;\n%%end\n").unwrap();
            assert!(stale_fallback.publish_without_selection(|manifest|
                ordinary_incremental::validate_current_generation(&root, "app", "dev", manifest))
                .err().unwrap().contains("stale"));
            assert_eq!(wosy_project::SelectedArtifactGeneration::open(&generations).unwrap().unwrap().manifest_path(), first);
            fs::write(root.join("main.w"), "%%start\ni32 answer = 42;\n%%end\n").unwrap();

            let selected_cannot_fallback = run(Some(selected_generation.clone()), stage()).unwrap();
            assert!(selected_cannot_fallback.publish_without_selection(|_| panic!("not a fallback")).is_err());
            let fallback = run(None, stage()).unwrap();
            let published = fallback.publish_without_selection(|manifest|
                ordinary_incremental::validate_current_generation(&root, "app", "dev", manifest)).unwrap();
            assert_ne!(published, first);
            assert_eq!(fs::read(retained_binary).unwrap(), b"fixture artifact");
            assert_eq!(fs::read(root.join("builder.invocations")).unwrap(), b"invoked\n".repeat(9));
        }
        drop(worker);
        Arc::try_unwrap(store).ok().unwrap().close().await.unwrap();
    });
}
