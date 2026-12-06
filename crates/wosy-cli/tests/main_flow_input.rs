use std::{
    fs, num::NonZeroUsize, path::{Path, PathBuf},
    sync::{Arc, atomic::{AtomicUsize, Ordering}}, time::{Duration, SystemTime, UNIX_EPOCH},
};
use tokio::time::Instant;
use wosy_cli::{
    source_recovery::ClientSourceLimits,
    source_state::{ReplaySource, SelectedMainFlowCheck, SelectedMainFlowInput, SelectedMainFlowPreparation, SqliteSourceState},
};
use wosy_daemon::{
    EmbeddedMainFlowChecker, MainFlowCheckCompletion, MainFlowCheckCoordinator, MainFlowCheckOrigin,
    MainFlowEvaluation, MainFlowInputPreparation, MainFlowInputRefusal, MainFlowSemanticEpoch,
    MainFlowSourceInput, SourceStorageWorker, SourceStore,
};
use wosy_protocol::NodeId;
type CheckError = Box<dyn std::error::Error + Send + Sync>;

const INPUT: &str = "%%start\n# WHY: café ☕\ncore.require(true, { .stdout = \"\"; .stderr = \"\"; .code = 0; .files = []; });\ncore.require(false, { .stdout = \"first\"; .stderr = \"\"; .code = 19; .files = []; });\n%%end\n";
const MANIFEST: &str = r#"
[package]
name = "app"
default_target = "app"
[comments]
categories = ["WHY"]
[builders.nominal]
command = ["fixture-must-not-build"]
toolchain_identity = "source-only fixture"
[runners.nominal]
command = ["fixture-must-not-run"]
[targets.app]
root = "main.w"
[targets.app.artifacts.main]
artifact = "Main"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "native"
builder = "nominal"
run_runner = "nominal"
[targets.app.artifacts.main.profiles.wasm]
backend = "llvm"
output = "wasm-wasip1"
builder = "nominal"
run_runner = "nominal"
[targets.app.profiles.dev]
main_artifact = "main"
[targets.app.profiles.wasm]
main_artifact = "main"
"#;

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}
fn project() -> Scratch {
    let stamp = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let path = std::env::temp_dir().join(format!("wosy-main-flow-input-{}-{stamp}", std::process::id()));
    fs::create_dir(&path).unwrap();
    fs::write(path.join("main.w"), INPUT).unwrap();
    fs::write(path.join("wosy.toml"), MANIFEST).unwrap();
    Scratch(path)
}
fn client(path: &Path) -> SqliteSourceState {
    SqliteSourceState::open(path, ClientSourceLimits { nodes: 25_000, encoded_bytes: 16 << 20 }).unwrap()
}
async fn select(client: &mut SqliteSourceState, store: &SourceStore) {
    let stage = client.stage("app").unwrap();
    let replay = client.replay("app", ReplaySource::Pending).unwrap().unwrap();
    store.publish(stage.root, &replay.source.delta).await.unwrap();
    assert!(client.acknowledge("app", stage.pending.unwrap()).unwrap());
}
fn deadline() -> Instant { Instant::now() + Duration::from_secs(5) }
fn prepare(client: &mut SqliteSourceState, store: &SourceStore, profile: &str, prior: Option<&SelectedMainFlowInput>)
    -> SelectedMainFlowPreparation
{
    client.prepare_selected_main_flow_source(store, "app", profile, deadline(), 1 << 20, prior).unwrap()
}
fn ready(result: SelectedMainFlowPreparation) -> SelectedMainFlowInput {
    let SelectedMainFlowPreparation::Ready(input) = result else { panic!("expected an exact authored input"); };
    input
}

#[test]
fn source_handoff_binds_exact_authored_project_profile_and_delivery_generation() {
    let scratch = project();
    let root = &scratch.0;
    let mut client = client(root);
    let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
    rt.block_on(async {
        let store = SourceStore::open(&root.join("store"), 8 << 20).unwrap();
        assert!(matches!(prepare(&mut client, &store, "dev", None), SelectedMainFlowPreparation::NotAcknowledged));
        select(&mut client, &store).await;

        let native = ready(prepare(&mut client, &store, "dev", None));
        let warm = ready(prepare(&mut client, &store, "dev", Some(&native)));
        let wasm = ready(prepare(&mut client, &store, "wasm", Some(&native)));
        let wasm_warm = ready(prepare(&mut client, &store, "wasm", Some(&wasm)));
        assert!(!native.reused_input && warm.reused_input && !wasm.reused_input && wasm_warm.reused_input);
        assert_eq!(native.input().text(), INPUT);
        assert_eq!(native.input().categories(), &["WHY"]);
        assert_eq!(native.input().layout().pointer_size, 8);
        assert_eq!(wasm.input().layout().pointer_size, 4);
        assert_eq!(native.input().source(), wasm.input().source());
        assert_eq!(native.input().shape(), wasm.input().shape());
        assert_eq!(native.input().identity(), warm.input().identity());
        assert_ne!(native.input().identity(), wasm.input().identity());
        assert!(matches!(prepare(&mut client, &store, "missing", Some(&native)), SelectedMainFlowPreparation::ProfileNotSelected));

        let mut wrong = native.source().selection().clone();
        wrong.project.push_str("-other");
        assert!(matches!(store.prepare_common_main_flow_source(&wrong, "dev", None).unwrap(),
            MainFlowInputPreparation::Refused(MainFlowInputRefusal::SourceUnavailable)));
        let empty_store = SourceStore::open(&root.join("empty-store"), 8 << 20).unwrap();
        assert!(matches!(prepare(&mut client, &empty_store, "dev", Some(&native)),
            SelectedMainFlowPreparation::Refused(MainFlowInputRefusal::SourceUnavailable)));
        empty_store.close().await.unwrap();

        // Exact preparation, not proof timings. Warm compares only against an
        // identical retained input and still undergoes live source checks.
        let mut native_samples = vec![];
        let mut wasm_samples = vec![];
        for (profile, prior, samples) in [("dev", &native, &mut native_samples), ("wasm", &wasm, &mut wasm_samples)] {
            for _ in 0..7 {
                let cold = ready(prepare(&mut client, &store, profile, None));
                let warm = ready(prepare(&mut client, &store, profile, Some(prior)));
                assert!(warm.reused_input);
                samples.push((cold.daemon_input_elapsed.as_micros(), warm.daemon_input_elapsed.as_micros()));
            }
        }
        eprintln!("daemon source-input cold/warm µs: Native64={native_samples:?} Wasm32={wasm_samples:?}");

        let file = root.join("main.w");
        // Same grammar, edited byte at the exact require condition.
        let edited = INPUT.replace("require(false", "require(true ");
        fs::write(&file, &edited).unwrap();
        assert!(!native.is_current_live(&mut client, deadline(), 1 << 20).unwrap());
        assert!(matches!(prepare(&mut client, &store, "dev", Some(&native)), SelectedMainFlowPreparation::WorkspaceChanged));
        select(&mut client, &store).await;
        let different = ready(prepare(&mut client, &store, "dev", Some(&native)));
        assert!(!different.reused_input);
        assert_ne!(different.input().identity(), native.input().identity());
        assert_eq!(different.input().text(), edited);

        fs::write(&file, INPUT).unwrap();
        select(&mut client, &store).await;
        let restored = ready(prepare(&mut client, &store, "dev", Some(&native)));
        assert!(restored.reused_input);
        assert_eq!(restored.input().identity(), native.input().identity());
        assert_eq!(restored.source().selection().root, native.source().selection().root);
        assert_ne!(restored.source().generation(), native.source().generation());
        assert!(!native.is_current_live(&mut client, deadline(), 1 << 20).unwrap());
        assert!(restored.is_current_live(&mut client, deadline(), 1 << 20).unwrap());

        // Both are ordinary source inputs; neither can become a proof-free
        // root-only handoff through silently dropping a grammar role.
        fs::write(&file, "%%start\ni32 value = comptime fixture { i32 seed = 7; seed ^ 9 };\n%%end\n").unwrap();
        select(&mut client, &store).await;
        assert!(matches!(prepare(&mut client, &store, "dev", Some(&native)),
            SelectedMainFlowPreparation::Refused(MainFlowInputRefusal::OutsideCommonScope)));
        fs::write(root.join("library.w"), "%%start\ni32 value = 7;\n%%end\n").unwrap();
        fs::write(&file, "%%start\nlib = namespace app \"library.w\";\n%%end\n").unwrap();
        select(&mut client, &store).await;
        assert!(matches!(prepare(&mut client, &store, "dev", None),
            SelectedMainFlowPreparation::Refused(MainFlowInputRefusal::OutsideCommonScope)));
        assert!(!root.join(".wosy/artifacts").exists());
        store.close().await.unwrap();
    });
}

fn epoch(seed: u8) -> MainFlowSemanticEpoch {
    MainFlowSemanticEpoch { checker_image: NodeId([1; 32]), semantic_policy: NodeId([seed; 32]), result_schema: NodeId([5; 32]) }
}
fn storage(store: &Arc<SourceStore>) -> Arc<SourceStorageWorker> {
    let n = NonZeroUsize::new(4).unwrap();
    Arc::new(SourceStorageWorker::new(Arc::clone(store), tokio::runtime::Handle::current(), n, n, n).unwrap())
}

/// This is a scheduling control, not a substitute for the independent
/// semantic evaluator exercised by the ignored exact-source gate below.
struct SchedulerControl {
    calls: Arc<AtomicUsize>,
    current_epoch: Arc<AtomicUsize>,
    first_is_partial: bool,
    retire_during_evaluation: bool,
    edit: Option<PathBuf>,
}
#[derive(Debug, Eq, PartialEq)]
struct ControlReport {
    diagnostics: Vec<&'static str>,
    witness: Vec<(i64, i64)>,
}
impl EmbeddedMainFlowChecker for SchedulerControl {
    type Report = ControlReport;
    fn semantic_epoch(&self) -> MainFlowSemanticEpoch { epoch(self.current_epoch.load(Ordering::SeqCst) as u8) }
    fn evaluate_with_receipt(
        &self, input: &MainFlowSourceInput, previous: Option<&Self::Report>,
        _: &[Option<Vec<u8>>],
    ) -> Result<(MainFlowEvaluation<ControlReport>, bool, Vec<usize>), CheckError> {
        let result = self.evaluate(input, previous)?;
        let used = previous.is_some() && matches!(&result, MainFlowEvaluation::Complete(_));
        Ok((result, used, Vec::new()))
    }
    fn evaluate(
        &self, _input: &MainFlowSourceInput, previous: Option<&ControlReport>,
    ) -> Result<MainFlowEvaluation<ControlReport>, CheckError> {
        let n = self.calls.fetch_add(1, Ordering::SeqCst);
        if self.retire_during_evaluation { self.current_epoch.fetch_add(1, Ordering::SeqCst); }
        if let Some(path) = &self.edit { fs::write(path, INPUT.replace("require(false", "require(true "))?; }
        let first = ControlReport { diagnostics: vec!["first"], witness: vec![(3, 3)] };
        Ok(match (self.first_is_partial, n) {
            (true, 0) => { assert!(previous.is_none()); MainFlowEvaluation::Partial(first) }
            (true, 1) => { assert_eq!(previous, Some(&first)); MainFlowEvaluation::Unavailable }
            (true, 2) => {
                assert_eq!(previous, Some(&first));
                MainFlowEvaluation::Complete(ControlReport {
                    diagnostics: vec!["first", "second"], witness: vec![(3, 3), (7, 8)],
                })
            }
            _ => MainFlowEvaluation::Complete(first),
        })
    }
}

#[test]
fn typed_dispatch_resumes_partial_queries_under_exact_epoch_and_revalidates_delivery() {
    let scratch = project();
    let root = &scratch.0;
    let mut client = client(root);
    let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
    rt.block_on(async {
        let store = Arc::new(SourceStore::open(&root.join("store"), 8 << 20).unwrap());
        let worker = storage(&store);
        select(&mut client, &store).await;
        let a = ready(prepare(&mut client, &store, "dev", None));
        assert!(matches!(a.check::<SchedulerControl>(&mut client, None, deadline(), 1 << 20).await.unwrap(),
            SelectedMainFlowCheck::Unavailable));

        let calls = Arc::new(AtomicUsize::new(0));
        let initial_epoch = Arc::new(AtomicUsize::new(2));
        let first = Arc::new(MainFlowCheckCoordinator::new(Arc::clone(&worker), SchedulerControl {
            calls: Arc::clone(&calls), current_epoch: Arc::clone(&initial_epoch),
            first_is_partial: true, retire_during_evaluation: false, edit: None,
        }));
        let SelectedMainFlowCheck::Evaluated(partial) = a.check(&mut client, Some(&first), deadline(), 1 << 20).await.unwrap()
            else { panic!("expected partial evidence"); };
        assert_eq!(partial.checked().origin(), MainFlowCheckOrigin::Derived);
        assert_eq!(partial.checked().completion(), MainFlowCheckCompletion::Partial);
        assert_eq!(partial.checked().report().diagnostics, ["first"]);
        assert!(matches!(a.check(&mut client, Some(&first), deadline(), 1 << 20).await.unwrap(),
            SelectedMainFlowCheck::Unavailable));
        let SelectedMainFlowCheck::Evaluated(complete) = a.check(&mut client, Some(&first), deadline(), 1 << 20).await.unwrap()
            else { panic!("expected resumed terminal record"); };
        assert_eq!(complete.checked().origin(), MainFlowCheckOrigin::Resumed);
        assert_eq!(complete.checked().completion(), MainFlowCheckCompletion::Complete);
        assert_eq!(complete.checked().report().diagnostics, ["first", "second"]);
        assert_eq!(complete.checked().report().witness, [(3, 3), (7, 8)]);
        let SelectedMainFlowCheck::Evaluated(warm) = a.check(&mut client, Some(&first), deadline(), 1 << 20).await.unwrap()
            else { panic!("expected warm unchanged record"); };
        assert_eq!(warm.checked().origin(), MainFlowCheckOrigin::Reused);
        assert!(std::ptr::eq(warm.checked().report(), complete.checked().report()));
        assert_eq!(calls.load(Ordering::SeqCst), 3);
        initial_epoch.store(3, Ordering::SeqCst);
        assert!(matches!(a.check(&mut client, Some(&first), deadline(), 1 << 20).await.unwrap(),
            SelectedMainFlowCheck::Unavailable));
        assert_eq!(calls.load(Ordering::SeqCst), 3);
        initial_epoch.store(2, Ordering::SeqCst);
        assert!(matches!(a.check(&mut client, Some(&first), deadline(), 1 << 20).await.unwrap(),
            SelectedMainFlowCheck::Unavailable));

        let epoch_calls = Arc::new(AtomicUsize::new(0));
        let next = Arc::new(MainFlowCheckCoordinator::new(Arc::clone(&worker), SchedulerControl {
            calls: Arc::clone(&epoch_calls), current_epoch: Arc::new(AtomicUsize::new(3)),
            first_is_partial: false, retire_during_evaluation: false, edit: None,
        }));
        let SelectedMainFlowCheck::Evaluated(new_epoch) = a.check(&mut client, Some(&next), deadline(), 1 << 20).await.unwrap()
            else { panic!("expected new semantic epoch to derive"); };
        assert_eq!(new_epoch.checked().origin(), MainFlowCheckOrigin::Derived);
        assert_eq!(new_epoch.checked().epoch(), epoch(3));
        assert_eq!(epoch_calls.load(Ordering::SeqCst), 1);
        assert_eq!(new_epoch.source().generation(), a.source().generation());
        let mut other_client = SqliteSourceState::open(root, ClientSourceLimits { nodes: 25_000, encoded_bytes: 16 << 20 }).unwrap();
        let other = ready(prepare(&mut other_client, &store, "wasm", None));
        let parallel = ready(prepare(&mut client, &store, "wasm", None));
        let (left, right) = tokio::join!(
            other.check(&mut other_client, Some(&next), deadline(), 1 << 20),
            parallel.check(&mut client, Some(&next), deadline(), 1 << 20),
        );
        let (SelectedMainFlowCheck::Evaluated(left), SelectedMainFlowCheck::Evaluated(right)) =
            (left.unwrap(), right.unwrap()) else { panic!("expected both equal-root observers"); };
        assert!(matches!((left.checked().origin(), right.checked().origin()),
            (MainFlowCheckOrigin::Derived, MainFlowCheckOrigin::Reused) | (MainFlowCheckOrigin::Reused, MainFlowCheckOrigin::Derived)));
        assert!(std::ptr::eq(left.checked().report(), right.checked().report()));
        assert_eq!(epoch_calls.load(Ordering::SeqCst), 2);


        let missing_root = Arc::new(SourceStore::open(&root.join("another-store"), 8 << 20).unwrap());
        let not_called = Arc::new(AtomicUsize::new(0));
        let foreign = Arc::new(MainFlowCheckCoordinator::new(storage(&missing_root), SchedulerControl {
            calls: Arc::clone(&not_called), current_epoch: Arc::new(AtomicUsize::new(3)),
            first_is_partial: false, retire_during_evaluation: false, edit: None,
        }));
        assert!(matches!(a.check(&mut client, Some(&foreign), deadline(), 1 << 20).await.unwrap(),
            SelectedMainFlowCheck::Refused(MainFlowInputRefusal::SourceUnavailable)));
        assert_eq!(not_called.load(Ordering::SeqCst), 0);
        drop(foreign);
        Arc::try_unwrap(missing_root).ok().unwrap().close().await.unwrap();

        let retirement_calls = Arc::new(AtomicUsize::new(0));
        let retiring = Arc::new(MainFlowCheckCoordinator::new(Arc::clone(&worker), SchedulerControl {
            calls: Arc::clone(&retirement_calls), current_epoch: Arc::new(AtomicUsize::new(3)),
            first_is_partial: false, retire_during_evaluation: true, edit: None,
        }));
        for _ in 0..2 {
            assert!(matches!(a.check(&mut client, Some(&retiring), deadline(), 1 << 20).await.unwrap(),
                SelectedMainFlowCheck::Unavailable));
        }
        assert_eq!(retirement_calls.load(Ordering::SeqCst), 1);
        drop(retiring);

        let changing = Arc::new(MainFlowCheckCoordinator::new(Arc::clone(&worker), SchedulerControl {
            calls: Arc::new(AtomicUsize::new(0)), current_epoch: Arc::new(AtomicUsize::new(2)),
            first_is_partial: false, retire_during_evaluation: false, edit: Some(root.join("main.w")),
        }));
        assert!(matches!(a.check(&mut client, Some(&changing), deadline(), 1 << 20).await.unwrap(),
            SelectedMainFlowCheck::WorkspaceChanged));
        drop(changing);
        drop(first);
        drop(next);
        drop(worker);
        Arc::try_unwrap(store).ok().unwrap().close().await.unwrap();
    });
}

struct ParkComputedReport {
    semantic_revision: Arc<AtomicUsize>,
    evaluations: Arc<AtomicUsize>,
    computed: Arc<tokio::sync::Notify>,
    resume: std::sync::Mutex<std::sync::mpsc::Receiver<()>>,
}

impl EmbeddedMainFlowChecker for ParkComputedReport {
    type Report = ControlReport;
    fn semantic_epoch(&self) -> MainFlowSemanticEpoch {
        epoch(self.semantic_revision.load(Ordering::SeqCst) as u8)
    }

    fn evaluate(&self, input: &MainFlowSourceInput, previous: Option<&ControlReport>)
        -> Result<MainFlowEvaluation<ControlReport>, CheckError>
    {
        assert!(previous.is_none());
        self.evaluations.fetch_add(1, Ordering::SeqCst);
        let report = MainFlowEvaluation::Complete(ControlReport {
            diagnostics: vec!["first", "second"],
            witness: vec![(3, 3), (7, 8)],
        });
        if input.profile() == "dev" {
            // All owned evidence is already computed. Stop this flight
            // until a different key retires the embedding; no evaluation
            // takes place after this barrier.
            self.computed.notify_one();
            self.resume.lock().unwrap().recv()?;
        }
        Ok(report)
    }
}

#[test]
fn retired_epoch_cannot_deliver_a_computed_report_or_a_previously_warm_other_key() {
    use std::{future::{Future, poll_fn}, task::Poll};

    let scratch = project();
    let root = &scratch.0;
    let mut client = client(root);
    let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
    rt.block_on(async {
        let store = Arc::new(SourceStore::open(&root.join("store"), 8 << 20).unwrap());
        select(&mut client, &store).await;
        let owner = ready(prepare(&mut client, &store, "dev", None));
        let selected = owner.source().selection();
        let prepare_direct = |profile| {
            let MainFlowInputPreparation::Ready(input) =
                store.prepare_common_main_flow_source(selected, profile, None).unwrap()
                else { panic!("expected rooted input"); };
            input
        };
        let a = prepare_direct("dev");
        let b = prepare_direct("wasm");
        assert_ne!(a.identity(), b.identity());

        let revision = Arc::new(AtomicUsize::new(2));
        let evaluations = Arc::new(AtomicUsize::new(0));
        let computed = Arc::new(tokio::sync::Notify::new());
        let (resume, wait) = std::sync::mpsc::channel();
        let coordinator = Arc::new(MainFlowCheckCoordinator::new(storage(&store), ParkComputedReport {
            semantic_revision: Arc::clone(&revision), evaluations: Arc::clone(&evaluations),
            computed: Arc::clone(&computed), resume: std::sync::Mutex::new(wait),
        }));
        {
            let rooted = coordinator.check(Arc::clone(&b), deadline().into_std()).await.unwrap();
            let wosy_daemon::MainFlowCheck::Evaluated(rooted) = rooted else { panic!("expected initial different key"); };
            assert_eq!(rooted.origin(), MainFlowCheckOrigin::Derived);
        }

        let first_owner = Arc::clone(&coordinator);
        let first = Arc::clone(&a);
        let active = tokio::spawn(async move { first_owner.check(first, deadline().into_std()).await });
        tokio::time::timeout(Duration::from_secs(5), computed.notified()).await.unwrap();

        let same = coordinator.check(Arc::clone(&a), deadline().into_std());
        tokio::pin!(same);
        poll_fn(|cx| {
            assert!(same.as_mut().poll(cx).is_pending());
            Poll::Ready(())
        }).await;
        assert_eq!(evaluations.load(Ordering::SeqCst), 2);

        revision.store(3, Ordering::SeqCst);
        assert!(matches!(coordinator.check(Arc::clone(&b), deadline().into_std()).await.unwrap(),
            wosy_daemon::MainFlowCheck::Unavailable));
        // Restoring the old label does not restore the retired binding.
        revision.store(2, Ordering::SeqCst);
        resume.send(()).unwrap();
        assert!(matches!(active.await.unwrap().unwrap(), wosy_daemon::MainFlowCheck::Unavailable));
        assert!(matches!(same.await.unwrap(), wosy_daemon::MainFlowCheck::Unavailable));
        for input in [a, b] {
            assert!(matches!(coordinator.check(input, deadline().into_std()).await.unwrap(),
                wosy_daemon::MainFlowCheck::Unavailable));
        }
        assert_eq!(evaluations.load(Ordering::SeqCst), 2);
    });
}

#[cfg(unix)]
mod typed_consumer_conformance {
    use super::*;
    use serde_json::{json, Value};
    use std::{io::Write, process::{Command, Stdio}};

    fn test_input(owner: &SelectedMainFlowInput) -> Value {
        let provenance = owner.source();
        let input = owner.input();
        request_for(input, json!({ "root": provenance.selection().root.hex(),
            "source_epoch": provenance.generation(), "prepared": input.identity().hex(), "profile": input.profile() }))
    }

    fn request_for(input: &MainFlowSourceInput, request: Value) -> Value {
        json!({
            "request": request, "source": input.source(), "text": input.text(), "categories": input.categories(),
            "shape": input.shape().hex(), "profile": input.profile(), "width": input.layout().pointer_size,
            "alignment": input.layout().pointer_alignment,
        })
    }

    // This is a private fixture, not production checker discovery, wire
    // authority, or reusable outputs. The caller supplies the exact built
    // test binary; no inherited standard input or shell interprets requests.
    fn observed_probe(probe: Option<&Path>, project: &Path, request: &Value) -> Option<Value> {
        let probe = probe?;
        assert!(probe.is_absolute() && probe.is_file());
        let mut child = Command::new(probe).arg("--readiness").current_dir(project)
            .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        let mut stdin = child.stdin.take().unwrap();
        stdin.write_all(&serde_json::to_vec(request).unwrap()).unwrap();
        drop(stdin);
        let result = child.wait_with_output().unwrap();
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        assert!(result.stderr.is_empty());
        let report: Value = serde_json::from_slice(&result.stdout).unwrap();
        assert_eq!(report["request"], request["request"]);
        Some(report)
    }

    fn current_body<'a>(owner: &SelectedMainFlowInput, client: &mut SqliteSourceState, report: &'a Value)
        -> Option<&'a Value>
    {
        let expected = test_input(owner);
        if report["request"] != expected["request"] || !owner.is_current_live(client, deadline(), 1 << 20).unwrap() {
            return None;
        }
        let body = &report["body"];
        if body["state"] != "complete" || !body["active"].is_boolean() { return None; }
        let text = owner.input().text();
        let range = |value: &Value| serde_json::from_value::<wosy_syntax::ByteSpan>(value.clone())
            .ok().is_some_and(|span| text.get(span.start as usize..span.end as usize).is_some());
        for d in body["directives"].as_array()? {
            if d["source"] != expected["source"] || !range(&d["directive"]) || !range(&d["condition"])
                || !d["output_spans"].as_array().is_some_and(|spans| spans.len() == 4 && spans.iter().all(range)) {
                return None;
            }
            if d["files"].as_array()?.iter().any(|f| !range(&f["path_span"]) || !range(&f["text_span"])) {
                return None;
            }
            let axes = d["witness"]["axes"].as_array()?.len();
            if d["witness"]["rows"].as_array()?.iter().any(|row|
                !row["intervals"].as_array().is_some_and(|cols| cols.len() == axes)) {
                return None;
            }
        }
        Some(body)
    }

    struct FixtureChecker {
        binary: PathBuf,
        project: PathBuf,
        calls: Arc<AtomicUsize>,
        epoch: MainFlowSemanticEpoch,
    }

    impl EmbeddedMainFlowChecker for FixtureChecker {
        type Report = Value;
        fn semantic_epoch(&self) -> MainFlowSemanticEpoch { self.epoch }

        fn evaluate(
            &self, input: &MainFlowSourceInput, previous: Option<&Value>,
        ) -> Result<MainFlowEvaluation<Value>, CheckError> {
            assert!(previous.is_none(), "this fixture always returns a terminal response");
            self.calls.fetch_add(1, Ordering::SeqCst);
            let request = request_for(input, json!({
                "root": input.selection().root.hex(), "prepared": input.identity().hex(),
                "profile": input.profile(),
            }));
            let report = observed_probe(Some(&self.binary), &self.project, &request).unwrap();
            let body = report["body"].clone();
            Ok(match body["state"].as_str() {
                Some("complete" | "invalid") => MainFlowEvaluation::Complete(body),
                Some("unmatched_input" | "unsupported" | "unrepresented") => MainFlowEvaluation::Unavailable,
                _ => return Err("invalid independent Check fixture response".into()),
            })
        }
    }

    async fn checked(
        owner: &SelectedMainFlowInput, client: &mut SqliteSourceState, coordinator: &Arc<MainFlowCheckCoordinator<FixtureChecker>>,
    ) -> wosy_cli::source_state::CurrentMainFlowCheck<Value> {
        let SelectedMainFlowCheck::Evaluated(result) = owner.check(client, Some(coordinator), deadline(), 1 << 20).await.unwrap()
            else { panic!("selected source did not produce an independent checker result"); };
        assert_eq!(result.source().generation(), owner.source().generation());
        assert_eq!(result.checked().root(), owner.source().selection().root);
        assert_eq!(result.checked().input(), owner.input().identity());
        assert_eq!(result.checked().completion(), MainFlowCheckCompletion::Complete);
        result
    }

    fn authored_slice<'a>(source: &'a str, value: &Value) -> &'a str {
        let span: wosy_syntax::ByteSpan = serde_json::from_value(value.clone()).unwrap();
        source.get(span.start as usize..span.end as usize).expect("exact UTF-8 authored boundaries")
    }

    #[test]
    #[ignore = "needs the exact independent Dev3 fixture specified by WOSY_DEV3_MAIN_FLOW_TEST_PROBE"]
    fn comment_edit_rederives_exact_utf8_check_locations_and_rejects_old_delivery() {
        let binary = PathBuf::from(std::env::var_os("WOSY_DEV3_MAIN_FLOW_TEST_PROBE").unwrap());
        let scratch = project();
        let root = &scratch.0;
        let mut client = client(root);
        let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
        rt.block_on(async {
            let store = Arc::new(SourceStore::open(&root.join("store"), 8 << 20).unwrap());
            let file = root.join("main.w");
            let original = INPUT.replace(".code = 19; .files = []",
                ".code = 19; .files = [{ .path = \"effect.txt\"; .text = \"saída\"; }]");
            let prefix = "# WHY: posição ☕\n";
            let edited = original.replace("core.require(false", &format!("{prefix}core.require(false"));
            assert!(prefix.len() > prefix.chars().count());
            let calls = Arc::new(AtomicUsize::new(0));
            let coordinator = |calls| Arc::new(MainFlowCheckCoordinator::new(storage(&store), FixtureChecker {
                binary: binary.clone(), project: root.clone(), calls,
                epoch: MainFlowSemanticEpoch {
                    checker_image: NodeId(*blake3::hash(&fs::read(&binary).unwrap()).as_bytes()),
                    semantic_policy: NodeId(*blake3::hash(b"fixture MainFlowOnly typed producer v1").as_bytes()),
                    result_schema: NodeId(*blake3::hash(b"fixture ordered proof evidence v1").as_bytes()),
                },
            }));
            let incremental = coordinator(Arc::clone(&calls));
            let fresh_calls = Arc::new(AtomicUsize::new(0));
            let fresh = coordinator(Arc::clone(&fresh_calls));
            fs::write(&file, &original).unwrap();
            select(&mut client, &store).await;
            for profile in ["dev", "wasm"] {
                // The previous iteration already restored and acknowledged
                // A. A profile change is not a new source upload.
                let acknowledged = client.capture_acknowledged_source("app").unwrap().unwrap();
                let unchanged = client.stage("app").unwrap();
                assert_eq!(unchanged.root, acknowledged.selection().root);
                assert!(unchanged.pending.is_none());
                assert_eq!(client.capture_acknowledged_source("app").unwrap().unwrap().generation(),
                    acknowledged.generation());
                let a = ready(prepare(&mut client, &store, profile, None));
                let initial = checked(&a, &mut client, &incremental).await;
                let initial_body = initial.checked().report();
                let initial_reply = json!({ "request": test_input(&a)["request"], "body": initial_body });

                fs::write(&file, &edited).unwrap();
                assert!(current_body(&a, &mut client, &initial_reply).is_none());
                select(&mut client, &store).await;
                let b = ready(prepare(&mut client, &store, profile, Some(&a)));
                assert_ne!(a.input().identity(), b.input().identity());
                let changed = checked(&b, &mut client, &incremental).await;
                assert_eq!(changed.checked().origin(), MainFlowCheckOrigin::Derived);
                let rebuilt = checked(&b, &mut client, &fresh).await;
                assert_eq!(rebuilt.checked().origin(), MainFlowCheckOrigin::Derived);
                let changed_reply = json!({ "request": test_input(&b)["request"], "body": changed.checked().report() });
                let changed_body = current_body(&b, &mut client, &changed_reply).unwrap();
                assert_eq!(changed_body, rebuilt.checked().report());
                assert_eq!(changed_body["active"], initial_body["active"]);

                let [prior] = initial_body["directives"].as_array().unwrap().as_slice() else { panic!("{initial_body}"); };
                let [current] = changed_body["directives"].as_array().unwrap().as_slice() else { panic!("{changed_body}"); };
                for field in ["operation", "code", "stdout", "stderr", "witness"] {
                    assert_eq!(current[field], prior[field], "{profile}: {field}");
                }
                assert_eq!(current["code"], "19");
                assert_eq!(current["stdout"], json!(b"first"));
                assert_eq!(authored_slice(&edited, &current["condition"]), "false");
                for field in ["directive", "condition"] {
                    assert_eq!(authored_slice(&edited, &current[field]), authored_slice(&original, &prior[field]));
                    assert_eq!(current[field]["start"].as_u64().unwrap(), prior[field]["start"].as_u64().unwrap() + prefix.len() as u64);
                }
                let outputs = current["output_spans"].as_array().unwrap();
                let old_outputs = prior["output_spans"].as_array().unwrap();
                assert_eq!(outputs.len(), 4);
                for (now, before) in outputs.iter().zip(old_outputs) {
                    assert_eq!(authored_slice(&edited, now), authored_slice(&original, before));
                }
                let [intent] = current["files"].as_array().unwrap().as_slice() else { panic!("{current}"); };
                assert_eq!(intent["path"], "effect.txt");
                assert_eq!(intent["text"], json!("saída".as_bytes()));
                assert_eq!(authored_slice(&edited, &intent["path_span"]), "\"effect.txt\"");
                assert_eq!(authored_slice(&edited, &intent["text_span"]), "\"saída\"");

                fs::write(&file, &original).unwrap();
                select(&mut client, &store).await;
                let again = ready(prepare(&mut client, &store, profile, Some(&a)));
                assert_eq!(again.input().identity(), a.input().identity());
                assert_ne!(again.source().generation(), a.source().generation());
                assert!(current_body(&again, &mut client, &initial_reply).is_none());
                assert!(matches!(a.check(&mut client, Some(&incremental), deadline(), 1 << 20).await.unwrap(),
                    SelectedMainFlowCheck::StaleSelection));
                let reuse = checked(&again, &mut client, &incremental).await;
                assert_eq!(reuse.checked().origin(), MainFlowCheckOrigin::Reused);
                assert_eq!(reuse.checked().report(), initial_body);
                assert!(!root.join("effect.txt").exists());
                assert!(!root.join(".wosy/artifacts").exists());
            }
            assert_eq!(calls.load(Ordering::SeqCst), 4);
            assert_eq!(fresh_calls.load(Ordering::SeqCst), 2);
            drop(incremental);
            drop(fresh);
            Arc::try_unwrap(store).ok().unwrap().close().await.unwrap();
        });
    }

    #[test]
    fn unavailable_typed_consumer_supplies_no_result() {
        assert!(observed_probe(None, Path::new("."), &Value::Null).is_none());
    }

    #[test]
    #[ignore = "needs the exact independent Dev3 fixture specified by WOSY_DEV3_MAIN_FLOW_TEST_PROBE"]
    fn live_selected_declarations_match_real_typed_checker_without_publishing_effects() {
        let binary = PathBuf::from(std::env::var_os("WOSY_DEV3_MAIN_FLOW_TEST_PROBE").unwrap());
        let optional_cli = std::env::var_os("WOSY_DEV3_MAIN_FLOW_TEST_CLI").map(PathBuf::from);
        let scratch = project();
        let root = &scratch.0;
        let mut client = client(root);
        let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
        rt.block_on(async {
            let store = Arc::new(SourceStore::open(&root.join("store"), 8 << 20).unwrap());
            let calls = Arc::new(AtomicUsize::new(0));
            let image = NodeId(*blake3::hash(&fs::read(&binary).unwrap()).as_bytes());
            let coordinator = Arc::new(MainFlowCheckCoordinator::new(storage(&store), FixtureChecker {
                binary: binary.clone(), project: root.clone(), calls: Arc::clone(&calls),
                epoch: MainFlowSemanticEpoch {
                    checker_image: image,
                    semantic_policy: NodeId(*blake3::hash(b"fixture MainFlowOnly typed producer v1").as_bytes()),
                    result_schema: NodeId(*blake3::hash(b"fixture ordered proof evidence v1").as_bytes()),
                },
            }));
            select(&mut client, &store).await;
            for profile in ["dev", "wasm"] {
                let owner = ready(prepare(&mut client, &store, profile, None));
                let request = test_input(&owner);
                let cold = checked(&owner, &mut client, &coordinator).await;
                assert_eq!(cold.checked().origin(), MainFlowCheckOrigin::Derived);
                let warm = checked(&owner, &mut client, &coordinator).await;
                assert_eq!(warm.checked().origin(), MainFlowCheckOrigin::Reused);
                assert!(std::ptr::eq(cold.checked().report(), warm.checked().report()));
                let report = json!({ "request": request["request"], "body": cold.checked().report() });
                let body = current_body(&owner, &mut client, &report).unwrap();
                let [failed] = body["directives"].as_array().unwrap().as_slice() else { panic!("{body}"); };
                assert_eq!(failed["source"], request["source"]);
                assert_eq!(failed["operation"], "require");
                assert_eq!(failed["code"], "19");
                assert_eq!(failed["stdout"], json!(b"first"));
                assert_eq!(failed["stderr"], json!([]));
                let span: wosy_syntax::ByteSpan = serde_json::from_value(failed["condition"].clone()).unwrap();
                assert_eq!(&INPUT[span.start as usize..span.end as usize], "false");
                assert!(failed["witness"]["rows"].is_array());
                assert_eq!(failed["files"], json!([]));
                assert!(!root.join("effect.txt").exists());

                if let Some(cli) = &optional_cli {
                    let ordinary = Command::new(cli).args(["check", "app", "--profile", profile, "--main-flow-only"])
                        .current_dir(root).env("NO_COLOR", "1").output().unwrap();
                    assert_eq!(ordinary.status.code(), Some(19));
                    assert_eq!((ordinary.stdout.as_slice(), ordinary.stderr.as_slice()), (b"first".as_slice(), b"".as_slice()));
                }
                for key in ["shape", "source", "width", "alignment", "text"] {
                    let mut rejected = request.clone();
                    match key {
                        "source" => rejected["source"]["revision"] = json!("not the selected revision"),
                        "width" => rejected["width"] = json!(if profile == "dev" { 4 } else { 8 }),
                        "alignment" => rejected["alignment"] = json!(1),
                        "shape" => rejected["shape"] = json!("another semantic shape"),
                        "text" => rejected["text"] = json!(INPUT.replace("café", "cafè")),
                        _ => unreachable!(),
                    }
                    let report = observed_probe(Some(&binary), root, &rejected).unwrap();
                    assert_eq!(report["body"]["state"], "unmatched_input");
                    assert!(current_body(&owner, &mut client, &report).is_none());
                }
                for corruption in ["source", "span", "width"] {
                    let mut invalid = report.clone();
                    match corruption {
                        "source" => invalid["body"]["directives"][0]["source"]["path"] = json!("foreign.w"),
                        "span" => invalid["body"]["directives"][0]["condition"]["end"] = json!(u32::MAX),
                        "width" => invalid["body"]["directives"][0]["witness"]["rows"] = json!([{ "intervals": [null] }]),
                        _ => unreachable!(),
                    }
                    assert!(current_body(&owner, &mut client, &invalid).is_none());
                }
            }

            let a = ready(prepare(&mut client, &store, "dev", None));
            assert_eq!(calls.load(Ordering::SeqCst), 2);
            let original = checked(&a, &mut client, &coordinator).await;
            let zero = json!({ "request": test_input(&a)["request"], "body": original.checked().report() });
            assert!(current_body(&a, &mut client, &zero).is_some());
            let edited = INPUT.replace("require(false", "require(true ");
            let file = root.join("main.w");
            fs::write(&file, edited).unwrap();
            assert!(current_body(&a, &mut client, &zero).is_none());
            assert!(matches!(a.check(&mut client, Some(&coordinator), deadline(), 1 << 20).await.unwrap(),
                SelectedMainFlowCheck::WorkspaceChanged));
            select(&mut client, &store).await;
            assert!(matches!(a.check(&mut client, Some(&coordinator), deadline(), 1 << 20).await.unwrap(),
                SelectedMainFlowCheck::StaleSelection));
            for profile in ["dev", "wasm"] {
                let b = ready(prepare(&mut client, &store, profile, Some(&a)));
                let positive = checked(&b, &mut client, &coordinator).await;
                assert_eq!(positive.checked().origin(), MainFlowCheckOrigin::Derived);
                let positive = json!({ "request": test_input(&b)["request"], "body": positive.checked().report() });
                let result = current_body(&b, &mut client, &positive).unwrap();
                assert_eq!(result["active"], true);
                assert_eq!(result["directives"], json!([]));
                assert!(current_body(&a, &mut client, &positive).is_none());
                if let Some(cli) = &optional_cli {
                    let ordinary = Command::new(cli).args(["check", "app", "--profile", profile, "--main-flow-only"])
                        .current_dir(root).env("NO_COLOR", "1").output().unwrap();
                    assert!(ordinary.status.success() && ordinary.stdout.is_empty() && ordinary.stderr.is_empty());
                }
            }
            fs::write(&file, INPUT).unwrap();
            select(&mut client, &store).await;
            let a2 = ready(prepare(&mut client, &store, "dev", Some(&a)));
            assert_eq!(a.input().identity(), a2.input().identity());
            assert!(a2.reused_input);
            assert!(current_body(&a, &mut client, &zero).is_none());
            assert!(current_body(&a2, &mut client, &zero).is_none());
            let fresh = checked(&a2, &mut client, &coordinator).await;
            assert_ne!(fresh.source().generation(), original.source().generation());
            assert_eq!(fresh.checked().origin(), MainFlowCheckOrigin::Reused);
            assert_eq!(fresh.checked().report(), &zero["body"]);
            assert_eq!(calls.load(Ordering::SeqCst), 4);
            // The result may describe a file, but no receiver reads or writes
            // that destination and the selected state stays the same.
            let with_files = INPUT.replacen("require(true", "require(false", 1).replace(".code = 19; .files = []",
                ".code = 19; .files = [{ .path = \"effect.txt\"; .text = \"saída\"; }]");
            fs::write(&file, &with_files).unwrap();
            select(&mut client, &store).await;
            for profile in ["dev", "wasm"] {
                let owner = ready(prepare(&mut client, &store, profile, None));
                let before = owner.source().generation();
                let observed = checked(&owner, &mut client, &coordinator).await;
                let report = json!({ "request": test_input(&owner)["request"], "body": observed.checked().report() });
                let accepted = current_body(&owner, &mut client, &report).unwrap();
                let [first, failed] = accepted["directives"].as_array().unwrap().as_slice() else { panic!("{accepted}"); };
                assert_eq!(first["code"], "0");
                assert_eq!(failed["code"], "19");
                assert!(first["directive"]["start"].as_u64().unwrap() < failed["directive"]["start"].as_u64().unwrap());
                assert!(failed["witness"]["rows"].is_array());
                let [intent] = failed["files"].as_array().unwrap().as_slice() else { panic!("{failed}"); };
                assert_eq!(intent["path"], "effect.txt");
                assert_eq!(intent["text"], json!("saída".as_bytes()));
                let span: wosy_syntax::ByteSpan = serde_json::from_value(intent["path_span"].clone()).unwrap();
                assert_eq!(&with_files[span.start as usize..span.end as usize], "\"effect.txt\"");
                assert_eq!(client.capture_acknowledged_source("app").unwrap().unwrap().generation(), before);
            }
            assert_eq!(calls.load(Ordering::SeqCst), 6);
            println!("independent CLI comparison in this run={}", optional_cli.is_some());
            assert!(!root.join(".wosy/artifacts").exists());
            assert!(!root.join("effect.txt").exists());
            drop(coordinator);
            Arc::try_unwrap(store).ok().unwrap().close().await.unwrap();
        });
    }
}

mod native_check_boundary {
    use super::*;
    use wosy_compiler::{
        DeferredCheckEffects, DeferredCheckFile, Diagnostic, DiagnosticLabel, DiagnosticLabelKind,
        DiagnosticSeverity, NativeCheckEntry, NativeCheckProgress, NativeCheckReport, NativeMainFlowChecker,
        NativeMainFlowSource, NativeMainFlowVersion,
    };
    use wosy_cli::source_state::LocalNativeMainFlow;
    use wosy_daemon::NativeMainFlowBinding;
    use wosy_syntax::{ByteSpan, SourceSpan};

    #[test]
    fn native_graph_checkpoint_keeps_dependency_owner_and_exact_revision_after_reopen() {
        // Fixture tests the real store and native binding, not the solver.
        struct GraphCodec { stale_dependency: bool }
        impl NativeMainFlowChecker for GraphCodec {
            type Evidence = u64;
            fn version(&self) -> NativeMainFlowVersion {
                NativeMainFlowVersion { image: [51; 32], semantics: [52; 32], evidence_schema: [53; 32] }
            }
            fn accepts_verified_local_graphs(&self) -> bool { true }
            fn exact_checkpoint_codec(&self) -> Option<[u8; 32]> { Some([54; 32]) }
            fn encode_exact_checkpoint(&self, report: &NativeCheckReport<u64>) -> Result<Option<Vec<u8>>, CheckError> {
                let [NativeCheckEntry::Evidence { owned, .. }] = report.ordered() else { panic!("missing evidence"); };
                Ok(Some(owned.to_be_bytes().to_vec()))
            }
            fn decode_exact_checkpoint(&self, source: &NativeMainFlowSource, bytes: &[u8])
                -> Result<Option<NativeCheckReport<u64>>, CheckError> {
                assert_eq!(bytes, source.layout().pointer_size.to_be_bytes());
                let (modules, _) = source.local_graph().expect("verified local graph");
                let mut origin = modules.canonical_modules().nth(1).unwrap().source.clone();
                if self.stale_dependency { origin.revision.push_str("-old"); }
                Ok(Some(NativeCheckReport::from_ordered(vec![NativeCheckEntry::Evidence {
                    origin: SourceSpan::new(origin, ByteSpan::new(0, 1)), owned: source.layout().pointer_size,
                }])))
            }
            fn check(&self, source: &NativeMainFlowSource, previous: Option<&NativeCheckReport<u64>>)
                -> Result<NativeCheckProgress<u64>, CheckError> {
                assert!(!self.stale_dependency, "invalid recovered spans must not reach the provider");
                let (modules, edges) = source.local_graph().expect("verified local graph");
                assert_eq!(edges[0][0].target, 1);
                let dependency = modules.canonical_modules().nth(1).unwrap().source.clone();
                if let Some(previous) = previous {
                    let [NativeCheckEntry::Evidence { origin, owned }] = previous.ordered()
                        else { panic!("missing restored dependency evidence"); };
                    assert_eq!((&origin.source, *owned), (&dependency, source.layout().pointer_size));
                    return Ok(NativeCheckProgress::Complete(NativeCheckReport::from_ordered(Vec::new())));
                }
                Ok(NativeCheckProgress::Partial(NativeCheckReport::from_ordered(vec![NativeCheckEntry::Evidence {
                    origin: SourceSpan::new(dependency, ByteSpan::new(0, 1)), owned: source.layout().pointer_size,
                }])))
            }
        }

        let scratch = project();
        let root = &scratch.0;
        fs::write(root.join("main.w"), "%%start\nlib = namespace app \"library.w\";\ni32 selected = lib.value;\n%%end\n").unwrap();
        fs::write(root.join("library.w"), "%%start\ni32 value = 7;\n%%end\n").unwrap();
        let path = root.join("native-graph-exact-checkpoint");
        tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap().block_on(async {
            async fn run(store: &Arc<SourceStore>, selected: wosy_protocol::BuildSourceSelection, profile: &str,
                stale: bool) -> Result<(MainFlowCheckOrigin, MainFlowCheckCompletion), CheckError> {
                let owner = storage(store).attach_native_main_flow(GraphCodec { stale_dependency: stale });
                let MainFlowInputPreparation::Ready(input) = owner.prepare_input(
                    selected, profile.into(), None, deadline().into()).await?
                    else { panic!("selected graph refused"); };
                let wosy_daemon::MainFlowCheck::Evaluated(result) = owner.check(input, deadline().into()).await?
                    else { panic!("graph evaluation unavailable"); };
                Ok((result.origin(), result.completion()))
            }
            let mut client = client(root);
            let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
            select(&mut client, &store).await;
            let selected = client.acknowledged_build_source("app").unwrap().unwrap();
            assert_eq!(run(&store, selected.clone(), "dev", false).await.unwrap(),
                (MainFlowCheckOrigin::Derived, MainFlowCheckCompletion::Partial));
            Arc::into_inner(store).unwrap().close().await.unwrap();

            let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
            assert!(matches!(run(&store, selected.clone(), "dev", true).await,
                Err(error) if error.to_string().contains("outside its exact authored source")));
            assert_eq!(run(&store, selected.clone(), "wasm", false).await.unwrap(),
                (MainFlowCheckOrigin::Derived, MainFlowCheckCompletion::Partial));
            assert_eq!(run(&store, selected.clone(), "dev", false).await.unwrap(),
                (MainFlowCheckOrigin::Unconsumed, MainFlowCheckCompletion::Complete));
            fs::write(root.join("library.w"), "%%start\ni32 value = 8;\n%%end\n").unwrap();
            select(&mut client, &store).await;
            let replaced = client.acknowledged_build_source("app").unwrap().unwrap();
            assert_ne!(selected.root, replaced.root);
            assert_eq!(run(&store, replaced, "dev", false).await.unwrap(),
                (MainFlowCheckOrigin::Derived, MainFlowCheckCompletion::Partial));
            Arc::into_inner(store).unwrap().close().await.unwrap();
            // The same fixture exercises the native command handoff without
            // installing a test provider in the ordinary executable.
            #[cfg(target_os = "linux")]
            {
                use wosy_cli::embedded_check::{run_native_check_command, run_native_main_flow_all_errors, NativeCheckCommandOutcome};
                use wosy_cli::local_build_daemon::SourceStoreCustody;

                // A held project store rejects another invocation of that
                // project without blocking access to a separate project.
                let reserved = SourceStoreCustody::try_acquire(root).unwrap().unwrap();
                let independent = project();
                for file in ["main.w", "library.w"] {
                    fs::copy(root.join(file), independent.0.join(file)).unwrap();
                }
                let limits = || ClientSourceLimits { nodes: 25_000, encoded_bytes: 16 << 20 };
                let (mut blocked_out, mut blocked_err) = (Vec::new(), Vec::new());
                let (mut free_out, mut free_err) = (Vec::new(), Vec::new());
                let (blocked, available) = tokio::join!(
                    run_native_main_flow_all_errors(
                        Some("app".into()), "dev".into(), root, GraphCodec { stale_dependency: false },
                        limits(), deadline().into(), &mut blocked_out, &mut blocked_err,
                    ),
                    run_native_main_flow_all_errors(
                        Some("app".into()), "dev".into(), &independent.0, GraphCodec { stale_dependency: false },
                        limits(), deadline().into(), &mut free_out, &mut free_err,
                    ),
                );
                assert_eq!(blocked.unwrap_err().to_string(), "Check store is already reserved");
                assert_eq!(available.unwrap(),
                    NativeCheckCommandOutcome::Suspended { origin: MainFlowCheckOrigin::Derived });
                assert!(blocked_out.is_empty() && blocked_err.is_empty() && free_out.is_empty() && free_err.is_empty());
                drop(reserved);
                for profile in ["dev", "wasm"] {
                    for expected in [
                        NativeCheckCommandOutcome::Suspended { origin: MainFlowCheckOrigin::Derived },
                        NativeCheckCommandOutcome::Complete { status: 0, origin: MainFlowCheckOrigin::Unconsumed },
                    ] {
                        let mut out = Vec::new();
                        let mut err = Vec::new();
                        assert_eq!(run_native_check_command(
                            ["wosy", "check", "app", "--profile", profile, "--main-flow-only", "--all-errors"],
                            root, GraphCodec { stale_dependency: false },
                            ClientSourceLimits { nodes: 25_000, encoded_bytes: 16 << 20 },
                            deadline().into(), &mut out, &mut err,
                        ).await.unwrap(), expected);
                        assert!(out.is_empty() && err.is_empty());
                    }
                }
            }
        });
    }

    struct NativeControl {
        calls: Arc<AtomicUsize>,
        bad_span: bool,
    }

    #[derive(Debug, Eq, PartialEq)]
    struct Witness {
        declaration: SourceSpan,
        rows: Vec<(i32, i32)>,
    }

    impl NativeMainFlowChecker for NativeControl {
        type Evidence = Witness;

        fn version(&self) -> NativeMainFlowVersion {
            NativeMainFlowVersion { image: [1; 32], semantics: [2; 32], evidence_schema: [3; 32] }
        }

        fn check(
            &self, source: &NativeMainFlowSource, previous: Option<&NativeCheckReport<Witness>>,
        ) -> Result<NativeCheckProgress<Witness>, CheckError> {
            let n = self.calls.fetch_add(1, Ordering::SeqCst);
            let span_start = source.source_text().find("☕").unwrap() as u32;
            let origin = SourceSpan::new(source.canonical().source.clone(), ByteSpan::new(span_start, span_start + 3));
            assert_eq!(source.source_text(), INPUT);
            assert!(matches!((source.profile(), source.layout().pointer_size), ("dev", 8) | ("wasm", 4)));
            let warning = || NativeCheckEntry::Diagnostic(Diagnostic {
                code: "test-control".into(), severity: DiagnosticSeverity::Warning, message: "owned report".into(),
                labels: vec![DiagnosticLabel { kind: DiagnosticLabelKind::Primary,
                    span: origin.clone(), message: "exact authored range".into() }],
                notes: vec!["keep order".into(), "keep this too".into()],
            });
            let evidence = || NativeCheckEntry::Evidence {
                origin: origin.clone(), owned: Witness { declaration: origin.clone(), rows: vec![(-9, -4), (7, 31)] },
            };
            let effects = || NativeCheckEntry::Effects {
                origin: origin.clone(), deferred: DeferredCheckEffects {
                    stdout: vec![b'a', 0, 0xff], stderr: vec![0x01], code: 19u8.into(),
                    files: vec![DeferredCheckFile {
                        path: "in-process-effect.txt".into(), bytes: vec![0, 0xfe],
                        path_span: Some(origin.clone()),
                        bytes_span: Some(if self.bad_span {
                            if n == 0 {
                                SourceSpan::new(origin.source.clone(), ByteSpan::new(span_start + 1, span_start + 3))
                            } else {
                                let mut foreign = origin.clone();
                                foreign.source.path.push_str(".other");
                                foreign
                            }
                        } else { origin.clone() }),
                    }],
                    stdout_span: Some(origin.clone()), stderr_span: None, code_span: Some(origin.clone()),
                    files_span: Some(origin.clone()),
                },
            };
            if self.bad_span {
                assert!(previous.is_none());
                return Ok(NativeCheckProgress::Complete(NativeCheckReport::from_ordered(vec![warning(), effects()])));
            }
            if source.profile() == "wasm" {
                assert!(previous.is_none(), "another layout cannot inherit this partial witness");
                return Ok(NativeCheckProgress::Unsupported(NativeCheckReport::from_ordered(vec![evidence()])));
            }
            Ok(match n {
                0 => {
                    assert!(previous.is_none());
                    NativeCheckProgress::Partial(NativeCheckReport::from_ordered(vec![warning(), evidence()]))
                }
                1 => {
                    assert_eq!(previous.unwrap().ordered(), &[warning(), evidence()]);
                    NativeCheckProgress::Unsupported(NativeCheckReport::from_ordered(vec![warning()]))
                }
                2 => {
                    assert_eq!(previous.unwrap().ordered(), &[warning(), evidence()]);
                    NativeCheckProgress::Complete(NativeCheckReport::from_ordered(vec![warning(), evidence(), effects()]))
                }
                _ => panic!("the terminal report must not be reevaluated"),
            })
        }
    }

    #[test]
    fn native_exact_codec_restores_owned_state_only_after_root_and_location_validation() {
        struct CodecFixture { codec: Arc<AtomicUsize>, stale_location: bool }
        impl NativeMainFlowChecker for CodecFixture {
            type Evidence = u8;
            fn version(&self) -> NativeMainFlowVersion {
                NativeMainFlowVersion { image: [31; 32], semantics: [32; 32], evidence_schema: [33; 32] }
            }
            fn exact_checkpoint_codec(&self) -> Option<[u8; 32]> {
                Some([self.codec.load(Ordering::SeqCst) as u8; 32])
            }
            fn encode_exact_checkpoint(&self, report: &NativeCheckReport<u8>) -> Result<Option<Vec<u8>>, CheckError> {
                let [NativeCheckEntry::Evidence { owned: 71, .. }] = report.ordered()
                    else { panic!("wrong producer-owned state"); };
                Ok(Some(vec![71]))
            }
            fn decode_exact_checkpoint(&self, source: &NativeMainFlowSource, bytes: &[u8])
                -> Result<Option<NativeCheckReport<u8>>, CheckError> {
                assert_eq!(bytes, [71]);
                let mut origin = source.canonical().source.clone();
                if self.stale_location { origin.revision.push_str("-old"); }
                Ok(Some(NativeCheckReport::from_ordered(vec![NativeCheckEntry::Evidence {
                    origin: SourceSpan::new(origin, ByteSpan::new(0, 1)), owned: 71,
                }])))
            }
            fn check_with_receipt(
                &self, source: &NativeMainFlowSource, prior: Option<&NativeCheckReport<Self::Evidence>>,
            ) -> Result<(NativeCheckProgress<Self::Evidence>, bool), CheckError> {
                Ok((self.check(source, prior)?, prior.is_some()))
            }
            fn check(&self, source: &NativeMainFlowSource, previous: Option<&NativeCheckReport<u8>>)
                -> Result<NativeCheckProgress<u8>, CheckError> {
                assert!(!self.stale_location, "a stale restored span must never reach the checker");
                if let Some(previous) = previous {
                    assert!(matches!(previous.ordered(), [NativeCheckEntry::Evidence { owned: 71, .. }]));
                    return Ok(NativeCheckProgress::Complete(NativeCheckReport::from_ordered(Vec::new())));
                }
                Ok(NativeCheckProgress::Partial(NativeCheckReport::from_ordered(vec![NativeCheckEntry::Evidence {
                    origin: SourceSpan::new(source.canonical().source.clone(), ByteSpan::new(0, 1)), owned: 71,
                }])))
            }
        }

        let workspace = project();
        let path = workspace.0.join("native-exact-codec");
        tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap().block_on(async {
            async fn run(store: &Arc<SourceStore>, selected: wosy_protocol::BuildSourceSelection,
                codec: u8, stale_location: bool) -> Result<(MainFlowCheckOrigin, MainFlowCheckCompletion), CheckError> {
                let owner = storage(store).attach_native_main_flow(CodecFixture {
                    codec: Arc::new(AtomicUsize::new(codec.into())), stale_location,
                });
                let MainFlowInputPreparation::Ready(input) = owner.prepare_input(
                    selected, "dev".into(), None, deadline().into()).await?
                    else { panic!("native fixture source refused"); };
                let wosy_daemon::MainFlowCheck::Evaluated(result) = owner.check(input, deadline().into()).await?
                    else { panic!("native fixture evaluation unavailable"); };
                Ok((result.origin(), result.completion()))
            }
            let mut client = client(&workspace.0);
            let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
            select(&mut client, &store).await;
            let selected = client.acknowledged_build_source("app").unwrap().unwrap();
            assert_eq!(run(&store, selected.clone(), 41, false).await.unwrap(),
                (MainFlowCheckOrigin::Derived, MainFlowCheckCompletion::Partial));
            Arc::into_inner(store).unwrap().close().await.unwrap();

            let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
            assert!(matches!(run(&store, selected.clone(), 41, true).await,
                Err(error) if error.to_string().contains("outside its exact authored source")));
            assert_eq!(run(&store, selected.clone(), 41, false).await.unwrap(),
                (MainFlowCheckOrigin::Resumed, MainFlowCheckCompletion::Complete));
            assert_eq!(run(&store, selected.clone(), 42, false).await.unwrap(),
                (MainFlowCheckOrigin::Derived, MainFlowCheckCompletion::Partial));

            let active = Arc::new(AtomicUsize::new(43));
            let owner = storage(&store).attach_native_main_flow(CodecFixture {
                codec: Arc::clone(&active), stale_location: false,
            });
            let MainFlowInputPreparation::Ready(input) = owner.prepare_input(
                selected, "dev".into(), None, deadline().into()).await.unwrap()
                else { panic!("exact source refused"); };
            assert!(matches!(owner.check(Arc::clone(&input), deadline().into()).await.unwrap(),
                wosy_daemon::MainFlowCheck::Evaluated(result) if result.completion() == MainFlowCheckCompletion::Partial));
            active.store(44, Ordering::SeqCst);
            assert!(matches!(owner.check(input, deadline().into()).await.unwrap(),
                wosy_daemon::MainFlowCheck::Unavailable));
            drop(owner);
            Arc::into_inner(store).unwrap().close().await.unwrap();
        });
    }

    #[test]
    fn internal_native_boundary_preserves_ordered_reports_without_executing_intents() {
        let scratch = project();
        let root = &scratch.0;
        let mut client = client(root);
        let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
        rt.block_on(async {
            let store = Arc::new(SourceStore::open(&root.join("store"), 8 << 20).unwrap());
            select(&mut client, &store).await;
            let input = ready(prepare(&mut client, &store, "dev", None));
            let wasm = ready(prepare(&mut client, &store, "wasm", None));
            // This digest was already emitted by the independent grammar
            // fixture. Moving the alphabet into shared syntax must not
            // change the previous authored contract.
            assert_eq!(input.input().shape().hex(),
                "75fd12de56819cf2754f38a6b39789916200162edbb79313f9e709676983bf30");
            assert!(NativeMainFlowSource::verify(
                input.input().source(), &INPUT.replace("café", "cafè"), input.input().categories(),
                input.input().shape().0, "dev", wosy_compiler::ScalarTargetLayout::NATIVE64,
            ).is_none());
            assert!(NativeMainFlowSource::verify(
                input.input().source(), INPUT, input.input().categories(), [99; 32],
                "dev", wosy_compiler::ScalarTargetLayout::NATIVE64,
            ).is_none());

            assert!(matches!(input.check::<NativeMainFlowBinding<NativeControl>>(&mut client, None, deadline(), 1 << 20).await.unwrap(),
                SelectedMainFlowCheck::Unavailable));
            let calls = Arc::new(AtomicUsize::new(0));
            let unrelated = Arc::new(SourceStore::open(&root.join("unrelated-store"), 8 << 20).unwrap());
            let detached_calls = Arc::new(AtomicUsize::new(0));
            let detached = LocalNativeMainFlow::attach(&storage(&unrelated), NativeControl {
                calls: Arc::clone(&detached_calls), bad_span: false,
            });
            assert!(matches!(
                detached.prepare(&mut client, "app", "dev", deadline(), 1 << 20, Some(&input)).await.unwrap(),
                SelectedMainFlowPreparation::Refused(wosy_daemon::MainFlowInputRefusal::SourceUnavailable)
            ));
            assert!(matches!(
                detached.check(&input, &mut client, deadline(), 1 << 20).await.unwrap(),
                SelectedMainFlowCheck::Refused(wosy_daemon::MainFlowInputRefusal::SourceUnavailable)
            ));
            assert_eq!(detached_calls.load(Ordering::SeqCst), 0);
            drop(detached);
            Arc::try_unwrap(unrelated).ok().unwrap().close().await.unwrap();

            let worker = storage(&store);
            let native = LocalNativeMainFlow::attach(&worker, NativeControl { calls: Arc::clone(&calls), bad_span: false });
            let input = ready(native.prepare(&mut client, "app", "dev", deadline(), 1 << 20, Some(&input)).await.unwrap());
            assert!(input.reused_input);
            let wasm = ready(native.prepare(&mut client, "app", "wasm", deadline(), 1 << 20, Some(&wasm)).await.unwrap());
            assert!(wasm.reused_input);
            for (expected, len) in [
                (MainFlowCheckCompletion::Partial, 2),
                (MainFlowCheckCompletion::Unsupported, 1),
                (MainFlowCheckCompletion::Complete, 3),
                (MainFlowCheckCompletion::Complete, 3),
            ] {
                let answer = native.check(&input, &mut client, deadline(), 1 << 20).await.unwrap();
                let result = match answer {
                    SelectedMainFlowCheck::Unsupported(result) if expected == MainFlowCheckCompletion::Unsupported => result,
                    SelectedMainFlowCheck::Evaluated(result) if expected != MainFlowCheckCompletion::Unsupported => result,
                    _ => panic!("expected the corresponding rooted in-process report"),
                };
                assert_eq!(result.source().generation(), input.source().generation());
                assert_eq!(result.checked().completion(), expected);
                let ordered = result.checked().report().ordered();
                assert_eq!(ordered.len(), len);
                assert!(matches!(ordered.first(), Some(NativeCheckEntry::Diagnostic(_))));
                if let [_, NativeCheckEntry::Evidence { owned, .. }, NativeCheckEntry::Effects { deferred, .. }] = ordered {
                    assert_eq!(owned.rows, [(-9, -4), (7, 31)]);
                    assert_eq!(deferred.stdout, [b'a', 0, 0xff]);
                    assert_eq!(deferred.stderr, [0x01]);
                    assert_eq!(deferred.code.to_string(), "19");
                    assert_eq!(deferred.files[0].bytes, [0, 0xfe]);
                }
            }
            assert_eq!(calls.load(Ordering::SeqCst), 3);
            for _ in 0..2 {
                let SelectedMainFlowCheck::Unsupported(result) =
                    native.check(&wasm, &mut client, deadline(), 1 << 20).await.unwrap()
                    else { panic!("unsupported evidence must be returned without verdict authority"); };
                assert_eq!(result.checked().origin(), MainFlowCheckOrigin::Derived);
                assert_eq!(result.checked().completion(), MainFlowCheckCompletion::Unsupported);
                assert!(matches!(result.checked().report().ordered(), [NativeCheckEntry::Evidence { .. }]));
            }
            assert_eq!(calls.load(Ordering::SeqCst), 5);

            let foreign_calls = Arc::new(AtomicUsize::new(0));
            let invalid = LocalNativeMainFlow::attach(&worker, NativeControl {
                calls: Arc::clone(&foreign_calls), bad_span: true,
            });
            for _ in 0..2 {
                let failed = invalid.check(&input, &mut client, deadline(), 1 << 20).await;
                assert!(matches!(failed, Err(error) if error.to_string().contains("outside its verified authored source")));
            }
            assert_eq!(foreign_calls.load(Ordering::SeqCst), 2);
            assert!(!root.join(".wosy/artifacts").exists());
            assert!(!root.join("in-process-effect.txt").exists());
        });
    }
}

#[test]
fn repeated_selected_edits_retire_sqlite_payloads_without_discarding_live_reachability(){
    let fixture=project();
    let mut local=client(&fixture.0);
    let first=local.stage("app").unwrap();
    let initial=local.replay("app",ReplaySource::Pending).unwrap().unwrap();
    assert!(local.acknowledge("app",first.pending.unwrap()).unwrap());
    let pin=local.pin_selected_source("app","anchor").unwrap();
    let mut previous=first.root;
    let mut maximum=0;
    let mut removed=0;
    for revision in 0..32{
        fs::write(fixture.0.join("main.w"),INPUT.replace("café ☕",&format!("edição {revision:02}"))).unwrap();
        let next=local.stage("app").unwrap();
        let pending=local.replay("app",ReplaySource::Pending).unwrap().unwrap();
        assert_eq!(next.root,pending.source.root);
        let held=local.retire_unreferenced_local_source(&[previous, previous, first.root]).unwrap();
        assert!((2..=3).contains(&held.retained_roots));
        assert_eq!(local.replay("app",ReplaySource::Pending).unwrap().unwrap().source.delta.nodes,pending.source.delta.nodes);
        assert!(local.acknowledge("app",next.pending.unwrap()).unwrap());
        let collected=local.retire_unreferenced_local_source(&[]).unwrap();
        assert_eq!(collected.retained_roots,2);
        assert_eq!(local.replay("app",ReplaySource::Selected).unwrap().unwrap().source.delta.nodes,pending.source.delta.nodes);
        assert_eq!(local.replay_local_source_pin("anchor").unwrap().unwrap().replay.source.delta.nodes,initial.source.delta.nodes);
        maximum=maximum.max(collected.retained_nodes);
        removed+=collected.removed_nodes;
        assert!(collected.retained_nodes<=initial.source.delta.nodes.len()+pending.source.delta.nodes.len());
        previous=next.root;
    }
    assert!(removed>maximum,"repeated work must reclaim more than the held closure");
    assert!(local.unpin_local_source(&pin).unwrap());
    let collected=local.retire_unreferenced_local_source(&[]).unwrap();
    assert_eq!(collected.retained_roots,1);
    assert!(collected.removed_nodes>0);
    assert!(local.replay_local_source_pin("anchor").unwrap().is_none());
    assert!(local.source_pin_intent("anchor").unwrap().is_some(),"release witness remains durable");
    let baseline=local.replay("app",ReplaySource::Selected).unwrap().unwrap();
    assert!(local.retire_unreferenced_local_source(&[NodeId([0;32])]).is_err());
    assert_eq!(local.replay("app",ReplaySource::Selected).unwrap().unwrap().source.delta.nodes,baseline.source.delta.nodes);
    assert_eq!(local.retire_unreferenced_local_source(&[]).unwrap().removed_nodes,0);
    eprintln!("32 exact SQLite edit cuts: max retained {maximum} nodes, reclaimed {removed} after publication");
}

#[cfg(target_os = "linux")]
#[test]
fn durable_common_semantic_snapshot_requires_two_exact_owned_projections_and_reopens() {
    use wosy_daemon::BaseCstAdmissionLimits;
    use wosy_protocol::SemanticSnapshotRoot;

    struct CommonChecker { complete: bool, policy: u8, calls: Arc<AtomicUsize> }
    impl EmbeddedMainFlowChecker for CommonChecker {
        type Report = Vec<String>;
        fn semantic_epoch(&self) -> MainFlowSemanticEpoch { epoch(self.policy) }
        fn accepts_local_graphs(&self) -> bool { true }
        fn evaluate(&self, input: &MainFlowSourceInput, _: Option<&Self::Report>)
            -> Result<MainFlowEvaluation<Self::Report>, CheckError> {
            self.calls.fetch_add(1, Ordering::Relaxed);
            let modules = input.modules().expect("real admitted local typed graph");
            assert_eq!(modules.len(), 2);
            assert!(modules[1].text().contains("i32 value = "));
            let report = vec![input.identity().hex(), "typed fixture evidence".repeat(4_096)];
            Ok(if self.complete { MainFlowEvaluation::Complete(report) } else { MainFlowEvaluation::Partial(report) })
        }
    }
    let scratch = project();
    let root = &scratch.0;
    fs::write(root.join("main.w"), "%%start\nlib = namespace app \"library.w\";\ni32 selected = lib.value;\n%%end\n").unwrap();
    fs::write(root.join("library.w"), "%%start\ni32 value = 7;\n%%end\n").unwrap();
    // The shared Cargo target can be reused after compilation. An
    // independently pinned CLI avoids running another branch's executable.
    let cli_path = std::env::var_os("WOSY_MAIN_FLOW_TEST_CLI")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_wosy").into());
    let cli = |verb: &str, name: Option<&str>| {
        let mut command = std::process::Command::new(&cli_path);
        command.current_dir(root).args(["cache",verb]);
        if let Some(name) = name { command.arg(name); }
        command.output().unwrap()
    };
    let empty = cli("list",None);
    assert!(empty.status.success() && empty.stdout.is_empty());
    let missing_pin = cli("pin",Some("absent"));
    assert!(!missing_pin.status.success()
        && String::from_utf8_lossy(&missing_pin.stderr).contains("no active semantic SnapshotRoot"));
    let missing_release = cli("unpin",Some("absent"));
    assert!(!missing_release.status.success()
        && String::from_utf8_lossy(&missing_release.stderr).contains("no named semantic pin"));
    assert!(!root.join(".wosy").exists(),"cache misses must not initialize a fresh project");
    let path = root.join(".wosy/incremental-daemon");
    fs::create_dir_all(&path).unwrap();
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
    }
    let limits = BaseCstAdmissionLimits { records: usize::MAX, record_bytes: usize::MAX,
        graph_edges: usize::MAX, expanded_record_bytes: usize::MAX, cst_occurrences: usize::MAX,
        cst_depth: usize::MAX, authored_bytes: usize::MAX };
    let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
    rt.block_on(async {
        let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
        let worker = storage(&store);
        let mut client = client(root);
        select(&mut client, &store).await;
        let selected = client.acknowledged_build_source("app").unwrap().unwrap();
        let deadline = || std::time::Instant::now() + Duration::from_secs(20);
        let calls = Arc::new(AtomicUsize::new(0));
        let complete = Arc::new(MainFlowCheckCoordinator::new(Arc::clone(&worker),
            CommonChecker { complete: true, policy: 29, calls: Arc::clone(&calls) }));
        let partial = Arc::new(MainFlowCheckCoordinator::new(Arc::clone(&worker),
            CommonChecker { complete: false, policy: 30, calls: Arc::clone(&calls) }));
        let capture = |owner: &Arc<MainFlowCheckCoordinator<CommonChecker>>, build_first| {
            let owner = Arc::clone(owner);
            let selected = selected.clone();
            async move { owner.persist_common_semantic_snapshot(
                selected, "dev".into(), limits, usize::MAX, build_first, deadline(),
            ).await.unwrap() }
        };
        assert!(capture(&partial, false).await.is_none());
        let first = capture(&complete, true).await.expect("real compiled IR and complete Check");
        assert_eq!(capture(&complete, false).await, Some(first));
        assert_eq!(calls.load(Ordering::Relaxed), 2, "complete Check reused independently of Build order");
        let snapshot = store.read_semantic_snapshot(first).unwrap().unwrap();
        assert_eq!(snapshot.scope.authored, selected.root);
        assert_eq!(snapshot.scope.profile, "dev");
        assert_ne!(snapshot.children.build, snapshot.children.check);
        assert_ne!(snapshot.children.comptime, snapshot.children.build);
        let mut foreign = selected.clone();
        foreign.project.push_str("-different");
        assert!(complete.persist_common_semantic_snapshot(foreign, "dev".into(), limits,
            usize::MAX, true, deadline()).await.is_err());
        let old: SemanticSnapshotRoot = snapshot.root;
        let selected_once = ready(client.prepare_selected_embedded_main_flow(&complete, "app", "dev",
            Instant::from_std(deadline()), usize::MAX, None).await.unwrap());
        assert_eq!(selected_once.persist_semantic_snapshot(&mut client, &complete, limits,
            usize::MAX, false, Instant::from_std(deadline()), usize::MAX).await.unwrap(), Some(old));
        assert_eq!(client.acknowledged_semantic_snapshot(selected_once.source(), "dev").unwrap(), Some(old));
        // The row is not read as current from a bare source digest and
        // a warm request can resolve the already-held complete root.
        assert_eq!(selected_once.persist_semantic_snapshot(&mut client, &complete, limits,
            usize::MAX, true, Instant::from_std(deadline()), usize::MAX).await.unwrap(), Some(old));
        use wosy_daemon::SemanticPinReflection;
        let pin = client.retain_named_semantic_selection(selected_once.source(), "dev", "evidence").unwrap().unwrap();
        assert_eq!(pin.snapshot, old.identity());
        let mut wrong = pin.clone();
        wrong.profile = "foreign".into();
        assert!(store.reflect_semantic_pin(&wrong).await.is_err());
        assert_eq!(store.reflect_semantic_pin(&pin).await.unwrap(), SemanticPinReflection::Durable);
        assert_eq!(store.reflect_semantic_pin(&pin).await.unwrap(), SemanticPinReflection::Durable);
        let db = root.join(".wosy/client.sqlite");
        let before = fs::read(&db).unwrap();
        let listed = cli("list",None);
        assert!(listed.status.success(), "{}", String::from_utf8_lossy(&listed.stderr));
        assert_eq!(String::from_utf8(listed.stdout).unwrap(), format!("named evidence app dev {}\n", pin.snapshot.hex()));
        assert_eq!(fs::read(&db).unwrap(),before,"list must not mutate local storage");
        let (current,profile,root_identity) = client.capture_current_semantic_selection().unwrap().unwrap();
        assert_eq!(current.generation(), selected_once.source().generation());
        assert_eq!(profile,"dev");
        assert_eq!(root_identity,old);
        let MainFlowInputPreparation::Ready(initial_input) = complete.prepare_input(selected.clone(),
            "dev".into(), None, deadline()).await.unwrap() else { panic!("historical input is verifiable"); };
        let report = serde_json::to_vec(&vec![initial_input.identity().hex(),
            "typed fixture evidence".repeat(4_096)]).unwrap();
        let cas = path.join("cas").join(blake3::hash(&report).to_hex().to_string());
        assert_eq!(fs::read(&cas).unwrap(), report);

        fs::write(root.join("library.w"), "%%start\ni32 value = 9;\n%%end\n").unwrap();
        select(&mut client, &store).await;
        let new = client.acknowledged_build_source("app").unwrap().unwrap();
        assert_ne!(new.root, selected.root);
        let newer = complete.persist_common_semantic_snapshot(new.clone(), "dev".into(), limits,
            usize::MAX, false, deadline()).await.unwrap().expect("updated complete snapshot");
        assert_ne!(old, newer);
        let retention = store.inspect_source_retention(new.root, &[selected.root], &[], 20_000).unwrap();
        assert_eq!(retention.plan.candidate_roots, 0, "historical semantic graph retains the old authored graph");
        assert!(retention.protected.referenced >= 2 && retention.protected.missing == 0);
        fs::write(root.join("library.w"), "%%start\ni32 value = 7;\n%%end\n").unwrap();
        select(&mut client, &store).await;
        let reverted = ready(client.prepare_selected_embedded_main_flow(&complete, "app", "dev",
            Instant::from_std(deadline()), usize::MAX, None).await.unwrap());
        assert_eq!(reverted.source().selection().root, selected_once.source().selection().root);
        assert_ne!(reverted.source().generation(), selected_once.source().generation());
        assert!(client.acknowledged_semantic_snapshot(selected_once.source(), "dev").unwrap().is_none());
        assert!(selected_once.persist_semantic_snapshot(&mut client, &complete, limits,
            usize::MAX, false, Instant::from_std(deadline()), usize::MAX).await.unwrap().is_none());
        assert_eq!(reverted.persist_semantic_snapshot(&mut client, &complete, limits,
            usize::MAX, true, Instant::from_std(deadline()), usize::MAX).await.unwrap(), Some(old));
        assert!(client.retain_current_named_semantic_selection(selected_once.source(), "dev", old, "stale").unwrap().is_none());
        let reopened = self::client(root);
        assert_eq!(reopened.acknowledged_semantic_snapshot(reverted.source(), "dev").unwrap(), Some(old));
        drop(reopened);
        drop(partial);
        drop(complete);
        drop(worker);
        Arc::into_inner(store).unwrap().close().await.unwrap();
        let historical = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
        let restarted_worker = storage(&historical);
        let restarted_calls = Arc::new(AtomicUsize::new(0));
        let restarted = Arc::new(MainFlowCheckCoordinator::new(Arc::clone(&restarted_worker),
            CommonChecker { complete: true, policy: 29, calls: Arc::clone(&restarted_calls) }));
        assert_eq!(restarted.persist_common_semantic_snapshot(selected.clone(), "dev".into(), limits,
            usize::MAX, false, deadline()).await.unwrap(), Some(old));
        assert_eq!(restarted_calls.load(Ordering::Relaxed), 0, "reopened store resolves the exact completed proof from data");
        let changed = Arc::new(MainFlowCheckCoordinator::new(Arc::clone(&restarted_worker),
            CommonChecker { complete: true, policy: 31, calls: Arc::clone(&restarted_calls) }));
        let changed_root = changed.persist_common_semantic_snapshot(selected.clone(), "dev".into(), limits,
            usize::MAX, false, deadline()).await.unwrap().expect("new checker epoch independently runs");
        assert_ne!(changed_root, old);
        assert_eq!(restarted_calls.load(Ordering::Relaxed), 1);
        drop(changed);
        fs::write(root.join("library.w"), "%%start\ni32 value = 9;\n%%end\n").unwrap();
        select(&mut client, &historical).await;
        assert_eq!(client.acknowledged_build_source("app").unwrap().unwrap().root, new.root);
        let active = ready(client.prepare_selected_embedded_main_flow(&restarted, "app", "dev",
            Instant::from_std(deadline()), usize::MAX, None).await.unwrap());
        assert_eq!(active.persist_semantic_snapshot(&mut client, &restarted, limits,
            usize::MAX, false, Instant::from_std(deadline()), usize::MAX).await.unwrap(), Some(newer));
        drop(restarted);
        drop(restarted_worker);
        assert_eq!(historical.read_semantic_snapshot(old).unwrap().unwrap().root, old);
        assert_eq!(historical.read_semantic_snapshot(newer).unwrap().unwrap().root, newer);
        fs::write(&cas, vec![0; report.len()]).unwrap();
        assert!(historical.read_semantic_snapshot(old).err().unwrap().to_string().contains("CAS payload"));
        assert_eq!(historical.read_semantic_snapshot(newer).unwrap().unwrap().root, newer);
        fs::write(&cas, &report).unwrap();
        assert_eq!(historical.read_semantic_snapshot(old).unwrap().unwrap().root, old);
        assert!(client.retire_unreferenced_local_source(&[]).unwrap().retained_roots >= 2);
        assert_eq!(historical.evict_inactive_owned_semantic_snapshot(&new, selected.root, old).await.unwrap(), None);
        drop(client);
        let mut reopened = self::client(root);
        let released = reopened.release_named_semantic_selection("evidence", pin.generation).unwrap().unwrap();
        assert!(!released.retained);
        assert_eq!(historical.reflect_semantic_pin(&released).await.unwrap(), SemanticPinReflection::Durable);
        assert_eq!(historical.reflect_semantic_pin(&pin).await.unwrap(), SemanticPinReflection::Superseded);
        let listed = cli("list",None);
        assert!(listed.status.success() && listed.stdout.is_empty());
        assert_eq!(reopened.retire_unreferenced_local_source(&[]).unwrap().retained_roots, 1);
        assert!(historical.evict_inactive_owned_semantic_snapshot(&new, selected.root, old).await.unwrap().is_some());
        assert!(historical.read_semantic_snapshot(old).unwrap().is_none());
        assert!(historical.read_semantic_snapshot(newer).unwrap().is_some());
        Arc::into_inner(historical).unwrap().close().await.unwrap();
        let pinned = cli("pin",Some("from-cli"));
        assert!(pinned.status.success(),"{}",String::from_utf8_lossy(&pinned.stderr));
        let listed = cli("list",None);
        assert!(listed.status.success(),"{}",String::from_utf8_lossy(&listed.stderr));
        assert_eq!(String::from_utf8(listed.stdout).unwrap(),
            format!("named from-cli app dev {}\n",newer.identity().hex()));
        let unpinned = cli("unpin",Some("from-cli"));
        assert!(unpinned.status.success(),"{}",String::from_utf8_lossy(&unpinned.stderr));
        let listed = cli("list",None);
        assert!(listed.status.success() && listed.stdout.is_empty());
        fs::write(root.join("library.w"), "%%start\ni32 value = 99;\n%%end\n").unwrap();
        let stale = cli("pin",Some("obsolete"));
        assert!(!stale.status.success() && String::from_utf8_lossy(&stale.stderr).contains("no active semantic SnapshotRoot"));
        assert!(!root.join(".wosy/artifacts").exists());
    });
}

#[cfg(target_os = "linux")]
#[test]
fn authored_root_artifacts_select_distinct_exact_partitions_in_one_profile() {
    use wosy_daemon::{BaseCstAdmissionLimits, RootedLlvmOrigin, RootedLlvmProjection, RootedLlvmUnsupported,
        RootedNamedArtifact, RootedNamedArtifactProjection};
    let scratch = project();
    let root = &scratch.0;
    fs::write(root.join("main.w"), "%%start\nu32() draw = fn { 7 };\n%%end\n").unwrap();
    let variant = format!("{MANIFEST}{}", r#"
[targets.app.artifacts.panel]
artifact = "Panel"
[targets.app.artifacts.panel.profiles.dev]
backend = "llvm"
output = "wasm-wasip1"
builder = "nominal"
run_runner = "nominal"
[targets.app.artifacts.panel.profiles.dev.exports]
panel_draw = "draw"
"#);
    fs::write(root.join("wosy.toml"), &variant).unwrap();
    let limits = BaseCstAdmissionLimits { records: usize::MAX, record_bytes: usize::MAX,
        graph_edges: usize::MAX, expanded_record_bytes: usize::MAX, cst_occurrences: usize::MAX,
        cst_depth: usize::MAX, authored_bytes: usize::MAX };
    let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
    rt.block_on(async {
        let store = Arc::new(SourceStore::open(&root.join("store"), 8 << 20).unwrap());
        let worker = storage(&store);
        let mut client = client(root);
        select(&mut client, &store).await;
        let first = client.acknowledged_build_source("app").unwrap().unwrap();
        let observe = |selected, alias: &'static str, check_ordinary, origin| {
            let worker = Arc::clone(&worker);
            async move {
                let session = worker.open_build_diagnostics(selected, Duration::from_secs(10)).await.unwrap().unwrap();
                let pick = |id: &'static str| session.project_named_root_artifact("dev".into(), id.into(), limits, usize::MAX);
                let RootedNamedArtifactProjection::Emitted(main) = pick("main").await.unwrap() else { panic!("native root variant") };
                let RootedNamedArtifactProjection::Emitted(panel) = pick("panel").await.unwrap() else { panic!("WASI root variant") };
                assert_eq!((&*main.manifest_key, &*main.artifact_identity, &*main.output), ("main", "Main", "native"));
                assert_eq!((&*panel.manifest_key, &*panel.artifact_identity, &*panel.output), ("panel", "Panel", "wasm-wasip1"));
                assert_eq!(main.partition.source_root, panel.partition.source_root);
                assert_eq!((main.partition.origin, panel.partition.origin), origin);
                let bytes = std::str::from_utf8(&panel.partition.bytes).unwrap();
                assert!(bytes.contains(&format!("@{alias}(")), "{bytes}");
                assert!(matches!(pick("other").await.unwrap(),
                    RootedNamedArtifactProjection::Unsupported(RootedLlvmUnsupported::ArtifactNotSelected)));
                if check_ordinary {
                    let RootedLlvmProjection::Emitted(default) = session.project_ordinary_llvm(
                        "dev".into(), limits, usize::MAX).await.unwrap() else { panic!("ordinary native projection"); };
                    assert_eq!(default.digest, main.partition.digest);
                }
                let main: RootedNamedArtifact = main;
                (main.partition.digest, panel.partition.digest, main.source_input(), panel.source_input())
            }
        };
        let derived = RootedLlvmOrigin::Derived;
        let warm = RootedLlvmOrigin::LiveNamedAuthoredReceipt;
        let old = observe(first.clone(), "panel_draw", true, (derived, derived)).await;
        assert_ne!(old.0, old.1);

        fs::write(root.join("wosy.toml"), variant.replace("panel_draw =", "panel_render =")).unwrap();
        select(&mut client, &store).await;
        let second = client.acknowledged_build_source("app").unwrap().unwrap();
        assert_ne!(first.root, second.root);
        let new = observe(second, "panel_render", false, (warm, derived)).await;
        assert_eq!(old.0, new.0, "one artifact's export change cannot change its sibling LLVM");
        assert_ne!(old.1, new.1);
        assert_eq!(old.2, new.2);
        assert_eq!(old.3.package_sources, new.3.package_sources);
        assert_eq!(old.3.dependency_routes, new.3.dependency_routes);
        assert_eq!(old.3.locked_inputs_and_patches, new.3.locked_inputs_and_patches);
        assert_ne!(old.3.selected_codegen, new.3.selected_codegen);

        fs::write(root.join("wosy.toml"), variant
            .replace("panel_draw =", "panel_render =")
            .replace("fixture-must-not-run", "different-runner-only")).unwrap();
        select(&mut client, &store).await;
        let runtime_only = client.acknowledged_build_source("app").unwrap().unwrap();
        assert_eq!(new, observe(runtime_only, "panel_render", false, (warm, warm)).await,
            "runner configuration is not source or code generation identity");
        assert!(!root.join(".wosy/artifacts").exists(), "opaque builders never launched by this projection");
        drop(worker);
        Arc::into_inner(store).unwrap().close().await.unwrap();
    });
}

#[test]
#[ignore = "large authored LLVM fixture; run separately from routine tests"]
fn selected_comptime_honors_the_explicit_ir_budget_and_long_authored_identifier() {
    use std::fmt::Write;
    use wosy_compiler::ScalarTargetLayout;
    use wosy_daemon::{BaseCstAdmissionLimits, RootedClosedComptimeProjection, RootedClosedComptimeRequest};
    let scratch = project();
    let root = &scratch.0;
    let id = format!("prepare{}", "long".repeat(1100));
    let mut source = format!("%%start\nu32 selected = comptime {id} {{\n");
    source.push_str("u32 value0 = 1;\n");
    for index in 1..16_000 {
        writeln!(source, "u32 value{index} = value{} ^ {};", index - 1, index + 1).unwrap();
    }
    source.push_str("value15999\n};\n%%end\n");
    fs::write(root.join("main.w"), source).unwrap();
    let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
    rt.block_on(async {
        let store = Arc::new(SourceStore::open(&root.join("store"), 8 << 20).unwrap());
        let worker = storage(&store);
        let mut client = SqliteSourceState::open(root, ClientSourceLimits {
            nodes: usize::MAX, encoded_bytes: usize::MAX,
        }).unwrap();
        select(&mut client, &store).await;
        let selected = client.acknowledged_build_source("app").unwrap().unwrap();
        let session = worker.open_build_diagnostics(selected, Duration::from_secs(60)).await.unwrap().unwrap();
        let request = |output_bytes| RootedClosedComptimeRequest {
            profile: "dev".into(), file: wosy_protocol::FileKey {
                package: "app".into(), path: wosy_project::PackageRelativePath::new("main.w".into()).unwrap(),
            },
            id: id.clone(), evaluator_layout: ScalarTargetLayout::NATIVE64, output_bytes,
            source_limits: BaseCstAdmissionLimits {
                records: usize::MAX, record_bytes: usize::MAX, graph_edges: usize::MAX,
                expanded_record_bytes: usize::MAX, cst_occurrences: usize::MAX,
                cst_depth: usize::MAX, authored_bytes: usize::MAX,
            },
        };
        let output = session.project_first_entry_comptime(request(16 << 20)).await.unwrap();
        let fragment = match output {
            RootedClosedComptimeProjection::Emitted(fragment) => fragment,
            RootedClosedComptimeProjection::Refused(wosy_daemon::RootedClosedComptimeRefusal::Compiler(
                wosy_compiler::ClosedComptimeRejection::OrdinaryDiagnostics(items),
            )) => panic!("unexpected compiler diagnostics ({}): {:?}", items.len(), items.first()),
            other => panic!("unexpected bounded projection: {other:?}"),
        };
        assert_eq!(fragment.id, id);
        assert!(fragment.bytes.len() > 1 << 20, "actual bytes: {}", fragment.bytes.len());
        let declined = session.project_first_entry_comptime(request(1 << 20)).await.unwrap_err();
        assert!(declined.to_string().contains("byte budget"), "{declined:?}");
        drop(session);
        drop(worker);
        Arc::into_inner(store).unwrap().close().await.unwrap();
    });
}

#[cfg(target_os = "linux")]
#[test]
fn ordinary_builder_handoff_accepts_long_configured_profile_within_wire_budget() {
    use wosy_cli::local_build_daemon::prepare_local_builder_inputs;
    use wosy_daemon::BaseCstAdmissionLimits;
    use wosy_protocol::{BuildSessionCommand, BuildSessionCommandId, BuildSessionRequest, SessionFrameError,
        MAX_SESSION_FRAME_BYTES, ORDINARY_LLVM_PROJECTION_VERSION};

    let profile="é".repeat(800);
    let p=project();
    let configured=MANIFEST.replace(".profiles.wasm]",&format!(".profiles.\"{profile}\"]"));
    fs::write(p.0.join("wosy.toml"),configured).unwrap();
    fs::write(p.0.join("main.w"),"%%start\ni32 value = 42;\n%%end\n").unwrap();
    let rt=tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
    rt.block_on(async {
        let store=Arc::new(SourceStore::open(&p.0.join("store"),8 << 20).unwrap());
        let mut local=client(&p.0);
        select(&mut local,&store).await;
        let limits=BaseCstAdmissionLimits {records:usize::MAX,record_bytes:usize::MAX,
            graph_edges:usize::MAX,expanded_record_bytes:usize::MAX,cst_occurrences:usize::MAX,
            cst_depth:usize::MAX,authored_bytes:usize::MAX};
        let output=p.0.join("never-materialized");
        let result=prepare_local_builder_inputs(&mut local,Arc::clone(&store),"app",&profile,
            output.clone(),limits,Duration::from_secs(10)).await.unwrap().unwrap();
        assert_eq!(result.source().selection().target,"app");
        assert!(result.inputs().manifest.identity.artifact_identity.contains(&profile));
        assert!(!output.exists());
        Arc::into_inner(store).unwrap().close().await.unwrap();
    });

    let command=BuildSessionCommand {
        id:BuildSessionCommandId(7),
        request:BuildSessionRequest::ProjectOrdinaryLlvm {
            version:ORDINARY_LLVM_PROJECTION_VERSION,
            profile:"a".repeat(MAX_SESSION_FRAME_BYTES),
        },
    };
    assert!(matches!(wosy_protocol::encode_session_frame(&command),Err(SessionFrameError::TooLarge)),
        "the actual encoded transport frame retains its original operational bound");
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "requires existing Clang and Python for the real Native64 Build→Run fixture"]
fn ordinary_retained_ir_tracks_actual_compiler_runtime_without_skipping_opaque_builder() {
    use std::process::Command;

    let scratch = project();
    let root = &scratch.0;
    let authored = "%%start\n# WHY: Original café ☕\nu32() unused = fn { 7 };\n%%end\n";
    fs::write(root.join("main.w"), authored).unwrap();
    fs::write(root.join("wosy.toml"), MANIFEST
        .replace(r#""fixture-must-not-build""#, r#""python3", "native_fixture.py", "build""#)
        .replace(r#""fixture-must-not-run""#, r#""python3", "native_fixture.py", "run""#)).unwrap();
    fs::write(root.join("native_fixture.py"), r#"
import json, os, pathlib, subprocess, sys
if sys.argv[1] == "build":
    _, _, partition, output, manifest, runtime = sys.argv
    subprocess.run(["clang", "-Wno-override-module", partition, runtime, "-o", output + "/main"], check=True)
    with open("ordinary-builder-order", "a", encoding="utf-8") as stamp:
        stamp.write("builder executed\n")
else:
    executable = json.loads(pathlib.Path(sys.argv[2]).read_text())["executable"]
    os.execv(executable, [executable])
"#).unwrap();
    fs::write(root.join("ordinary-test-runtime.c"), "int wosy_benign_fixture_runtime(void) { return 17; }").unwrap();
    assert!(Command::new("clang").current_dir(root).args([
        "-shared", "-fPIC", "ordinary-test-runtime.c", "-o", "ordinary-test-runtime.so"
    ]).status().unwrap().success());
    let execute = |verb: &str, extra_runtime: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_wosy"));
        command.current_dir(root).env("WOSY_INCREMENTAL", "1").args([verb, "app"]);
        if extra_runtime { command.env("LD_PRELOAD", root.join("ordinary-test-runtime.so")); }
        else { command.env_remove("LD_PRELOAD"); }
        let output = command.output().unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{verb} with extra runtime={extra_runtime}: {stderr}");
        stderr.into_owned()
    };
    let first = execute("build", false);
    assert!(first.contains("incremental compiler LLVM compared"), "{first}");
    let warm = execute("build", false);
    assert!(warm.contains("reused compiler LLVM"), "{warm}");
    execute("run", false);
    let different = execute("build", true);
    assert!(different.contains("incremental compiler LLVM compared"), "{different}");
    assert!(!different.contains("reused compiler LLVM"), "{different}");
    let now_warm = execute("build", true);
    assert!(now_warm.contains("reused compiler LLVM"), "{now_warm}");
    execute("run", true);
    let reverted = execute("build", false);
    assert!(reverted.contains("reused compiler LLVM"), "{reverted}");
    assert!(!reverted.contains("incremental compiler LLVM compared"), "{reverted}");
    fs::write(root.join("main.w"), authored.replace("7", "9")).unwrap();
    let edit = execute("build", false);
    assert!(edit.contains("incremental compiler LLVM compared"), "{edit}");
    assert!(!edit.contains("reused compiler LLVM"), "{edit}");
    fs::write(root.join("main.w"), authored).unwrap();
    let source_rollback = execute("build", false);
    assert!(source_rollback.contains("reused compiler LLVM"), "{source_rollback}");
    assert!(!source_rollback.contains("incremental compiler LLVM compared"), "{source_rollback}");
    execute("run", false);
    let annotation = "changed annotation text in an exact separately authored revision 🚀";
    let annotated = authored.replace("Original café ☕", annotation);
    fs::write(root.join("main.w"), &annotated).unwrap();
    let fresh_revision = blake3::hash(annotated.as_bytes()).to_hex().to_string();
    let cst = root.join(".wosy/cst").join(format!("{fresh_revision}.json"));
    assert!(!cst.exists());
    let annotation_only = execute("build", false);
    assert!(annotation_only.contains("reused compiler LLVM"), "{annotation_only}");
    assert!(!annotation_only.contains("incremental compiler LLVM compared"), "{annotation_only}");
    let saved: serde_json::Value = serde_json::from_slice(&fs::read(&cst).unwrap()).unwrap();
    assert_eq!(saved["source"]["revision"].as_str(), Some(fresh_revision.as_str()));
    assert_eq!(saved["root"]["text"].as_str(), Some(annotated.as_str()));
    execute("run", false);
    let pointer = root.join(".wosy/artifacts/app/dev/main/incremental/artifact-manifest.json");
    let selected = fs::read(&pointer).unwrap();
    fs::write(root.join("main.w"), annotated.replace("# WHY:", "# UNCONFIGURED:")).unwrap();
    let refused = Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(root).env_remove("LD_PRELOAD")
        .env("WOSY_INCREMENTAL", "1").args(["build", "app"]).output().unwrap();
    assert!(!refused.status.success(), "{refused:?}");
    assert!(String::from_utf8_lossy(&refused.stderr).contains("invalid or unconfigured typed comment"));
    assert_eq!(fs::read(&pointer).unwrap(), selected);
    assert_eq!(fs::read_to_string(root.join("ordinary-builder-order")).unwrap(), "builder executed\n".repeat(8));

    fs::write(root.join("main.w"), annotated).unwrap();
    let malformed = b"{ not a manifest";
    fs::write(&pointer, malformed).unwrap();
    let refused = Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(root).env_remove("LD_PRELOAD")
        .env("WOSY_INCREMENTAL", "1").args(["build", "app"]).output().unwrap();
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(!refused.status.success(), "corrupt Native64 selection must not be replaced: {stderr}");
    assert!(stderr.contains("cannot read retained compiler generation"), "{stderr}");
    assert_eq!(fs::read(&pointer).unwrap(), malformed);
    assert_eq!(fs::read_to_string(root.join("ordinary-builder-order")).unwrap(), "builder executed\n".repeat(8));

    fs::write(&pointer, &selected).unwrap();
    let custody = wosy_cli::local_build_daemon::SourceStoreCustody::try_acquire(root).unwrap().unwrap();
    let refused = Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(root).env_remove("LD_PRELOAD")
        .env("WOSY_INCREMENTAL", "1").args(["build", "app"]).output().unwrap();
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(!refused.status.success(), "busy source custody must not launch an ordinary builder: {stderr}");
    assert!(stderr.contains("incremental source store is busy"), "{stderr}");
    assert_eq!(fs::read(&pointer).unwrap(), selected);
    assert_eq!(fs::read_to_string(root.join("ordinary-builder-order")).unwrap(), "builder executed\n".repeat(8));
    drop(custody);
    let store = root.join(".wosy/client.sqlite");
    assert!(fs::read(&store).unwrap().starts_with(b"SQLite format 3"));
    let malformed_store = b"not an sqlite database".repeat(64);
    fs::write(&store, &malformed_store).unwrap();
    let refused = Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(root).env_remove("LD_PRELOAD")
        .env("WOSY_INCREMENTAL", "1").args(["build", "app"]).output().unwrap();
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(!refused.status.success(), "storage failure must not launch an ordinary builder: {stderr}");
    assert!(stderr.contains("file is not a database"), "{stderr}");
    assert_eq!(fs::read(pointer).unwrap(), selected);
    assert_eq!(fs::read(store).unwrap(), malformed_store);
    assert_eq!(fs::read_to_string(root.join("ordinary-builder-order")).unwrap(), "builder executed\n".repeat(8));
}

#[cfg(target_os = "linux")]
#[test]
fn check_projection_alone_is_durable_across_an_owner_restart_and_exact_epoch() {
    use wosy_daemon::MainFlowInputPreparation;
    struct CheckOnly {
        calls: Arc<AtomicUsize>,
        policy: u8,
        local_graphs: bool,
    }
    impl EmbeddedMainFlowChecker for CheckOnly {
        type Report = (NodeId, Vec<String>);
        fn semantic_epoch(&self) -> MainFlowSemanticEpoch { epoch(self.policy) }
        fn accepts_local_graphs(&self) -> bool { self.local_graphs }
        fn evaluate(&self, input: &MainFlowSourceInput, _: Option<&Self::Report>)
            -> Result<MainFlowEvaluation<Self::Report>, CheckError> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            Ok(MainFlowEvaluation::Complete((input.selection().root, vec!["typed witness ".repeat(8000)])))
        }
    }

    let project = project();
    fs::write(project.0.join("library.w"), "%%start\ni32 value = 1;\n%%end\n").unwrap();
    fs::write(project.0.join("main.w"), INPUT.replacen("%%start\n",
        "%%start\nlib = namespace app \"library.w\";\ni32 use_value = lib.value;\n", 1)).unwrap();
    let path = project.0.join("independent-check-store");
    let calls = Arc::new(AtomicUsize::new(0));
    tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap().block_on(async {
        let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
        let mut client = client(&project.0);
        select(&mut client, &store).await;
        let selected = client.acknowledged_build_source("app").unwrap().unwrap();
        let gate = |store: &Arc<SourceStore>, policy| Arc::new(MainFlowCheckCoordinator::new(
            storage(store), CheckOnly { calls: Arc::clone(&calls), policy, local_graphs: true }));
        let execute = |owner: Arc<MainFlowCheckCoordinator<CheckOnly>>, source| async move {
            let MainFlowInputPreparation::Ready(input) = owner.prepare_input(source, "dev".into(), None, deadline().into()).await.unwrap()
                else { panic!("live source required for Check"); };
            owner.retain_independent_check(input, deadline().into()).await.unwrap().unwrap()
        };
        let (id, report, reused) = execute(gate(&store, 111), selected.clone()).await;
        assert!(!reused);
        assert_eq!(report.0, selected.root);
        assert!(report.1[0].len() > 65_536);
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        Arc::into_inner(store).unwrap().close().await.unwrap();

        let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
        let (recovered, recovered_report, reused) = execute(gate(&store, 111), selected.clone()).await;
        assert!(reused);
        assert_eq!(recovered, id);
        assert_eq!(*recovered_report, *report);
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        let graph_owner = gate(&store, 111);
        let MainFlowInputPreparation::Ready(graph_input) =
            graph_owner.prepare_input(selected.clone(), "dev".into(), None, deadline().into()).await.unwrap()
            else { panic!("graph owner should admit the exact authored input"); };
        assert!(graph_input.modules().is_some());
        let scalar_only = Arc::new(MainFlowCheckCoordinator::new(storage(&store),
            CheckOnly { calls: Arc::clone(&calls), policy: 111, local_graphs: false }));
        assert!(scalar_only.retain_independent_check(graph_input, deadline().into()).await.unwrap().is_none(),
            "a durable report must not bypass the current owner's input admission");
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        drop(graph_owner);
        drop(scalar_only);
        let (changed_policy, _, reused) = execute(gate(&store, 112), selected.clone()).await;
        assert!(!reused);
        assert_ne!(changed_policy, id);
        assert_eq!(calls.load(Ordering::SeqCst), 2);

        let file = project.0.join("main.w");
        let authored = fs::read_to_string(&file).unwrap();
        fs::write(&file, format!("{}\n", authored)).unwrap();
        select(&mut client, &store).await;
        let edited = client.acknowledged_build_source("app").unwrap().unwrap();
        assert_ne!(selected.root, edited.root);
        assert_eq!(store.withdraw_inactive_source_markers(&edited, &[selected.root]).await.unwrap(), Some(vec![selected.root]));
        assert!(store.snapshot(selected.root).unwrap().is_none());
        fs::write(&file, authored).unwrap();
        select(&mut client, &store).await;
        let readmitted = client.acknowledged_build_source("app").unwrap().unwrap();
        assert_eq!(readmitted.root, selected.root);
        let (_, _, reused) = execute(gate(&store, 111), readmitted).await;
        assert!(!reused);
        assert_eq!(calls.load(Ordering::SeqCst), 3);
        Arc::into_inner(store).unwrap().close().await.unwrap();
    });
}

#[cfg(target_os = "linux")]
#[test]
fn fixture_provider_resumes_only_authenticated_partial_support_after_reopening() {
    // This fixture exercises Dev6 custody, not Dev3 proof semantics. A cold
    // invocation emits an opaque continuation; a warm call relocates it to
    // the new authored root before producing a result.
    struct ContinuationFixture {
        cold: Arc<AtomicUsize>,
        warm: Arc<AtomicUsize>,
        epoch: u8,
        proof: u8,
    }

    impl EmbeddedMainFlowChecker for ContinuationFixture {
        type Report = String;
        fn semantic_epoch(&self) -> MainFlowSemanticEpoch { epoch(self.epoch) }
        fn partial_proof_context(&self, _: &MainFlowSourceInput) -> Option<wosy_daemon::MainFlowPartialProofContext> {
            use wosy_daemon::MainFlowPartialProofContext::{ExactRevision, Relocatable};
            let proof = NodeId([self.proof; 32]);
            Some(if self.epoch == 73 { ExactRevision(proof) } else { Relocatable(proof) })
        }
        fn encode_partial(&self, report: &String) -> Result<Option<Vec<u8>>, CheckError> {
            assert_eq!(report, "opaque state");
            Ok(Some(report.as_bytes().to_vec()))
        }
        fn decode_partial(&self, _: &MainFlowSourceInput, bytes: &[u8]) -> Result<Option<String>, CheckError> {
            assert_eq!(bytes, b"opaque state");
            Ok(Some("opaque state".into()))
        }
        fn evaluate_with_receipt(
            &self, input: &MainFlowSourceInput, previous: Option<&Self::Report>,
            _: &[Option<Vec<u8>>],
        ) -> Result<(MainFlowEvaluation<String>, bool, Vec<usize>), CheckError> {
            let result = self.evaluate(input, previous)?;
            let used = previous.is_some() && matches!(&result, MainFlowEvaluation::Complete(_));
            Ok((result, used, Vec::new()))
        }
        fn evaluate(&self, input: &MainFlowSourceInput, prior: Option<&String>)
            -> Result<MainFlowEvaluation<String>, CheckError> {
            if let Some(prior) = prior {
                assert_eq!(prior, "opaque state");
                self.warm.fetch_add(1, Ordering::SeqCst);
                Ok(MainFlowEvaluation::Complete(input.source().revision.clone()))
            } else {
                self.cold.fetch_add(1, Ordering::SeqCst);
                Ok(MainFlowEvaluation::Partial("opaque state".into()))
            }
        }
    }

    let other_project = project();
    let project = project();
    let path = project.0.join("check-partials-store");
    let cold = Arc::new(AtomicUsize::new(0));
    let warm = Arc::new(AtomicUsize::new(0));
    let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
    runtime.block_on(async {
        let mut client = client(&project.0);
        let gate = |store: &Arc<SourceStore>, epoch, proof| Arc::new(MainFlowCheckCoordinator::new(
            storage(store), ContinuationFixture { cold: Arc::clone(&cold), warm: Arc::clone(&warm), epoch, proof }));
        let execute = |owner: Arc<MainFlowCheckCoordinator<ContinuationFixture>>, source, profile: &'static str| async move {
            let MainFlowInputPreparation::Ready(input) = owner.prepare_input(source, profile.into(), None, deadline().into()).await.unwrap()
                else { panic!("fixture must admit selected source"); };
            let revision = input.source().revision.clone();
            let wosy_daemon::MainFlowCheck::Evaluated(report) = owner.check(input, deadline().into()).await.unwrap()
                else { panic!("fixture must evaluate"); };
            (report, revision)
        };

        let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
        select(&mut client, &store).await;
        let old = client.acknowledged_build_source("app").unwrap().unwrap();
        let (first, _) = execute(gate(&store, 71, 42), old.clone(), "dev").await;
        assert_eq!(first.completion(), MainFlowCheckCompletion::Partial);
        assert_eq!(first.origin(), MainFlowCheckOrigin::Derived);
        Arc::into_inner(store).unwrap().close().await.unwrap();

        let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
        let comment = INPUT.replace("café ☕", "relocated comment");
        fs::write(project.0.join("main.w"), &comment).unwrap();
        select(&mut client, &store).await;
        let edited = client.acknowledged_build_source("app").unwrap().unwrap();
        assert_ne!(old.root, edited.root);
        let (same, revision) = execute(gate(&store, 71, 42), edited.clone(), "dev").await;
        assert_eq!(same.completion(), MainFlowCheckCompletion::Complete);
        assert_eq!(same.origin(), MainFlowCheckOrigin::Resumed);
        assert_eq!(same.root(), edited.root);
        assert_eq!(same.report(), &revision);

        for (epoch, proof, profile) in [(72, 42, "dev"), (71, 43, "dev"), (71, 42, "wasm")] {
            let (result, _) = execute(gate(&store, epoch, proof), edited.clone(), profile).await;
            assert_eq!(result.completion(), MainFlowCheckCompletion::Partial);
            assert_eq!(result.origin(), MainFlowCheckOrigin::Derived);
        }

        fs::write(project.0.join("main.w"), comment.replace("\"first\"", "\"different effect\"")).unwrap();
        select(&mut client, &store).await;
        let executable_edit = client.acknowledged_build_source("app").unwrap().unwrap();
        let (changed, _) = execute(gate(&store, 71, 42), executable_edit.clone(), "dev").await;
        assert_eq!(changed.completion(), MainFlowCheckCompletion::Partial);
        assert_eq!(changed.origin(), MainFlowCheckOrigin::Derived);
        assert_eq!(cold.load(Ordering::SeqCst), 5);
        assert_eq!(warm.load(Ordering::SeqCst), 1);

        let (exact_seed, _) = execute(gate(&store, 73, 42), old.clone(), "dev").await;
        assert_eq!(exact_seed.origin(), MainFlowCheckOrigin::Derived);
        let (exact_same, _) = execute(gate(&store, 73, 42), old.clone(), "dev").await;
        assert_eq!(exact_same.origin(), MainFlowCheckOrigin::Resumed);
        let (exact_edited, _) = execute(gate(&store, 73, 42), edited, "dev").await;
        assert_eq!(exact_edited.origin(), MainFlowCheckOrigin::Derived,
            "same provider context cannot relocate exact-revision frames after an annotation edit");
        assert_eq!(exact_edited.completion(), MainFlowCheckCompletion::Partial);


        // Same provider epoch, proof, profile and executable input are not
        // sufficient to route another project's retained continuation.
        fs::write(other_project.0.join("main.w"),
            fs::read(project.0.join("main.w")).unwrap()).unwrap();
        let mut other_client = self::client(&other_project.0);
        select(&mut other_client, &store).await;
        let other = other_client.acknowledged_build_source("app").unwrap().unwrap();
        assert_ne!(other.project, executable_edit.project);
        assert_ne!(other.root, executable_edit.root);
        assert_eq!(store.snapshot(other.root).unwrap().unwrap().executable,
            store.snapshot(executable_edit.root).unwrap().unwrap().executable);
        let (cold_other, _) = execute(gate(&store, 71, 42), other.clone(), "dev").await;
        assert_eq!(cold_other.origin(), MainFlowCheckOrigin::Derived);
        assert_eq!(cold_other.completion(), MainFlowCheckCompletion::Partial);
        let (warm_other, revision) = execute(gate(&store, 71, 42), other.clone(), "dev").await;
        assert_eq!(warm_other.origin(), MainFlowCheckOrigin::Resumed);
        assert_eq!(warm_other.root(), other.root);
        assert_eq!(warm_other.report(), &revision);
        let (warm_original, _) = execute(gate(&store, 71, 42), executable_edit.clone(), "dev").await;
        assert_eq!(warm_original.origin(), MainFlowCheckOrigin::Resumed);
        assert_eq!(warm_original.root(), executable_edit.root);

        assert_eq!(store.withdraw_inactive_source_markers(&executable_edit, &[old.root]).await.unwrap(),
            Some(vec![old.root]));
        let exact = gate(&store, 73, 42);
        assert!(matches!(exact.prepare_input(old, "dev".into(), None, deadline().into()).await.unwrap(),
            MainFlowInputPreparation::Refused(MainFlowInputRefusal::SourceUnavailable)));
        let (new_revision, _) = execute(exact, executable_edit, "dev").await;
        assert_eq!(new_revision.origin(), MainFlowCheckOrigin::Derived);

    });
}

#[cfg(target_os = "linux")]
#[test]
fn fixture_module_continuation_batch_keeps_only_unaffected_dependency_closure() {
    struct ModuleFixture {
        invalid_batch: bool,
        ignore_partials: bool,
        claimed_indices: Option<Vec<usize>>,
    }
    impl EmbeddedMainFlowChecker for ModuleFixture {
        type Report = Vec<Option<Vec<u8>>>;
        fn semantic_epoch(&self) -> MainFlowSemanticEpoch { epoch(82) }
        fn accepts_local_graphs(&self) -> bool { true }
        fn partial_module_proofs(&self, input: &MainFlowSourceInput) -> Vec<(usize, NodeId)> {
            let modules = input.modules().expect("admitted fixture graph");
            ["left.w", "right.w"].into_iter().map(|name| {
                let index = modules.iter().position(|m| m.source().path == name)
                    .expect("fixture module");
                (index, NodeId([27; 32]))
            }).collect()
        }
        fn evaluate_with_module_partials(&self, _: &MainFlowSourceInput, _: Option<&Self::Report>,
            found: &[Option<Vec<u8>>]) -> Result<(MainFlowEvaluation<Self::Report>, Vec<usize>), CheckError> {
            let used = if let Some(claimed) = &self.claimed_indices { claimed.clone() }
            else if self.ignore_partials { Vec::new() } else {
                found.iter().enumerate().filter_map(|(i, value)| value.is_some().then_some(i)).collect()
            };
            Ok((MainFlowEvaluation::Partial(found.to_vec()), used))
        }
        fn encode_module_partials(&self, report: &Self::Report) -> Result<Vec<(usize, Vec<u8>)>, CheckError> {
            assert_eq!(report.len(), 2);
            if self.ignore_partials { return Ok(Vec::new()); }
            if self.invalid_batch {
                return Ok(vec![(0, vec![71]), (0, vec![72])]);
            }
            Ok(report.iter().enumerate().filter_map(|(index, found)|
                found.is_none().then(|| (index, vec![index as u8 + 41]))).collect())
        }
        fn evaluate(&self, _: &MainFlowSourceInput, _: Option<&Self::Report>)
            -> Result<MainFlowEvaluation<Self::Report>, CheckError> {
            panic!("fixture must use explicit subgraph custody")
        }
    }

    async fn execute(store: &Arc<SourceStore>, selection: wosy_protocol::BuildSourceSelection,
        profile: &str) -> (MainFlowCheckOrigin, Vec<Option<Vec<u8>>>) {
        let owner = Arc::new(MainFlowCheckCoordinator::new(storage(store), ModuleFixture { invalid_batch: false, ignore_partials: false, claimed_indices: None }));
        let MainFlowInputPreparation::Ready(input) =
            owner.prepare_input(selection, profile.into(), None, deadline().into()).await.unwrap()
            else { panic!("fixture graph should be selected"); };
        let wosy_daemon::MainFlowCheck::Evaluated(report) = owner.check(input, deadline().into()).await.unwrap()
            else { panic!("fixture should evaluate"); };
        assert_eq!(report.completion(), MainFlowCheckCompletion::Partial);
        (report.origin(), report.report().clone())
    }

    const CHILD_SOURCE: &str = "WOSY_DEV6_MODULE_CUSTODY_FIXTURE_PROJECT";
    let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
    if let Some(source) = std::env::var_os(CHILD_SOURCE) {
        let source = PathBuf::from(source);
        runtime.block_on(async {
            let client = client(&source);
            let store = Arc::new(SourceStore::open(&source.join("module-partial-store"), 8 << 20).unwrap());
            let second = client.acknowledged_build_source("app").unwrap().unwrap();
            let ignored = Arc::new(MainFlowCheckCoordinator::new(storage(&store),
                ModuleFixture { invalid_batch: false, ignore_partials: true, claimed_indices: None }));
            let MainFlowInputPreparation::Ready(input) =
                ignored.prepare_input(second.clone(), "dev".into(), None, deadline().into()).await.unwrap()
                else { panic!("fixture must admit the selected source"); };
            let wosy_daemon::MainFlowCheck::Evaluated(report) = ignored.check(input, deadline().into()).await.unwrap()
                else { panic!("fixture must evaluate"); };
            assert_eq!(report.report(), &vec![None, Some(vec![42])], "the provider was offered compatible bytes");
            assert_eq!(report.origin(), MainFlowCheckOrigin::Unconsumed, "offered bytes alone are not reuse");
            drop(ignored);
            // A provider cannot claim the invalidated left module, a
            // coordinate outside the roster, or the same live right
            // module twice. Reject before adopting any inherited row.
            for indices in [vec![0], vec![2], vec![1, 1]] {
                let invalid = Arc::new(MainFlowCheckCoordinator::new(storage(&store), ModuleFixture {
                    invalid_batch: false, ignore_partials: true, claimed_indices: Some(indices),
                }));
                let MainFlowInputPreparation::Ready(input) =
                    invalid.prepare_input(second.clone(), "dev".into(), None, deadline().into()).await.unwrap()
                    else { panic!("fixture must admit the selected source"); };
                assert!(matches!(invalid.check(input, deadline().into()).await, Err(error)
                    if error.to_string().contains("provider confirmed an invalid, missing or duplicate module partial")));
            }
            assert_eq!(execute(&store, second.clone(), "dev").await,
                (MainFlowCheckOrigin::Resumed, vec![None, Some(vec![42])]),
                "transitive leaf edit invalidates only left, although left source is unchanged");
            let reject = Arc::new(MainFlowCheckCoordinator::new(storage(&store),
                ModuleFixture { invalid_batch: true, ignore_partials: false, claimed_indices: None }));
            let MainFlowInputPreparation::Ready(wasm) =
                reject.prepare_input(second, "wasm".into(), None, deadline().into()).await.unwrap()
                else { panic!("WASI fixture must admit the selected source"); };
            assert!(matches!(reject.check(wasm, deadline().into()).await, Err(error)
                if error.to_string().contains("duplicate module continuation index")));
            // Only the disposable child exits, leaving the committed dev
            // module batch but no graceful store close or running cleanup.
            std::process::exit(81);
        });
        unreachable!();
    }

    let project = project();
    let source = &project.0;
    for (name, text) in [
        ("main.w", "%%start\nl = namespace app \"left.w\";\nr = namespace app \"right.w\";\ni32 x = l.answer;\ni32 y = r.answer;\n%%end\n"),
        ("left.w", "%%start\nd = namespace app \"leaf.w\";\ni32 answer = d.value;\n%%end\n"),
        ("right.w", "%%start\ni32 answer = 2;\n%%end\n"),
        ("leaf.w", "%%start\ni32 value = 1;\n%%end\n"),
    ] { fs::write(source.join(name), text).unwrap(); }
    let db = source.join("module-partial-store");
    let (first, second) = runtime.block_on(async {
        let mut client = client(source);

        let store = Arc::new(SourceStore::open(&db, 8 << 20).unwrap());
        select(&mut client, &store).await;
        let first = client.acknowledged_build_source("app").unwrap().unwrap();
        assert_eq!(execute(&store, first.clone(), "dev").await, (MainFlowCheckOrigin::Derived, vec![None, None]));
        Arc::into_inner(store).unwrap().close().await.unwrap();

        let store = Arc::new(SourceStore::open(&db, 8 << 20).unwrap());
        assert_eq!(execute(&store, first.clone(), "dev").await,
            (MainFlowCheckOrigin::Resumed, vec![Some(vec![41]), Some(vec![42])]),
            "both entries are durable after a single batch");
        let previous_left = fs::read(source.join("left.w")).unwrap();
        fs::write(source.join("leaf.w"), "%%start\ni32 value = 701;\n%%end\n").unwrap();
        assert_eq!(fs::read(source.join("left.w")).unwrap(), previous_left);
        select(&mut client, &store).await;
        let second = client.acknowledged_build_source("app").unwrap().unwrap();
        assert_ne!(second.root, first.root);
        // This durable pin protects the producing source until the child
        // has used and adopted its unchanged dependency's checkpoint.
        store.pin_source(first.root, "fixture-original").await.unwrap();
        assert_eq!(store.plan_source_retention(second.root, &[first.root], &[], 20_000).unwrap().candidate_roots, 0);
        Arc::into_inner(store).unwrap().close().await.unwrap();
        (first, second)
    });
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .env(CHILD_SOURCE, source)
        .args(["fixture_module_continuation_batch_keeps_only_unaffected_dependency_closure",
            "--exact", "--nocapture"]).output().unwrap();
    assert_eq!(child.status.code(), Some(81), "child process: {}", String::from_utf8_lossy(&child.stderr));
    runtime.block_on(async {
        let store = Arc::new(SourceStore::open(&db, 8 << 20).unwrap());
        assert_eq!(execute(&store, second.clone(), "wasm").await,
            (MainFlowCheckOrigin::Derived, vec![None, None]),
            "rejected WASI batch must be wholly absent after owner exit");
        assert!(store.withdraw_inactive_source_markers(&second, &[first.root]).await.unwrap().unwrap().is_empty());
        let before = store.plan_source_retention(second.root, &[first.root], &[], 20_000).unwrap();
        assert!(store.unpin_source(second.root, "fixture-original").await.unwrap());
        let lease = store.snapshot(first.root).unwrap().unwrap();
        let held = store.plan_source_retention(second.root, &[first.root], &[], 20_000).unwrap();
        assert_eq!((held.candidate_roots, held.active_read_roots), (0, 1));
        assert!(store.withdraw_inactive_source_markers(&second, &[first.root]).await.unwrap().is_none());
        drop(lease);
        let released = store.plan_source_retention(second.root, &[first.root], &[], 20_000).unwrap();
        assert_eq!((released.candidate_roots, released.active_read_roots), (1, 0));
        assert_ne!(before.protection_epoch, released.protection_epoch);
        assert_eq!(store.withdraw_inactive_source_markers(&second, &[first.root]).await.unwrap().unwrap(), vec![first.root]);
        assert!(store.snapshot(first.root).unwrap().is_none());
        let after = store.plan_source_retention(second.root, &[], &[], 20_000).unwrap();
        assert_eq!(released.nodes_visited - after.nodes_visited, released.candidate_only_nodes);
        Arc::into_inner(store).unwrap().close().await.unwrap();

        let store = Arc::new(SourceStore::open(&db, 8 << 20).unwrap());
        assert_eq!(execute(&store, second, "dev").await,
            (MainFlowCheckOrigin::Resumed, vec![Some(vec![41]), Some(vec![42])]),
            "the continued branch remains reachable under the selected root after producer retirement");
        Arc::into_inner(store).unwrap().close().await.unwrap();
    });
}

#[cfg(target_os = "linux")]
#[test]
fn partial_batch_is_not_visible_while_collecting_or_after_epoch_abort() {
    use wosy_daemon::MainFlowCheck;
    type Report = (bool, Vec<Option<Vec<u8>>>);
    struct BatchFixture {
        policy: Arc<AtomicUsize>,
        mode: Mode,
    }
    enum Mode {
        Pause(std::sync::Mutex<std::sync::mpsc::Receiver<()>>, Arc<tokio::sync::Notify>),
        PauseRead(std::sync::Mutex<std::sync::mpsc::Receiver<()>>, Arc<tokio::sync::Notify>),
        InvalidBatch,
        Write,
        Replace,
        Read,
    }
    impl EmbeddedMainFlowChecker for BatchFixture {
        type Report = Report;
        fn semantic_epoch(&self) -> MainFlowSemanticEpoch { epoch(self.policy.load(Ordering::SeqCst) as u8) }
        fn accepts_local_graphs(&self) -> bool { true }
        fn partial_proof_context(&self, _: &MainFlowSourceInput) -> Option<wosy_daemon::MainFlowPartialProofContext> {
            Some(wosy_daemon::MainFlowPartialProofContext::Relocatable(NodeId([13; 32])))
        }
        fn partial_module_proofs(&self, input: &MainFlowSourceInput) -> Vec<(usize, NodeId)> {
            assert_eq!(input.modules().unwrap().len(), 2);
            vec![(1, NodeId([14; 32]))]
        }
        fn decode_partial(&self, _: &MainFlowSourceInput, bytes: &[u8]) -> Result<Option<Report>, CheckError> {
            assert!(bytes == b"coarse" || bytes == b"replacement coarse");
            if let Mode::PauseRead(release, entered) = &self.mode {
                assert_eq!(bytes, b"coarse");
                entered.notify_one();
                release.lock().unwrap().recv_timeout(Duration::from_secs(5))?;
            }
            Ok(Some((true, Vec::new())))
        }
        fn encode_partial(&self, _: &Report) -> Result<Option<Vec<u8>>, CheckError> {
            Ok(match self.mode {
                Mode::Read | Mode::PauseRead(..) => None,
                Mode::Replace => Some(b"replacement coarse".to_vec()),
                _ => Some(b"coarse".to_vec()),
            })
        }
        fn encode_module_partials(&self, _: &Report) -> Result<Vec<(usize, Vec<u8>)>, CheckError> {
            match &self.mode {
                Mode::Pause(release, entered) => {
                    entered.notify_one();
                    release.lock().unwrap().recv_timeout(Duration::from_secs(5))?;
                    Ok(vec![(0, b"module".to_vec())])
                }
                Mode::InvalidBatch => Ok(vec![(0, b"module".to_vec()), (0, b"duplicate".to_vec())]),
                Mode::Write => Ok(vec![(0, b"module".to_vec())]),
                Mode::Replace => Ok(vec![(0, b"replacement module".to_vec())]),
                Mode::Read | Mode::PauseRead(..) => Ok(Vec::new()),
            }
        }
        fn evaluate(&self, _: &MainFlowSourceInput, _: Option<&Report>) -> Result<MainFlowEvaluation<Report>, CheckError> {
            panic!("fixture must observe the combined batch")
        }
        fn evaluate_with_module_partials(&self, _: &MainFlowSourceInput, prior: Option<&Report>,
            entries: &[Option<Vec<u8>>]) -> Result<(MainFlowEvaluation<Report>, Vec<usize>), CheckError> {
            let used = entries.iter().enumerate().filter_map(|(i, value)| value.is_some().then_some(i)).collect();
            Ok((MainFlowEvaluation::Partial((prior.is_some(), entries.to_vec())), used))
        }
    }

    let project = project();
    fs::write(project.0.join("main.w"), "%%start\nd = namespace app \"dependency.w\";\ni32 x = d.value;\n%%end\n").unwrap();
    fs::write(project.0.join("dependency.w"), "%%start\ni32 value = 1;\n%%end\n").unwrap();
    let path = project.0.join("atomic-batch-store");
    let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
    runtime.block_on(async {
        let mut client = client(&project.0);
        let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
        select(&mut client, &store).await;
        let source = client.acknowledged_build_source("app").unwrap().unwrap();
        let policy = Arc::new(AtomicUsize::new(71));
        let coordinator = |store: &Arc<SourceStore>, policy: &Arc<AtomicUsize>, mode| {
            Arc::new(MainFlowCheckCoordinator::new(storage(store),
                BatchFixture { policy: Arc::clone(policy), mode }))
        };
        let prepared = |owner: Arc<MainFlowCheckCoordinator<BatchFixture>>, source, profile: &'static str| async move {
            let MainFlowInputPreparation::Ready(input) = owner.prepare_input(source, profile.into(), None, deadline().into()).await.unwrap()
                else { panic!("batch fixture source was refused"); };
            input
        };
        let check = |owner: Arc<MainFlowCheckCoordinator<BatchFixture>>, source| async move {
            let input = prepared(Arc::clone(&owner), source, "dev").await;
            owner.check(input, deadline().into()).await
        };
        let cold = |outcome: MainFlowCheck<Report>| {
            let MainFlowCheck::Evaluated(report) = outcome else { panic!("fixture was not evaluated"); };
            assert_eq!(report.origin(), MainFlowCheckOrigin::Derived);
            assert_eq!(report.report(), &(false, vec![None]));
        };
        let mixed = coordinator(&store, &policy, Mode::InvalidBatch);
        assert!(matches!(check(mixed, source.clone()).await, Err(error)
            if error.to_string().contains("duplicate module continuation index")));
        cold(check(coordinator(&store, &policy, Mode::Read), source.clone()).await.unwrap());

        let entered = Arc::new(tokio::sync::Notify::new());
        let (release, receive) = std::sync::mpsc::channel();
        let writer = coordinator(&store, &policy, Mode::Pause(std::sync::Mutex::new(receive), Arc::clone(&entered)));
        let first = prepared(Arc::clone(&writer), source.clone(), "dev").await;
        let other = prepared(Arc::clone(&writer), source.clone(), "wasm").await;
        let active = {
            let writer = Arc::clone(&writer);
            tokio::spawn(async move { writer.check(first, deadline().into()).await })
        };
        tokio::time::timeout(Duration::from_secs(5), entered.notified()).await.unwrap();
        cold(check(coordinator(&store, &policy, Mode::Read), source.clone()).await.unwrap());
        policy.store(72, Ordering::SeqCst);
        assert!(matches!(writer.check(other, deadline().into()).await.unwrap(), MainFlowCheck::Unavailable));
        policy.store(71, Ordering::SeqCst);
        release.send(()).unwrap();
        assert!(matches!(active.await.unwrap().unwrap(), MainFlowCheck::Unavailable));
        drop(writer);

        Arc::into_inner(store).unwrap().close().await.unwrap();
        let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
        cold(check(coordinator(&store, &policy, Mode::Read), source.clone()).await.unwrap());
        cold(check(coordinator(&store, &policy, Mode::Write), source.clone()).await.unwrap());
        let MainFlowCheck::Evaluated(hit) =
            check(coordinator(&store, &policy, Mode::Read), source.clone()).await.unwrap()
            else { panic!("committed batch should resume"); };
        assert_eq!(hit.origin(), MainFlowCheckOrigin::Resumed);
        assert_eq!(hit.report(), &(true, vec![Some(b"module".to_vec())]));

        // The reader decodes the old coarse bytes while a different,
        // live coordinator commits new coarse and module bytes. Reading
        // scopes in separate transactions would return a mixed batch.
        let entered = Arc::new(tokio::sync::Notify::new());
        let (release, receive) = std::sync::mpsc::channel();
        let reader = coordinator(&store, &policy, Mode::PauseRead(std::sync::Mutex::new(receive), Arc::clone(&entered)));
        let reading = prepared(Arc::clone(&reader), source.clone(), "dev").await;
        let parked = tokio::spawn(async move { reader.check(reading, deadline().into()).await });
        tokio::time::timeout(Duration::from_secs(5), entered.notified()).await.unwrap();
        check(coordinator(&store, &policy, Mode::Replace), source.clone()).await.unwrap();
        release.send(()).unwrap();
        let MainFlowCheck::Evaluated(old) = parked.await.unwrap().unwrap()
            else { panic!("parked reader must finish"); };
        assert_eq!(old.report(), &(true, vec![Some(b"module".to_vec())]));
        let MainFlowCheck::Evaluated(new) = check(coordinator(&store, &policy, Mode::Read), source).await.unwrap()
            else { panic!("fresh reader must see replacement batch"); };
        assert_eq!(new.report(), &(true, vec![Some(b"replacement module".to_vec())]));
        Arc::into_inner(store).unwrap().close().await.unwrap();
    });
}

#[cfg(target_os = "linux")]
#[test]
fn shared_source_store_interns_executables_without_sharing_workspace_authority() {
    // Validate the single-tree prerequisite for a persistent daemon. These
    // are two independent SQLite clients and one in-process store, not a
    // listener or two processes claiming shared daemon ownership.
    let first = project();
    let second = project();
    let storage = project();
    let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
    runtime.block_on(async {
        use wosy_cli::local_build_daemon::establish_local_build_source;
        let path = storage.0.join("shared-source-store");
        let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
        let mut left = client(&first.0);
        let mut right = client(&second.0);

        assert!(establish_local_build_source(&mut left, &store, "app").await.unwrap());
        let selected_left = left.acknowledged_build_source("app").unwrap().unwrap();
        assert!(right.acknowledged_build_source("app").unwrap().is_none());
        assert!(establish_local_build_source(&mut right, &store, "app").await.unwrap());
        let selected_right = right.acknowledged_build_source("app").unwrap().unwrap();
        assert_ne!(selected_left.project, selected_right.project);
        assert_ne!(selected_left.root, selected_right.root);
        let executable = {
            let left = store.snapshot(selected_left.root).unwrap().unwrap();
            let right = store.snapshot(selected_right.root).unwrap().unwrap();
            assert_eq!(left.executable, right.executable, "canonical executable reused across workspace owners");
            left.executable
        };

        for selected in [&selected_left, &selected_right] {
            let MainFlowInputPreparation::Ready(input) =
                store.prepare_common_main_flow_source(selected, "dev", None).unwrap()
                else { panic!("each owner can select its own authored root"); };
            assert_eq!(input.selection().project, selected.project);
        }
        let forged = wosy_protocol::BuildSourceSelection {
            root: selected_right.root, ..selected_left.clone()
        };
        assert!(matches!(store.prepare_common_main_flow_source(&forged, "dev", None).unwrap(),
            MainFlowInputPreparation::Refused(MainFlowInputRefusal::SourceUnavailable)));
        assert!(store.withdraw_inactive_source_markers(&selected_left, &[selected_right.root]).await.is_err());

        fs::write(first.0.join("main.w"), INPUT.replace("first", "only left changed")).unwrap();
        assert!(establish_local_build_source(&mut left, &store, "app").await.unwrap());
        let modified = left.acknowledged_build_source("app").unwrap().unwrap();
        assert_ne!(modified.root, selected_left.root);
        assert_eq!(right.acknowledged_build_source("app").unwrap().unwrap(), selected_right);
        assert_ne!(store.snapshot(modified.root).unwrap().unwrap().executable, executable);
        assert_eq!(store.snapshot(selected_right.root).unwrap().unwrap().executable, executable);
        Arc::into_inner(store).unwrap().close().await.unwrap();

        let recovered = SourceStore::open(&path, 8 << 20).unwrap();
        assert!(recovered.snapshot(modified.root).unwrap().is_some());
        assert_eq!(recovered.snapshot(selected_right.root).unwrap().unwrap().executable, executable);
        recovered.close().await.unwrap();
    });
}

#[cfg(target_os = "linux")]
#[test]
fn framed_prepare_delta_never_selects_a_workspace_or_acknowledges_a_forged_reply() {
    use tokio::net::UnixStream;
    use wosy_cli::source_state::PendingBasePublication;
    use wosy_daemon::BaseCstAdmissionLimits;
    use wosy_protocol::{encode_session_frame, write_encoded_session_frame, BuildSessionCommandId,
        PrepareBaseDeltaOutcome, PrepareBaseDeltaReply, PrepareBaseDeltaRequest, SessionFrameReader,
        PREPARE_BASE_DELTA_VERSION};

    let workspace = project();
    let outside = project();
    let limits = || BaseCstAdmissionLimits {
        records: usize::MAX, record_bytes: usize::MAX, graph_edges: usize::MAX,
        expanded_record_bytes: usize::MAX, cst_occurrences: usize::MAX, cst_depth: usize::MAX,
        authored_bytes: usize::MAX,
    };
    let window = Duration::from_secs(5);
    tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap().block_on(async {
        let store = Arc::new(SourceStore::open(&outside.0.join("fixture-daemon"), 8 << 20).unwrap());
        let mut cli = client(&workspace.0);
        select(&mut cli, &store).await;
        let old = cli.acknowledged_build_source("app").unwrap().unwrap();
        fs::write(workspace.0.join("main.w"), INPUT.replace("first", "framed update")).unwrap();
        let edit = cli.stage("app").unwrap();
        let pending = edit.pending.unwrap();
        assert!(store.snapshot(edit.root).unwrap().is_none());

        // Use the actual compiler frames over connected Linux sockets. The
        // fixture explicitly grants the server scope, not the peer's payload.
        let (client, server) = UnixStream::pair().unwrap();
        let worker = storage(&store);
        let foreign = wosy_protocol::BuildSourceSelection {
            project: outside.0.to_str().unwrap().into(), ..old.clone()
        };
        let (reply, served) = tokio::join!(
            cli.publish_pending_base_over_selected_connection("app", pending, client, BuildSessionCommandId(7), window),
            worker.serve_selected_prepare_base_delta(server, foreign, limits(), window));
        assert!(served.is_err() || matches!(reply, Ok(PendingBasePublication::PredecessorMissing)));
        assert!(!matches!(reply, Ok(PendingBasePublication::Applied(_))));
        assert_eq!(cli.acknowledged_build_source("app").unwrap().unwrap(), old);
        assert!(store.snapshot(edit.root).unwrap().is_none());

        let (client, mut server) = UnixStream::pair().unwrap();
        let forge = async move {
            let request = SessionFrameReader::default().read::<_, PrepareBaseDeltaRequest>(&mut server).await.unwrap().unwrap();
            let mut cut = request.cut();
            cut.id = BuildSessionCommandId(cut.id.0 + 1);
            let bytes = encode_session_frame(&PrepareBaseDeltaReply {
                version: PREPARE_BASE_DELTA_VERSION, cut,
                outcome: PrepareBaseDeltaOutcome::Prepared {
                    validated_files: 0, written_records: 0, already_present: true, conflicts: 0,
                },
            }).unwrap();
            assert!(write_encoded_session_frame(&mut server, &bytes, || true).await.unwrap());
        };
        let (reply, ()) = tokio::join!(
            cli.publish_pending_base_over_selected_connection("app", pending, client, BuildSessionCommandId(8), window),
            forge);
        assert!(matches!(reply, Err(error) if error.to_string().contains("differs from pending source cut")));
        assert_eq!(cli.acknowledged_build_source("app").unwrap().unwrap(), old);
        assert!(store.snapshot(edit.root).unwrap().is_none());

        let (client, server) = UnixStream::pair().unwrap();
        let (reply, served) = tokio::join!(
            cli.publish_pending_base_over_selected_connection("app", pending, client, BuildSessionCommandId(9), window),
            worker.serve_selected_prepare_base_delta(server, old.clone(), limits(), window));
        served.unwrap();
        assert!(matches!(reply, Ok(PendingBasePublication::Applied(receipt)) if receipt.binding.proposed == edit.root));
        assert_eq!(cli.acknowledged_build_source("app").unwrap().unwrap().root, edit.root);
        assert!(store.snapshot(edit.root).unwrap().is_some());
        let current = cli.acknowledged_build_source("app").unwrap().unwrap();
        fs::write(workspace.0.join("main.w"), INPUT.replace("first", "committed but not selected")).unwrap();
        let old_attempt = cli.stage("app").unwrap();
        let attempt = old_attempt.pending.unwrap();

        // An authenticated predecessor absent from the daemon returns a
        // correlated replay request, not an acknowledgement or a command
        // that implicitly lets this peer publish any other root.
        let empty = Arc::new(SourceStore::open(&outside.0.join("fixture-empty"), 8 << 20).unwrap());
        let empty_owner = storage(&empty);
        let (client_side, server_side) = UnixStream::pair().unwrap();
        let (reply, served) = tokio::join!(
            cli.publish_pending_base_over_selected_connection("app", attempt, client_side, BuildSessionCommandId(10), window),
            empty_owner.serve_selected_prepare_base_delta(server_side, current.clone(), limits(), window));
        served.unwrap();
        assert!(matches!(reply, Ok(PendingBasePublication::PredecessorMissing)));
        assert!(empty.snapshot(old_attempt.root).unwrap().is_none());
        assert_eq!(cli.acknowledged_build_source("app").unwrap().unwrap(), current);
        drop(empty_owner);
        Arc::into_inner(empty).unwrap().close().await.unwrap();

        let (client_side, mut response_relay) = UnixStream::pair().unwrap();
        let (mut request_relay, server_side) = UnixStream::pair().unwrap();
        let mut concurrent = self::client(&workspace.0);
        let relay = async {
            let frame = SessionFrameReader::default()
                .read::<_, PrepareBaseDeltaRequest>(&mut response_relay).await.unwrap().unwrap();
            let frame = encode_session_frame(&frame).unwrap();
            assert!(write_encoded_session_frame(&mut request_relay, &frame, || true).await.unwrap());
            let response = SessionFrameReader::default()
                .read::<_, PrepareBaseDeltaReply>(&mut request_relay).await.unwrap().unwrap();
            assert!(matches!(response.outcome, PrepareBaseDeltaOutcome::Prepared { .. }));
            // Changing the local pending attempt after daemon commit but
            // before receipt delivery must not apply even a genuine reply.
            assert!(store.snapshot(old_attempt.root).unwrap().is_some());
            assert_eq!(concurrent.acknowledged_build_source("app").unwrap().unwrap(), current);
            assert!(concurrent.abandon("app", attempt).unwrap());
            fs::write(workspace.0.join("main.w"), INPUT.replace("first", "newer pending attempt")).unwrap();
            let newer = concurrent.stage("app").unwrap();
            assert_ne!(newer.root, old_attempt.root);
            let frame = encode_session_frame(&response).unwrap();
            assert!(write_encoded_session_frame(&mut response_relay, &frame, || true).await.unwrap());
        };
        let (stale, served, ()) = tokio::join!(
            cli.publish_pending_base_over_selected_connection("app", attempt, client_side, BuildSessionCommandId(11), window),
            worker.serve_selected_prepare_base_delta(server_side, current.clone(), limits(), window),
            relay);
        served.unwrap();
        assert!(matches!(stale, Ok(PendingBasePublication::StaleAttempt)));
        assert_eq!(cli.acknowledged_build_source("app").unwrap().unwrap(), current);
        drop(worker);
        Arc::into_inner(store).unwrap().close().await.unwrap();
    });
}

#[cfg(target_os = "linux")]
#[test]
fn diagnostic_job_requires_exact_current_lease_and_fresh_admission_after_owner_restart() {
    let workspace = project();
    let path = workspace.0.join("diagnostic-job-store");
    let time = Duration::from_secs(10);
    tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap().block_on(async {
        let mut cli = client(&workspace.0);
        let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
        select(&mut cli, &store).await;
        let selected = cli.acknowledged_build_source("app").unwrap().unwrap();
        let worker = storage(&store);
        let owner = worker.open_build_diagnostics(selected.clone(), time).await.unwrap().unwrap();
        let other = worker.open_build_diagnostics(selected.clone(), time).await.unwrap().unwrap();
        assert!(owner.begin_diagnostic_job("wrong-profile".into()).await.unwrap().is_none());

        let wrong_release = owner.begin_diagnostic_job("dev".into()).await.unwrap().unwrap();
        assert_eq!(wrong_release.source_root(), selected.root);
        assert_eq!(wrong_release.profile(), "dev");
        let epoch = wrong_release.owner_epoch();
        assert!(owner.begin_diagnostic_job("dev".into()).await.unwrap().is_none());
        assert!(!other.release_diagnostic_job(wrong_release).await.unwrap());
        assert!(owner.begin_diagnostic_job("dev".into()).await.unwrap().is_none());

        let complete = other.begin_diagnostic_job("wasm".into()).await.unwrap().unwrap();
        assert_eq!(complete.owner_epoch(), epoch);
        assert!(other.release_diagnostic_job(complete).await.unwrap());
        let abandoned = other.begin_diagnostic_job("wasm".into()).await.unwrap().unwrap();
        owner.release();
        other.release();
        drop(worker);
        Arc::into_inner(store).unwrap().close().await.unwrap();

        let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
        let worker = storage(&store);
        let live = worker.open_build_diagnostics(selected.clone(), time).await.unwrap().unwrap();
        assert!(!live.release_diagnostic_job(abandoned).await.unwrap());
        let new = live.begin_diagnostic_job("dev".into()).await.unwrap().unwrap();
        assert_eq!(new.source_root(), selected.root);
        assert!(new.owner_epoch() > epoch, "a new owner does not inherit old lease ordinals");
        let request = || wosy_protocol::BuildDiagnosticRequest::BuildDiagnostics {
            version: wosy_protocol::BUILD_DIAGNOSTIC_VERSION,
            profile: "dev".into(),
        };
        let duplicate = live.dispatch(request()).await.unwrap_err();
        assert!(matches!(duplicate.downcast_ref::<wosy_daemon::StorageAdmissionError>(),
            Some(wosy_daemon::StorageAdmissionError::Busy)));
        assert!(live.begin_diagnostic_job("dev".into()).await.unwrap().is_none(),
            "the duplicate may not clear the running owner's row");
        assert!(live.release_diagnostic_job(new).await.unwrap());
        let first = live.dispatch(request()).await.unwrap();
        let second = live.dispatch(request()).await.unwrap();
        let receipt = |response| {
            let wosy_protocol::BuildDiagnosticResponse::BuildDiagnostics {
                source_root, profile, receipt, diagnostics, ..
            } = response;
            assert_eq!(source_root, selected.root);
            assert_eq!(profile, "dev");
            (receipt, diagnostics)
        };
        assert_eq!(receipt(first), receipt(second), "existing canonical diagnostic receipt is unchanged");
        let after = live.begin_diagnostic_job("dev".into()).await.unwrap()
            .expect("successful canonical dispatch released its job row");
        assert!(live.release_diagnostic_job(after).await.unwrap());

        let expired = worker.open_build_diagnostics(selected, Duration::from_micros(500)).await.unwrap().unwrap();
        tokio::time::sleep(Duration::from_millis(2)).await;
        let rejected = expired.dispatch(request()).await.unwrap_err();
        assert!(rejected.to_string().contains("expired"));
        expired.release();
        live.release();
        drop(worker);
        Arc::into_inner(store).unwrap().close().await.unwrap();
    });
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "writes the explicit temporary fixture consumed by daemon restart tests"]
fn seed_selected_cst_for_daemon_recovery_fixture() {
    let fixture = PathBuf::from(std::env::var_os("WOSY_RECOVERY_FIXTURE_DIR").expect("disposable fixture"));
    assert!(fixture.starts_with(std::env::temp_dir()));
    let workspace = fixture.join("project");
    let destination = fixture.join("catalog");
    assert!(!destination.exists(), "fixture must not overwrite an existing store");
    let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
    runtime.block_on(async {
        let mut client = client(&workspace);
        let store = SourceStore::open(&destination, 8 << 20).unwrap();
        select(&mut client, &store).await;
        let selected = client.acknowledged_build_source("app").unwrap().unwrap();
        assert!(store.snapshot(selected.root).unwrap().is_some());
        println!("RECOVERY_FIXTURE_ROOT={}", selected.root.hex());
        store.close().await.unwrap();
    });
}

#[cfg(target_os = "linux")]
#[test]
fn diagnostic_owner_recovers_after_unclean_exit_without_reusing_lease_epoch() {
    const CHILD: &str = "WOSY_TEST_DISPOSABLE_DIAGNOSTIC_EXIT";
    const EXIT_AFTER_ADMISSION: i32 = 79;
    let runtime = || tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
    let time = Duration::from_secs(10);
    if let Some(path) = std::env::var_os(CHILD).map(PathBuf::from) {
        runtime().block_on(async {
            let client = client(&path);
            let selected = client.acknowledged_build_source("app").unwrap().unwrap();
            let store = Arc::new(SourceStore::open(&path.join("store"), 8 << 20).unwrap());
            let worker = storage(&store);
            let session = worker.open_build_diagnostics(selected, time).await.unwrap().unwrap();
            let job = session.begin_diagnostic_job("dev".into()).await.unwrap().unwrap();
            assert!(session.begin_diagnostic_job("dev".into()).await.unwrap().is_none());
            fs::write(path.join("owner-epoch"), job.owner_epoch().to_string()).unwrap();
            // This test child owns only the disposable store. Skip all Rust
            // destructors, including session release and graceful tree close.
            std::process::exit(EXIT_AFTER_ADMISSION);
        });
        unreachable!();
    }

    let workspace = project();
    let path = workspace.0.join("store");
    let selected = runtime().block_on(async {
        let mut cli = client(&workspace.0);
        let store = SourceStore::open(&path, 8 << 20).unwrap();
        select(&mut cli, &store).await;
        let selected = cli.acknowledged_build_source("app").unwrap().unwrap();
        store.close().await.unwrap();
        selected
    });
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "diagnostic_owner_recovers_after_unclean_exit_without_reusing_lease_epoch"])
        .env(CHILD, &workspace.0).output().unwrap();
    assert_eq!(child.status.code(), Some(EXIT_AFTER_ADMISSION),
        "child did not reach the committed admission: {}", String::from_utf8_lossy(&child.stderr));
    let previous: u64 = fs::read_to_string(workspace.0.join("owner-epoch")).unwrap().parse().unwrap();

    runtime().block_on(async {
        let store = Arc::new(SourceStore::open(&path, 8 << 20).unwrap());
        let worker = storage(&store);
        let session = worker.open_build_diagnostics(selected.clone(), time).await.unwrap().unwrap();
        let job = session.begin_diagnostic_job("dev".into()).await.unwrap().unwrap();
        assert_eq!(job.source_root(), selected.root);
        assert_eq!(job.owner_epoch(), previous + 1);
        assert!(session.release_diagnostic_job(job).await.unwrap());
        session.release();
        drop(worker);
        Arc::into_inner(store).unwrap().close().await.unwrap();
    });
    assert!(!workspace.0.join(".wosy/artifacts").exists());
}

#[cfg(target_os = "linux")]
#[test]
fn rooted_compiler_analysis_reuses_exact_dependency_closure_after_reopen() {
    use wosy_daemon::BuildAnalysisOrigin;
    let workspace = project();
    for (file, source) in [
        ("main.w", "%%start\nd = namespace app \"dependency.w\";\ni32 x = d.value;\n%%end\n"),
        ("dependency.w", "%%start\nl = namespace app \"leaf.w\";\ni32 value = l.value;\n%%end\n"),
        ("leaf.w", "%%start\ni32 value = 7;\n%%end\n"),
    ] {
        fs::write(workspace.0.join(file), source).unwrap();
    }
    let path = workspace.0.join("internal-analysis");
    tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap().block_on(async {
        let mut client = client(&workspace.0);
        let store = SourceStore::open(&path, 8 << 20).unwrap();
        select(&mut client, &store).await;
        let initial = client.acknowledged_build_source("app").unwrap().unwrap();
        let cold = {
            let prepared = store.rooted_prepared_project(initial.root, "dev").await.unwrap().unwrap();
            let declared = prepared.declarations();
            assert_eq!((declared.report.modules_derived, declared.report.bodies_derived), (3, 3));
            prepared.build_analysis().await.unwrap()
        };
        assert_eq!(cold.origin, BuildAnalysisOrigin::Derived);
        assert!(cold.receipt_written);
        store.close().await.unwrap();

        let store = SourceStore::open(&path, 8 << 20).unwrap();
        let (warm, original_bodies) = {
            let prepared = store.rooted_prepared_project(initial.root, "dev").await.unwrap().unwrap();
            let declared = prepared.declarations();
            assert_eq!((declared.report.modules_reused, declared.report.bodies_derived), (3, 0));
            let bodies = declared.modules().iter().map(|module| (module.key.path.as_path().to_str().unwrap().to_owned(), module.body))
                .collect::<std::collections::BTreeMap<_, _>>();
            (prepared.build_analysis().await.unwrap(), bodies)
        };
        assert_eq!(warm.origin, BuildAnalysisOrigin::Stored);
        assert_eq!(warm.key, cold.key);
        assert_eq!(warm.diagnostics, cold.diagnostics);
        assert!(!warm.receipt_written);

        // Target-independent front-end bodies are shared, while the rooted
        // analysis receipt must distinguish the selected layout and profile.
        {
            let alternate = store.rooted_prepared_project(initial.root, "wasm").await.unwrap().unwrap();
            let declared = alternate.declarations();
            assert_eq!((declared.report.modules_reused, declared.report.bodies_derived), (3, 0));
            assert!(declared.modules().iter().all(|module|
                module.body == original_bodies[module.key.path.as_path().to_str().unwrap()]));
            let alternate = alternate.build_analysis().await.unwrap();
            assert_eq!(alternate.origin, BuildAnalysisOrigin::Derived);
            assert_ne!(alternate.key, cold.key);
            assert!(alternate.receipt_written);
        }

        fs::write(workspace.0.join("leaf.w"), "%%start\ni32 value = 91;\n%%end\n").unwrap();
        select(&mut client, &store).await;
        let changed = client.acknowledged_build_source("app").unwrap().unwrap();
        assert_ne!(changed.root, initial.root);
        let after_edit = {
            let prepared = store.rooted_prepared_project(changed.root, "dev").await.unwrap().unwrap();
            let declared = prepared.declarations();
            assert_eq!(declared.report.bodies_derived, 1, "only the changed module body may be derived");
            assert_eq!(declared.modules().len(), original_bodies.len());
            for module in declared.modules() {
                let path = module.key.path.as_path().to_str().unwrap();
                assert_eq!(module.body == original_bodies[path], path != "leaf.w", "{path}");
            }
            prepared.build_analysis().await.unwrap()
        };
        assert_eq!(after_edit.origin, BuildAnalysisOrigin::Derived);
        assert_ne!(after_edit.key, cold.key);
        assert!(after_edit.receipt_written);
        store.close().await.unwrap();
    });
    assert!(!workspace.0.join(".wosy/artifacts").exists());
}

// Common CLI persistence over real official provider processes. The parent
// and every Check owner use separate OS processes; no fixture evaluator.
#[cfg(target_os = "linux")]
#[test]
#[ignore = "requires exact patched official Dev3 provider binary and hash"]
fn official_provider_three_processes() {
    let main = "%%start\nlib = namespace app \"library.w\";\n%%end\n";
    let leaf = |ok| format!("%%start\ncore.require({ok}, {{ .stdout = \"changed\"; .stderr = \"\"; .code = 19; .files = []; }});\n%%end\n");
    provider_three_processes(main, leaf);
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "requires exact patched official Dev3 provider binary and hash"]
fn official_provider_callable_three_processes() {
    let main = "%%start\nlib = namespace app \"library.w\";\nlib.check_value(7);\n%%end\n";
    let leaf = |ok| {
        let gate = if ok { 7 } else { 8 };
        format!("%%start\nunit(i8) check_value = fn(entry) {{\ncore.require(entry == {gate}, {{ .stdout = \"changed\"; .stderr = \"\"; .code = 19; .files = []; }});\n}};\n%%end\n")
    };
    provider_three_processes(main, leaf);
}

#[cfg(target_os = "linux")]
fn provider_three_processes(main: &str, leaf: impl Fn(bool) -> String) {
    let path = std::env::var("WOSY_OFFICIAL_CHECK_PROVIDER").unwrap();
    let hash = std::env::var("WOSY_OFFICIAL_CHECK_PROVIDER_BLAKE3").unwrap();
    let exe = std::env::current_exe().unwrap();
    for profile in ["dev", "wasm"] {
        let scratch = project();
        let root = &scratch.0;
        fs::write(root.join("main.w"), main).unwrap();
        fs::write(root.join("library.w"), leaf(true)).unwrap();
        let mut processes = std::collections::BTreeSet::new();
        let mut run = |root: &Path| {
            let child = std::process::Command::new(&exe)
                .args(["--ignored", "--exact", "official_provider_child", "--nocapture"])
                .env("WOSY_CHECK_OWNER_ROOT", root)
                .env("WOSY_CHECK_OWNER_PROFILE", profile)
                .env("WOSY_OFFICIAL_CHECK_PROVIDER", &path)
                .env("WOSY_OFFICIAL_CHECK_PROVIDER_BLAKE3", &hash)
                .stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn();
            let child = child.expect("start fresh Check owner");
            assert!(processes.insert(child.id()));
            let result = child.wait_with_output().unwrap();
            assert!(result.status.success(), "{result:?}");
            String::from_utf8(result.stdout).unwrap()
        };
        let a = run(root);
        assert!(a.contains("status: 0, origin: Derived"), "{a}");
        let b = run(root);
        assert!(b.contains("status: 0, origin: Resumed"), "{b}");
        let receipt = |s: &str| s.lines().find(|l| l.contains("; output=")).unwrap().to_owned();
        assert_eq!(receipt(&a).replace("Derived", "Resumed"), receipt(&b), "resumed result differs from initial result");
        fs::write(root.join("library.w"), leaf(false)).unwrap();
        let c = run(root);
        assert!(c.contains("status: 19, origin: Derived") && c.contains("output=changed"), "{c}");
        let fresh = project();
        fs::write(fresh.0.join("main.w"), main).unwrap();
        fs::write(fresh.0.join("library.w"), leaf(false)).unwrap();
        let cold = run(&fresh.0);
        assert_eq!(receipt(&c), receipt(&cold), "edited warm project differs from independent cold project");
        assert_eq!(fs::read_to_string(root.join("main.w")).unwrap(), main);
    }
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "requires the exact official Dev3 provider binary"]
fn official_provider_rejects_wrong_image_pin() {
    let path = std::env::var_os("WOSY_OFFICIAL_CHECK_PROVIDER").unwrap();
    let root = project();
    let main = "%%start\nlib = namespace app \"library.w\";\n%%end\n";
    let leaf = "%%start\ncore.require(false, { .stdout = \"unbound-result\"; .stderr = \"\"; .code = 19; .files = []; });\n%%end\n";
    fs::write(root.0.join("main.w"), main).unwrap();
    fs::write(root.0.join("library.w"), leaf).unwrap();
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--ignored", "--exact", "official_provider_child", "--nocapture"])
        .env("WOSY_CHECK_OWNER_ROOT", &root.0)
        .env("WOSY_CHECK_OWNER_PROFILE", "dev")
        .env("WOSY_OFFICIAL_CHECK_PROVIDER", path)
        .env("WOSY_OFFICIAL_CHECK_PROVIDER_BLAKE3", "0".repeat(64))
        .output().unwrap();
    assert!(!output.status.success(), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("Check provider image differs from the pin"), "{output:?}");
    assert!(!String::from_utf8_lossy(&output.stdout).contains("unbound-result"), "{output:?}");
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "called by official_provider_three_processes"]
fn official_provider_child() {
    use wosy_cli::embedded_check::pinned_provider::run_pinned_main_flow_provider;
    use wosy_daemon::MainFlowSemanticEpoch;
    let path = PathBuf::from(std::env::var_os("WOSY_OFFICIAL_CHECK_PROVIDER").unwrap());
    let hash = blake3::Hash::from_hex(std::env::var("WOSY_OFFICIAL_CHECK_PROVIDER_BLAKE3").unwrap()).unwrap();
    let root = PathBuf::from(std::env::var_os("WOSY_CHECK_OWNER_ROOT").unwrap());
    let profile = std::env::var("WOSY_CHECK_OWNER_PROFILE").unwrap();
    let epoch = MainFlowSemanticEpoch {
        checker_image: NodeId(*hash.as_bytes()),
        semantic_policy: NodeId(*blake3::hash(b"Dev3 MainFlowOnly all-errors").as_bytes()),
        result_schema: NodeId(*blake3::hash(b"NativeCheckReport<Value> v1").as_bytes()),
    };
    let codec = NodeId(*blake3::hash(b"Dev3 exact authored startup v1").as_bytes());
    tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap().block_on(async {
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let result = run_pinned_main_flow_provider(&path, epoch, codec, Some("app".into()), profile, &root,
            ClientSourceLimits { nodes: 25_000, encoded_bytes: 16 << 20 },
            deadline().into(), &mut out, &mut err).await.unwrap();
        assert!(err.is_empty(), "{err:?}");
        println!("{result:?}; output={}", String::from_utf8(out).unwrap());
    });
}
