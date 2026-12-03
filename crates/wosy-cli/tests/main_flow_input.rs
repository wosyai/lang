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
    let path = root.join("snapshots");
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
        drop(restarted);
        drop(restarted_worker);
        assert_eq!(historical.read_semantic_snapshot(old).unwrap().unwrap().root, old);
        assert_eq!(historical.read_semantic_snapshot(newer).unwrap().unwrap().root, newer);
        fs::write(&cas, vec![0; report.len()]).unwrap();
        assert!(historical.read_semantic_snapshot(old).err().unwrap().to_string().contains("CAS payload"));
        assert_eq!(historical.read_semantic_snapshot(newer).unwrap().unwrap().root, newer);
        fs::write(&cas, &report).unwrap();
        assert_eq!(historical.read_semantic_snapshot(old).unwrap().unwrap().root, old);
        Arc::into_inner(historical).unwrap().close().await.unwrap();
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
    assert_eq!(fs::read(pointer).unwrap(), selected);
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

#[cfg(target_os="linux")]
#[test]
fn standalone_check_emits_only_authored_failure_effects_without_building() {
    let project=project();
    for profile in ["dev","wasm"] {
        let result=std::process::Command::new(env!("CARGO_BIN_EXE_wosy"))
            .current_dir(&project.0).args(["check","--main-flow-only","--all-errors","--profile",profile]).output().unwrap();
        assert_eq!(result.status.code(),Some(19),"{}",String::from_utf8_lossy(&result.stderr));
        assert_eq!(result.stdout,b"first");
        assert!(result.stderr.is_empty());
        assert!(!project.0.join(".wosy/artifacts").exists());
    }
}

#[cfg(target_os="linux")]
#[test]
fn standalone_check_writes_only_the_authored_failed_obligations_text_file() {
    let project=project();
    let text=INPUT.replacen(".files = []",r#".files = [{ .path = "skip.txt"; .text = "no"; }]"#,1)
        .replace(".files = []",r#".files = [{ .path = "check.txt"; .text = "café"; }]"#);
    fs::write(project.0.join("main.w"),text).unwrap();
    let result=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
        .args(["check","--main-flow-only","--all-errors"]).output().unwrap();
    assert_eq!(result.status.code(),Some(19),"{}",String::from_utf8_lossy(&result.stderr));
    assert_eq!(fs::read(project.0.join(".wosy/outputs/check/check.txt")).unwrap(),"café".as_bytes());
    assert!(!project.0.join(".wosy/outputs/check/skip.txt").exists());
}

#[cfg(target_os="linux")]
#[test]
fn standalone_check_types_unreachable_output_before_publishing_any_effects() {
    let project=project();
    let text=INPUT.replace(".code = 0;",".code = 256;");
    fs::write(project.0.join("main.w"),text).unwrap();
    let result=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
        .args(["check","--main-flow-only","--all-errors"]).output().unwrap();
    assert!(!result.status.success());
    assert!(result.stdout.is_empty());
    assert!(String::from_utf8_lossy(&result.stderr).contains("status outside byte range"));
}

#[cfg(target_os="linux")]
#[test]
fn standalone_closed_bool_narrow_reports_once_and_removes_following_unreachable_obligations() {
    let project=project();
    let text=INPUT.replace("core.require(true","core.narrow(true != true")
        .replace(".code = 0;",".code = 23;").replace(".stdout = \"\";",".stdout = \"narrow\";");
    fs::write(project.0.join("main.w"),text).unwrap();
    let result=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
        .args(["check","--main-flow-only","--all-errors"]).output().unwrap();
    assert_eq!(result.status.code(),Some(23),"{}",String::from_utf8_lossy(&result.stderr));
    assert_eq!(result.stdout,b"narrow");
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_check_reads_typed_boolean_binding_and_rejects_invalid_initializer() {
    let project = project();
    let source = INPUT.replace("core.require(true", "bool decision = false;\ncore.require(decision")
        .replace(".code = 0;", ".code = 27;");
    for (text, code) in [(source.clone(), 27), (source.replace("= false;", "= 42;"), 1)] {
        fs::write(project.0.join("main.w"), text).unwrap();
        let result = std::process::Command::new(env!("CARGO_BIN_EXE_wosy"))
            .current_dir(&project.0).args(["check", "--main-flow-only", "--all-errors"]).output().unwrap();
        assert_eq!(result.status.code(), Some(code), "{}", String::from_utf8_lossy(&result.stderr));
        if code == 1 { assert!(result.stdout.is_empty()); }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_check_writes_typed_structured_state_only_for_failed_require() {
    let project = project();
    let valid = INPUT.replacen(".files = []", r#".files = [{ .path = "skip.json"; .state = true; }]"#, 1)
        .replace(".files = []", r#".files = [{ .path = "state.json"; .state = 17; }]"#);
    for profile in ["dev", "wasm"] {
        for (source,status) in [(valid.clone(),19), (valid.replace(".state = 17;", ".state = 17; .text = \"ambiguous\";"),1)] {
            fs::write(project.0.join("main.w"), source).unwrap();
            let output = std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                .args(["check","--main-flow-only","--all-errors","--profile",profile]).output().unwrap();
            let dir=project.0.join(".wosy/outputs/check");
            assert_eq!(output.status.code(),Some(status),"{}",String::from_utf8_lossy(&output.stderr));
            assert!(!dir.join("skip.json").exists());
            if status==19 {
                let bytes=fs::read(dir.join("state.json")).unwrap();
                assert_eq!(serde_json::from_slice::<serde_json::Value>(&bytes).unwrap(),serde_json::json!({"type":{"kind":"i32"},"value":17}));
                fs::remove_file(dir.join("state.json")).unwrap();
            } else {
                assert!(output.stdout.is_empty());
                assert!(!dir.join("state.json").exists());
            }
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_check_consumes_prepared_closed_function_call() {
    let project = project();
    let source = INPUT.replace("core.require(false", "core.require(decision())")
        .replace("decision()),", "decision(),")
        .replace("%%start\n", "%%start\nbool() decision = fn { false };\n");
    for profile in ["dev","wasm"] {
        for (text,status) in [(source.clone(),19),(source.replace("{ false }","{ true }"),0),(source.replace("{ false }","{ 42 }"),1)] {
            fs::write(project.0.join("main.w"),text).unwrap();
            let outcome=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                .args(["check","--main-flow-only","--all-errors","--profile",profile]).output().unwrap();
            assert_eq!(outcome.status.code(),Some(status),"{}",String::from_utf8_lossy(&outcome.stderr));
            assert_eq!(outcome.stdout,if status==19 {b"first".as_slice()} else {b""});
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_check_binds_prepared_boolean_arguments_in_order() {
    let project = project();
    let source=INPUT.replace("core.require(false,", "core.require(decide(true, false),")
        .replace("%%start\n", "%%start\nbool(bool, bool) decide = fn(left, right) { !left || right };\n");
    for profile in ["dev","wasm"] {
        for (text,status) in [(source.clone(),19),
            (source.replace("decide(true, false)","decide(false, true)"),0),
            (source.replace("decide(true, false)","decide(42, true)"),1)] {
            fs::write(project.0.join("main.w"),text).unwrap();
            let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                .args(["check","--main-flow-only","--all-errors","--profile",profile]).output().unwrap();
            assert_eq!(output.status.code(),Some(status),"{}",String::from_utf8_lossy(&output.stderr));
            assert_eq!(output.stdout,if status==19 {b"first".as_slice()} else {b""});
            if status==1 { assert!(String::from_utf8_lossy(&output.stderr).contains("type")); }
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_check_returns_from_nested_prepared_calls_without_losing_caller_bindings() {
    let project = project();
    let source=INPUT.replace("core.require(false,", "core.require(outer(true, false),")
        .replace("%%start\n", "%%start\nbool(bool) invert = fn(inner) { !inner };\nbool(bool, bool) outer = fn(left, right) { invert(left) || right };\n");
    for profile in ["dev","wasm"] {
        for (text,status) in [(source.clone(),19),
            (source.replace("outer(true, false)","outer(true, true)"),0),
            (source.replace("invert(left)","invert(42)"),1)] {
            fs::write(project.0.join("main.w"),text).unwrap();
            let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                .args(["check","--main-flow-only","--all-errors","--profile",profile]).output().unwrap();
            assert_eq!(output.status.code(),Some(status),"{}",String::from_utf8_lossy(&output.stderr));
            assert_eq!(output.stdout,if status==19 {b"first".as_slice()} else {b""});
            if status==1 { assert!(String::from_utf8_lossy(&output.stderr).contains("type")); }
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_check_selects_reachable_recursive_branch_and_preserves_effects() {
    let project=project();
    let source=INPUT.replace("core.require(false,", "core.require(decide(false),")
        .replace("%%start\n","%%start\nbool(bool) decide = fn(done) { if (done) { false } else { decide(true) } };\n");
    for profile in ["dev","wasm"] {
        for (text,status) in [(source.clone(),19),
            (source.replace("{ false }","{ true }"),0),
            (source.replace("decide(true)","decide(false)"),1)] {
            fs::write(project.0.join("main.w"),text).unwrap();
            let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                .args(["check","--main-flow-only","--all-errors","--profile",profile]).output().unwrap();
            assert_eq!(output.status.code(),Some(status),"{}",String::from_utf8_lossy(&output.stderr));
            assert_eq!(output.stdout,if status==19 {b"first".as_slice()} else {b""});
            if status==1 { assert!(String::from_utf8_lossy(&output.stderr).contains("repeated the same concrete input")); }
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_check_quantifies_a_typed_external_boolean_without_executing_it() {
    let project=project();
    let source=INPUT.replace("%%start\n","%%start\nbridge = extern wasm \"probe\" { bool() sample; };\nbool decision = bridge.sample();\n")
        .replace("core.require(false,", "core.require(decision == decision,");
    for profile in ["dev","wasm"] {
        for (text,status) in [(source.clone(),0),(source.replace("decision == decision","decision"),19)] {
            fs::write(project.0.join("main.w"),text).unwrap();
            let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                .args(["check","--main-flow-only","--all-errors","--profile",profile]).output().unwrap();
            assert_eq!(output.status.code(),Some(status),"{}",String::from_utf8_lossy(&output.stderr));
            assert_eq!(output.stdout,if status==19 {b"first".as_slice()} else {b""});
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_check_narrow_filters_symbolic_outcome_without_reporting_if_any_world_survives() {
    let project=project();
    let source=INPUT.replace("%%start\n","%%start\nbridge = extern wasm \"probe\" { bool() sample; };\nbool decision = bridge.sample();\n")
        .replace("core.require(true,", "core.narrow(decision,")
        .replace(".code = 0;", ".code = 29;")
        .replace("core.require(false,", "core.require(decision,");
    for profile in ["dev","wasm"] {
        for (text,status) in [(source.clone(),0),(source.replace("core.narrow(decision,","core.narrow(decision != decision,"),29)] {
            fs::write(project.0.join("main.w"),text).unwrap();
            let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                .args(["check","--main-flow-only","--all-errors","--profile",profile]).output().unwrap();
            assert_eq!(output.status.code(),Some(status),"{}",String::from_utf8_lossy(&output.stderr));
            assert!(output.stdout.is_empty());
            assert!(output.stderr.is_empty());
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_check_partitions_symbolic_u32_by_authored_thresholds() {
    let project=project();
    let source=INPUT.replace("%%start\n","%%start\nbridge = extern wasm \"probe\" { u32() sample; };\nu32 sample = bridge.sample();\n")
        .replace("core.require(false,", "core.require(sample < 4000000000 || sample >= 4000000000,");
    for profile in ["dev","wasm"] {
        for (text,status) in [(source.clone(),0),(source.replace("sample >= 4000000000","sample > 4000000000"),19)] {
            fs::write(project.0.join("main.w"),text).unwrap();
            let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                .args(["check","--main-flow-only","--all-errors","--profile",profile]).output().unwrap();
            assert_eq!(output.status.code(),Some(status),"{}",String::from_utf8_lossy(&output.stderr));
            assert_eq!(output.stdout,if status==19 {b"first".as_slice()} else {b""});
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_check_preserves_two_symbolic_u32_orderings_inside_one_partition() {
    let project=project();
    let source=INPUT.replace("%%start\n","%%start\nbridge = extern wasm \"probe\" { u32() sample; };\nu32 first = bridge.sample();\nu32 second = bridge.sample();\n")
        .replace("core.require(false,", "core.require(first < second || first >= second,");
    for profile in ["dev","wasm"] {
        for (text,status) in [(source.clone(),0),(source.replace("first >= second","first == second"),19)] {
            fs::write(project.0.join("main.w"),text).unwrap();
            let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                .args(["check","--main-flow-only","--all-errors","--profile",profile]).output().unwrap();
            assert_eq!(output.status.code(),Some(status),"{}",String::from_utf8_lossy(&output.stderr));
            assert_eq!(output.stdout,if status==19 {b"first".as_slice()} else {b""});
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_check_reuses_nested_boolean_constraints_across_order_equivalent_numeric_paths() {
    let project=project();
    let source=INPUT.replace("%%start\n","%%start\nbridge = extern wasm \"probe\" { u32() sample; };\nu32 first = bridge.sample();\nu32 second = bridge.sample();\nu32 third = bridge.sample();\nbool(bool) echo = fn(raw) { raw };\nbool(bool) route = fn(bit) { echo(bit) };\n")
        .replace("core.require(false,", "core.require(route(first < second) || route(first >= second),")
        .replace("%%end",r#"core.require(route(second < third) || route(second >= third), { .stdout = "second"; .stderr = ""; .code = 29; .files = []; });
%%end"#);
    for profile in ["dev","wasm"] {
        for (text,status,stdout) in [(source.clone(),0,b"".as_slice()),
            (source.replace("first >= second","first == second").replace("second >= third","second == third"),19,b"firstsecond".as_slice())] {
            fs::write(project.0.join("main.w"),text).unwrap();
            let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                .args(["check","--main-flow-only","--all-errors","--profile",profile]).output().unwrap();
            assert_eq!(output.status.code(),Some(status),"{}",String::from_utf8_lossy(&output.stderr));
            assert_eq!(output.stdout,stdout);
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_check_recovers_pending_edit_and_replays_current_acknowledgement_under_custody() {
    use wosy_cli::local_build_daemon::SourceStoreCustody;

    let project=project();
    let source_path=project.0.join("main.w");
    let check=|profile:&str| std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
        .args(["check","--main-flow-only","--all-errors","--profile",profile]).output().unwrap();
    let assert_out=|profile:&str,code:i32,message:&[u8]| {
        let output=check(profile);
        assert_eq!(output.status.code(),Some(code),"{}",String::from_utf8_lossy(&output.stderr));
        assert_eq!(output.stdout,message);
        assert!(output.stderr.is_empty());
    };
    let mut owner=client(&project.0);
    assert_out("dev",19,b"first");
    let first=owner.selection("app").unwrap();
    assert!(first.selected.is_some() && first.pending.is_none());

    // Simulate interruption after observing B, then author C before the
    // ordinary command resumes. B is never allowed to publish its effects.
    fs::write(&source_path,INPUT.replace("\"first\"","\"stale\"").replace("19;", "22;")).unwrap();
    let interrupted=owner.stage("app").unwrap();
    assert!(interrupted.pending.is_some());
    fs::write(&source_path,INPUT.replace("\"first\"","\"current\"").replace("19;", "31;")).unwrap();
    let custody=SourceStoreCustody::try_acquire(&project.0).unwrap().unwrap();
    let rejected=check("dev");
    assert!(!rejected.status.success());
    assert!(rejected.stdout.is_empty());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("project source store is busy"));
    assert_eq!(owner.selection("app").unwrap().pending,interrupted.pending);
    drop(custody);

    assert_out("dev",31,b"current");
    let current=owner.selection("app").unwrap();
    assert!(current.pending.is_none());
    assert_ne!(current.selected,first.selected);
    assert_ne!(current.selected,Some(interrupted.root));

    // Lose the daemon data, not the local acknowledged source. The real
    // command must replay C from its owner and never revive A or B.
    let custody=SourceStoreCustody::try_acquire(&project.0).unwrap().unwrap();
    fs::rename(custody.store_path(),project.0.join(".wosy/detached-test-daemon")).unwrap();
    drop(custody);
    assert_out("wasm",31,b"current");
    assert_eq!(owner.selection("app").unwrap(),current);
    assert_out("dev",31,b"current");
    assert_eq!(owner.selection("app").unwrap(),current);
    assert!(!project.0.join(".wosy/artifacts").exists());
}

#[cfg(target_os = "linux")]
#[test]
fn ordinary_cli_verdict_survives_process_exit_but_not_revision_profile_or_compiler_change() {
    use wosy_cli::{embedded_check::run_retained_native_check,local_build_daemon::SourceStoreCustody};
    let project=project();
    let binary=env!("CARGO_BIN_EXE_wosy");
    let cold=std::process::Command::new(binary).current_dir(&project.0)
        .args(["check","--main-flow-only","--all-errors"]).output().unwrap();
    assert_eq!((cold.status.code(),cold.stdout.as_slice()),(Some(19),b"first".as_slice()));
    let mut digest=blake3::Hasher::new();
    std::io::copy(&mut fs::File::open(binary).unwrap(),&mut digest).unwrap();
    let image=*digest.finalize().as_bytes();
    let runtime=tokio::runtime::Builder::new_multi_thread().enable_all().build().unwrap();
    let observe=|profile:&str,image:[u8;32]| runtime.block_on(async {
        let lease_deadline=deadline();
        let custody=loop {
            if let Some(custody)=SourceStoreCustody::try_acquire(&project.0).unwrap(){break custody;}
            assert!(Instant::now()<lease_deadline,"test project reservation did not close");
            // A concurrent harness fork can briefly hold the inherited
            // close-on-exec descriptor, unlike ordinary sequential commands.
            tokio::task::yield_now().await;
        };
        let store=Arc::new(custody.open_store().unwrap());
        let worker=storage(&store);
        let coordinator=worker.attach_native_main_flow(wosy_compiler::StraightLineCheck::new(image));
        let (mut stdout,mut stderr)=(Vec::new(),Vec::new());
        let (code,reused)=run_retained_native_check(
            ["wosy","check","--main-flow-only","--all-errors","--profile",profile],
            &project.0,&coordinator,ClientSourceLimits{nodes:25_000,encoded_bytes:16<<20},
            deadline(),&mut stdout,&mut stderr,
        ).await.unwrap();
        assert!(stderr.is_empty());
        drop(coordinator);
        drop(worker);
        Arc::into_inner(store).expect("unique Check store").close().await.unwrap();
        drop(custody);
        (code,reused,stdout)
    });
    assert_eq!(observe("dev",image),(19,true,b"first".to_vec()));
    assert_eq!(observe("wasm",image),(19,false,b"first".to_vec()));
    let mut different_image=image;
    different_image[0]^=1;
    assert_eq!(observe("dev",different_image),(19,false,b"first".to_vec()));
    let path=project.0.join("main.w");
    fs::write(&path,INPUT.replace("core.require(false","core.require(true")).unwrap();
    assert_eq!(observe("dev",image),(0,false,Vec::new()));
    assert_eq!(observe("dev",image),(0,true,Vec::new()));
    fs::write(path,INPUT.replace("\"first\"","\"updated\"")).unwrap();
    assert_eq!(observe("dev",image),(19,false,b"updated".to_vec()));
    assert_eq!(observe("dev",image),(19,true,b"updated".to_vec()));
    assert!(!project.0.join(".wosy/artifacts").exists());
}

#[cfg(target_os = "linux")]
#[test]
fn default_check_analyzes_dormant_typed_function_and_retains_distinct_scoped_verdicts() {
    let project=project();
    let text=r#"%%start
bool(bool) dormant = fn(flag) {
    core.require(flag, { .stdout = "package-only"; .stderr = ""; .code = 23; .files = []; });
    flag
};
%%end"#;
    let path=project.0.join("main.w");
    let check=|profile,main_only,code,stdout:&[u8]| {
        let mut cmd=std::process::Command::new(env!("CARGO_BIN_EXE_wosy"));
        cmd.current_dir(&project.0).args(["check","--profile",profile]);
        if main_only {cmd.arg("--main-flow-only");}
        let output=cmd.output().unwrap();
        assert_eq!(output.status.code(),Some(code),"{}",String::from_utf8_lossy(&output.stderr));
        assert_eq!(output.stdout,stdout);
    };
    for profile in ["dev","wasm"] {
        fs::write(&path,text).unwrap();
        check(profile,true,0,b"");
        check(profile,false,23,b"package-only");
        check(profile,false,23,b"package-only");
        check(profile,true,0,b"");
        fs::write(&path,text.replace("core.require(flag,","core.require(flag == flag,")).unwrap();
        check(profile,false,0,b"");
        check(profile,true,0,b"");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn called_and_dormant_obligations_share_prepared_execution_but_not_argument_contexts() {
    let project=project();
    let source=r#"%%start
bool(bool) guarded = fn(flag) {
    core.require(flag, { .stdout = "callee"; .stderr = ""; .code = 23; .files = []; });
    flag
};
bool(bool) wrap = fn(flag) { guarded(flag) };
core.require(wrap(true), { .stdout = "outer"; .stderr = ""; .code = 31; .files = []; });
%%end"#;
    let path=project.0.join("main.w");
    for profile in ["dev","wasm"] {
        for mode in [None,Some("--main-flow-only")] {
            for (text,status,stdout) in [(source.to_owned(),0,b"".as_slice()),
                (source.replace("wrap(true)","wrap(false)"),23,b"calleeouter".as_slice()),
                (source.replace("core.require(flag,","core.require(flag == flag,").replace("wrap(true)","wrap(false)"),31,b"outer".as_slice())] {
                fs::write(&path,text).unwrap();
                let mut command=std::process::Command::new(env!("CARGO_BIN_EXE_wosy"));
                command.current_dir(&project.0).args(["check","--profile",profile]);
                command.args(mode);
                let output=command.output().unwrap();
                assert_eq!(output.status.code(),Some(status),"{}",String::from_utf8_lossy(&output.stderr));
                assert_eq!(output.stdout,stdout);
            }
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn ordinary_check_invalidates_imported_module_revision_for_default_and_main_flow_scope() {
    let project=project();
    fs::write(project.0.join("main.w"),r#"%%start
library = namespace app "library.w";
core.require(library.forward(true), { .stdout = ""; .stderr = ""; .code = 31; .files = []; });
%%end"#).unwrap();
    fs::write(project.0.join("library.w"),r#"%%start
leaf = namespace app "leaf.w";
bool(bool) forward = fn(flag) { leaf.guard(flag) };
%%end"#).unwrap();
    let imported=r#"%%start
bool(bool) guard = fn(flag) {
    core.require(flag, { .stdout = "imported"; .stderr = ""; .code = 23; .files = []; });
    flag
};
bool(bool) dormant = fn(flag) {
    core.require(flag, { .stdout = "dormant"; .stderr = ""; .code = 29; .files = []; });
    flag
};
%%end"#;
    let path=project.0.join("leaf.w");
    for profile in ["dev","wasm"] {
        for mode in [None,Some("--main-flow-only")] {
            let failing=if mode.is_some() {0} else {29};
            let expected=if mode.is_some() {b"".as_slice()} else {b"dormant".as_slice()};
            for (source,code,stdout) in [(imported.to_owned(),failing,expected),(imported.replace("core.require(flag,","core.require(flag == flag,"),0,b"".as_slice())] {
                fs::write(&path,source).unwrap();
                for _ in 0..2 {
                    let mut cmd=std::process::Command::new(env!("CARGO_BIN_EXE_wosy"));
                    cmd.current_dir(&project.0).args(["check","--profile",profile]).args(mode);
                    let output=cmd.output().unwrap();
                    assert_eq!(output.status.code(),Some(code),"{}",String::from_utf8_lossy(&output.stderr));
                    assert_eq!(output.stdout,stdout);
                }
            }
            fs::write(&path,imported.replace("core.require(flag,","core.require(42,")).unwrap();
            let mut cmd=std::process::Command::new(env!("CARGO_BIN_EXE_wosy"));
            cmd.current_dir(&project.0).args(["check","--profile",profile]).args(mode);
            let output=cmd.output().unwrap();
            assert_eq!(output.status.code(),Some(1));
            assert!(output.stdout.is_empty());
            assert!(String::from_utf8_lossy(&output.stderr).contains("leaf.w"));
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn imported_initializers_execute_once_in_prepared_dependency_order_and_recheck_on_edit() {
    let project=project();
    fs::write(project.0.join("main.w"),r#"%%start
middle = namespace app "middle.w";
core.require(middle.ready, { .stdout = "root"; .stderr = ""; .code = 31; .files = []; });
%%end"#).unwrap();
    fs::write(project.0.join("middle.w"),r#"%%start
leaf = namespace app "leaf.w";
bool ready = leaf.ready;
core.require(ready, { .stdout = "middle"; .stderr = ""; .code = 29; .files = []; });
%%end"#).unwrap();
    let leaf=r#"%%start
bool ready = false;
core.require(ready, { .stdout = "leaf"; .stderr = ""; .code = 23; .files = []; });
%%end"#;
    for profile in ["dev","wasm"] {
        for mode in [None,Some("--main-flow-only")] {
            let path=project.0.join("leaf.w");
            for (source,code,stdout) in [(leaf.to_owned(),23,b"leafmiddleroot".as_slice()),
                (leaf.replace("= false","= true"),0,b"".as_slice()),
                (leaf.replace("= false","= 42"),1,b"".as_slice())] {
                fs::write(&path,source).unwrap();
                for _ in 0..2 {
                    let mut cmd=std::process::Command::new(env!("CARGO_BIN_EXE_wosy"));
                    cmd.current_dir(&project.0).args(["check","--profile",profile]).args(mode);
                    let output=cmd.output().unwrap();
                    assert_eq!(output.status.code(),Some(code),"{}",String::from_utf8_lossy(&output.stderr));
                    assert_eq!(output.stdout,stdout);
                    if code==1 {assert!(String::from_utf8_lossy(&output.stderr).contains("leaf.w"));}
                }
            }
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn ordinary_check_rechecks_locked_git_dependency_only_after_update() {
    let project=project();
    let upstream=project.0.join("upstream");
    let package=upstream.join("pkg");
    fs::create_dir_all(package.join("src")).unwrap();
    fs::write(package.join("wosy.toml"),"[package]\nname = \"remote_lib\"\nsource_root = \"src\"\n").unwrap();
    let git=|args:&[&str]| {
        let result=std::process::Command::new("git").current_dir(&upstream)
            .env("GIT_CONFIG_NOSYSTEM","1").env("GIT_CONFIG_GLOBAL","/dev/null")
            .args(["-c","user.name=Check Fixture","-c","user.email=fixture@example.invalid"]).args(args).output().unwrap();
        assert!(result.status.success(),"{}",String::from_utf8_lossy(&result.stderr));
    };
    git(&["init","--quiet","--template=","--object-format=sha1"]);
    let original=r#"%%start
bool ready = false;
bool(bool) dormant = fn(input) {
    core.require(input, { .stdout = "dependency-dormant"; .stderr = ""; .code = 29; .files = []; });
    input
};
%%end"#;
    let dep=package.join("src/library.w");
    let commit=|text:&str| {
        fs::write(&dep,text).unwrap();
        git(&["add","--all"]);git(&["commit","--quiet","--no-gpg-sign","-m","fixture revision"]);
    };
    commit(original);
    fs::write(project.0.join("main.w"),r#"%%start
remote = namespace remote_lib "library.w";
core.require(remote.ready, { .stdout = "locked-negative"; .stderr = ""; .code = 31; .files = []; });
%%end"#).unwrap();
    let cli=|args:&[&str]| std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0).args(args).output().unwrap();
    let success=|args:&[&str]| {
        let out=cli(args);
        assert!(out.status.success(),"{}",String::from_utf8_lossy(&out.stderr));
    };
    success(&["dep","add","upstream","--path","pkg"]);
    success(&["dep","sync"]);
    let check=|code,stdout:&[u8]| {
        for profile in ["dev","wasm"] {
            for scope in [None,Some("--main-flow-only")] {
                let mut args=vec!["check","--profile",profile];args.extend(scope);
                let output=cli(&args);
                assert_eq!(output.status.code(),Some(code),"{}",String::from_utf8_lossy(&output.stderr));
                assert_eq!(output.stdout,stdout);
            }
        }
    };
    check(31,b"locked-negative");
    let lock=fs::read(project.0.join("wosy.lock")).unwrap();
    commit(&original.replace("= false","= true"));
    check(31,b"locked-negative");
    success(&["dep","update"]);
    assert_ne!(fs::read(project.0.join("wosy.lock")).unwrap(),lock);
    check(0,b"");
}

#[cfg(target_os = "linux")]
#[test]
fn imported_initializers_execute_at_first_import_not_before_root_statements() {
    let project=project();
    let root=r#"%%start
core.require(false, { .stdout = "before"; .stderr = ""; .code = 17; .files = []; });
first = namespace app "child.w";
bool observed = first.ready;
again = namespace app "child.w";
core.require(observed || again.ready, { .stdout = "after"; .stderr = ""; .code = 31; .files = []; });
%%end"#;
    let child=r#"%%start
bool ready = false;
core.require(ready, { .stdout = "import"; .stderr = ""; .code = 23; .files = []; });
%%end"#;
    fs::write(project.0.join("child.w"),child).unwrap();
    for profile in ["dev","wasm"] {
        for mode in [None,Some("--main-flow-only")] {
            for (text,status,stdout) in [(root.to_owned(),17,b"beforeimportafter".as_slice()),
                (root.replace("core.require(false,","core.narrow(false,"),17,b"before".as_slice())] {
                fs::write(project.0.join("main.w"),text).unwrap();
                let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                    .args(["check","--profile",profile]).args(mode).output().unwrap();
                assert_eq!(output.status.code(),Some(status),"{}",String::from_utf8_lossy(&output.stderr));
                assert_eq!(output.stdout,stdout);
            }
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn ordinary_dependency_check_isolates_unimported_local_and_locked_git_verdicts() {
    let project = project();
    let local = project.0.join("local");
    let upstream = project.0.join("upstream-dormant");
    let git_package = upstream.join("pkg");
    fs::create_dir_all(local.join("src/nested")).unwrap();
    fs::create_dir_all(git_package.join("src/nested")).unwrap();
    fs::write(local.join("wosy.toml"), "[package]\nname = \"local_pkg\"\nsource_root = \"src\"\n").unwrap();
    fs::write(git_package.join("wosy.toml"), "[package]\nname = \"remote_pkg\"\nsource_root = \"src\"\n").unwrap();
    fs::write(project.0.join("wosy.toml"), format!("{MANIFEST}\n[dependencies.local_pkg]\npath = \"local\"\n")).unwrap();
    fs::write(project.0.join("main.w"), "%%start\nbool ready = true;\n%%end").unwrap();
    let source = |value, code, label| format!(r#"%%start
bool(bool) dormant = fn(flag) {{
    core.require({value}, {{ .stdout = "{label}"; .stderr = ""; .code = {code}; .files = [{{ .path = "{label}.txt"; .text = "{label}"; }}]; }});
    flag
}};
%%end"#);
    let local_file = local.join("src/nested/local.w");
    let remote_file = git_package.join("src/nested/remote.w");
    fs::write(&local_file, source("flag", 29, "local")).unwrap();
    let git = |args: &[&str]| {
        let output = std::process::Command::new("git").current_dir(&upstream)
            .env("GIT_CONFIG_NOSYSTEM", "1").env("GIT_CONFIG_GLOBAL", "/dev/null")
            .args(["-c","user.name=Check Fixture","-c","user.email=test@example.invalid"]).args(args).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    };
    git(&["init","--quiet","--template=","--object-format=sha1"]);
    let commit = |value| {
        fs::write(&remote_file, source(value, 31, "remote")).unwrap();
        git(&["add","--all"]);
        git(&["commit","--quiet","--no-gpg-sign","-m","dormant fixture revision"]);
    };
    commit("flag");
    let cli = |args: &[&str]| std::process::Command::new(env!("CARGO_BIN_EXE_wosy"))
        .current_dir(&project.0).args(args).output().unwrap();
    let success = |args: &[&str]| {
        let output=cli(args);
        assert!(output.status.success(),"{}",String::from_utf8_lossy(&output.stderr));
    };
    success(&["dep","add","upstream-dormant","--path","pkg"]);
    success(&["dep","sync"]);
    let check = |scope, code, stdout: &[u8], files: &[&str]| {
        for profile in ["dev","wasm"] {
            for name in ["local","remote"] {
                let file=project.0.join(format!(".wosy/outputs/check/{name}.txt"));
                if file.is_file() { fs::remove_file(file).unwrap(); }
            }
            let mut args=vec!["check","--profile",profile];
            args.extend(scope);
            let output=cli(&args);
            assert_eq!(output.status.code(),Some(code),"{args:?}: {}",String::from_utf8_lossy(&output.stderr));
            assert_eq!(output.stdout,stdout,"{args:?}");
            for name in ["local","remote"] {
                let file=project.0.join(format!(".wosy/outputs/check/{name}.txt"));
                if files.contains(&name) { assert_eq!(fs::read_to_string(file).unwrap(),name); }
                else { assert!(!file.exists()); }
            }
        }
    };
    let mut image = blake3::Hasher::new();
    std::io::copy(&mut fs::File::open(env!("CARGO_BIN_EXE_wosy")).unwrap(), &mut image).unwrap();
    let image = *image.finalize().as_bytes();
    let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
    let observe_retained = |profile: &str| {
        use wosy_cli::{embedded_check::run_retained_native_check, local_build_daemon::SourceStoreCustody};
        for name in ["local", "remote"] {
            let file = project.0.join(format!(".wosy/outputs/check/{name}.txt"));
            if file.is_file() { fs::remove_file(file).unwrap(); }
        }
        runtime.block_on(async {
            let cutoff = deadline();
            let custody = loop {
                if let Some(value) = SourceStoreCustody::try_acquire(&project.0).unwrap() { break value; }
                assert!(Instant::now() < cutoff);
                tokio::task::yield_now().await;
            };
            let store = Arc::new(custody.open_store().unwrap());
            let worker = storage(&store);
            let checker = worker.attach_native_main_flow(wosy_compiler::StraightLineCheck::new(image).including_dependencies());
            let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
            let (code, reused) = run_retained_native_check(
                ["wosy","check","--dependencies","--profile",profile], &project.0, &checker,
                ClientSourceLimits { nodes: usize::MAX, encoded_bytes: usize::MAX },
                cutoff, &mut stdout, &mut stderr,
            ).await.unwrap();
            assert!(stderr.is_empty());
            drop((checker, worker));
            Arc::into_inner(store).unwrap().close().await.unwrap();
            drop(custody);
            (code, reused, stdout)
        })
    };
    let scoped=Some("--dependencies");
    check(None,0,b"",&[]);
    check(scoped,29,b"localremote",&["local","remote"]);
    check(Some("--main-flow-only"),0,b"",&[]);
    check(scoped,29,b"localremote",&["local","remote"]);
    for profile in ["dev", "wasm"] {
        assert_eq!(observe_retained(profile), (29, true, b"localremote".to_vec()));
    }
    fs::write(&local_file, source("true", 29, "local")).unwrap();
    for profile in ["dev", "wasm"] {
        assert_eq!(observe_retained(profile), (31, false, b"remote".to_vec()));
        assert_eq!(observe_retained(profile), (31, true, b"remote".to_vec()));
    }
    check(scoped,31,b"remote",&["remote"]);
    commit("true");
    check(scoped,31,b"remote",&["remote"]);
    success(&["dep","update"]);
    for profile in ["dev", "wasm"] {
        assert_eq!(observe_retained(profile), (0, false, Vec::new()));
    }
    check(scoped,0,b"",&[]);
    check(None,0,b"",&[]);
    check(Some("--main-flow-only"),0,b"",&[]);
    assert!(!cli(&["check","--dependencies","--main-flow-only"]).status.success());
    assert!(!project.0.join(".wosy/artifacts").exists());
}

#[cfg(target_os = "linux")]
#[test]
fn ordinary_check_keeps_coincident_module_names_in_distinct_local_packages() {
    let project = project();
    fs::write(project.0.join("wosy.toml"), format!(
        "{MANIFEST}\n[dependencies.left]\npath = \"left\"\n[dependencies.right]\npath = \"right\"\n"
    )).unwrap();
    for (package, root, value) in [("left","src","true"),("right","code","false")] {
        let path=project.0.join(package);
        fs::create_dir_all(path.join(root)).unwrap();
        fs::write(path.join("wosy.toml"),format!(
            "[package]\nname = \"{package}\"\nsource_root = \"{root}\"\n"
        )).unwrap();
        fs::write(path.join(root).join("same.w"),format!("%%start\nbool ready = {value};\n%%end")).unwrap();
    }
    fs::write(project.0.join("main.w"),r#"%%start
l = namespace left "same.w";
r = namespace right "same.w";
core.require(l.ready, { .stdout = "wrong-left"; .stderr = ""; .code = 17; .files = []; });
core.require(r.ready, { .stdout = "exact-right"; .stderr = ""; .code = 41; .files = []; });
%%end"#).unwrap();
    let check=|code,stdout:&[u8]| {
        for profile in ["dev","wasm"] {
            for scope in [None,Some("--main-flow-only"),Some("--dependencies")] {
                let mut args=vec!["check","--profile",profile];
                args.extend(scope);
                let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                    .args(&args).output().unwrap();
                assert_eq!(output.status.code(),Some(code),"{args:?}: {}",String::from_utf8_lossy(&output.stderr));
                assert_eq!(output.stdout,stdout,"{args:?}");
            }
        }
    };
    check(41,b"exact-right");
    fs::write(project.0.join("right/code/same.w"),"%%start\nbool ready = true;\n%%end").unwrap();
    check(0,b"");
}

#[cfg(target_os = "linux")]
#[test]
fn default_check_analyzes_unimported_primary_functions_without_initializing_their_modules() {
    let project = project();
    let src = project.0.join("src");
    let dep = project.0.join("local");
    fs::create_dir_all(&src).unwrap();
    fs::create_dir_all(dep.join("src")).unwrap();
    fs::write(project.0.join("wosy.toml"), format!("{}\n[dependencies.local]\npath = \"local\"\n",
        MANIFEST.replace("default_target = \"app\"", "default_target = \"app\"\nsource_root = \"src\"")
            .replace("root = \"main.w\"", "root = \"src/main.w\""))).unwrap();
    fs::write(dep.join("wosy.toml"),"[package]\nname = \"local\"\nsource_root = \"src\"\n").unwrap();
    let dormant = |value, label, code| format!(r#"%%start
bool(bool) dormant = fn(flag) {{
    core.require({value}, {{ .stdout = "{label}"; .stderr = ""; .code = {code}; .files = []; }});
    flag
}};
%%end"#);
    let main = r#"%%start
core.require(false, { .stdout = "main"; .stderr = ""; .code = 17; .files = []; });
%%end"#;
    fs::write(src.join("main.w"),main).unwrap();
    fs::write(dep.join("src/unused.w"),dormant("flag","dependency",31)).unwrap();
    let ignored_init=r#"core.require(false, { .stdout = "unexpected-init"; .stderr = ""; .code = 55; .files = []; });"#;
    let file=src.join("dormant.w");
    let check=|scope,code,stdout:&[u8]| {
        for profile in ["dev","wasm"] {
            let mut args=vec!["check","--profile",profile];
            args.extend(scope);
            let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy"))
                .current_dir(&project.0).args(&args).output().unwrap();
            assert_eq!(output.status.code(),Some(code),"{args:?}: {}",String::from_utf8_lossy(&output.stderr));
            assert_eq!(output.stdout,stdout,"{args:?}");
        }
    };
    check(None,17,b"main");
    let primary=|value| dormant(value,"primary",29).replace("%%end",&format!("{ignored_init}\n%%end"));
    fs::write(&file,primary("flag")).unwrap();
    check(None,17,b"mainprimary");
    check(Some("--main-flow-only"),17,b"main");
    check(Some("--dependencies"),17,b"mainprimarydependency");
    check(None,17,b"mainprimary");
    fs::write(&file,primary("true")).unwrap();
    check(None,17,b"main");
    check(Some("--dependencies"),17,b"maindependency");
    fs::write(src.join("main.w"),main.replace("require(false","require(true")).unwrap();
    check(None,0,b"");
    check(Some("--main-flow-only"),0,b"");
    check(Some("--dependencies"),31,b"dependency");
}

#[cfg(target_os = "linux")]
#[test]
fn dependency_check_initializes_only_each_selected_own_target() {
    let project=project();
    let dep=project.0.join("application-dependency");
    let library=project.0.join("library-dependency");
    fs::create_dir_all(dep.join("src")).unwrap();
    fs::create_dir_all(library.join("src")).unwrap();
    fs::write(project.0.join("wosy.toml"),format!("{MANIFEST}\n[dependencies.a_dep]\npath = \"application-dependency\"\n[dependencies.z_lib]\npath = \"library-dependency\"\n")).unwrap();
    fs::write(project.0.join("main.w"),"%%start\nbool ready = true;\n%%end").unwrap();
    let manifest=r#"[package]
name = "a_dep"
source_root = "src"
default_target = "active"
[targets.active]
root = "launcher.w"
[targets.alternate]
root = "src/not-selected.w"
"#;
    fs::write(dep.join("wosy.toml"),manifest).unwrap();
    fs::write(library.join("wosy.toml"),"[package]\nname = \"z_lib\"\nsource_root = \"src\"\n").unwrap();
    let failure=|label,code| format!(r#"core.require(false, {{ .stdout = "{label}"; .stderr = ""; .code = {code}; .files = []; }});"#);
    fs::write(dep.join("launcher.w"),format!(r#"%%start
{}
shared = namespace a_dep "shared.w";
core.require(shared.ready, {{ .stdout = "after"; .stderr = ""; .code = 21; .files = []; }});
%%end"#,failure("entry",19))).unwrap();
    fs::write(dep.join("src/shared.w"),format!("%%start\nbool ready = false;\n{}\n%%end",failure("import",20))).unwrap();
    fs::write(dep.join("src/not-selected.w"),format!(r#"%%start
{}
bool(bool) dormant = fn(input) {{
    core.require(input, {{ .stdout = "dormant"; .stderr = ""; .code = 23; .files = []; }});
    input
}};
%%end"#,failure("alternate",22))).unwrap();
    fs::write(library.join("src/library.w"),format!("%%start\n{}\n%%end",failure("no-library-entry",31))).unwrap();
    let check=|scope,code,stdout:&[u8]| {
        for profile in ["dev","wasm"] {
            let mut args=vec!["check","--profile",profile];
            args.extend(scope);
            let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy"))
                .current_dir(&project.0).args(&args).output().unwrap();
            assert_eq!(output.status.code(),Some(code),"{args:?}: {}",String::from_utf8_lossy(&output.stderr));
            assert_eq!(output.stdout,stdout,"{args:?}");
        }
    };
    check(None,0,b"");
    check(Some("--main-flow-only"),0,b"");
    check(Some("--dependencies"),19,b"entryimportafterdormant");
    check(Some("--dependencies"),19,b"entryimportafterdormant");
    fs::write(dep.join("wosy.toml"),manifest.replace("default_target = \"active\"","default_target = \"alternate\"")).unwrap();
    check(Some("--dependencies"),22,b"alternatedormant");
    check(None,0,b"");
}

#[cfg(target_os = "linux")]
#[test]
fn check_uses_canonical_local_occurrences_in_called_and_dormant_typed_bodies() {
    let project=project();
    let text=r#"%%start
bool(bool) inner = fn(flag) {
    bool local = !flag;
    core.require(local, { .stdout = "inner"; .stderr = ""; .code = 23; .files = []; });
    local
};
bool(bool) outer = fn(flag) {
    bool local = inner(flag);
    core.require(local, { .stdout = "outer"; .stderr = ""; .code = 27; .files = []; });
    local
};
bool(bool) dormant = fn(flag) {
    bool local = !flag;
    core.require(local, { .stdout = "dormant"; .stderr = ""; .code = 31; .files = []; });
    local
};
bool called = outer(true);
%%end"#;
    let check=|source:&str, scope, code, stdout:&[u8]| {
        fs::write(project.0.join("main.w"),source).unwrap();
        for profile in ["dev","wasm"] {
            let mut args=vec!["check","--profile",profile];
            args.extend(scope);
            let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                .args(&args).output().unwrap();
            assert_eq!(output.status.code(),Some(code),"{args:?}: {}",String::from_utf8_lossy(&output.stderr));
            assert_eq!(output.stdout,stdout);
        }
    };
    check(text,None,23,b"innerouterdormant");
    check(text,Some("--main-flow-only"),23,b"innerouter");
    let passed=text.replace("outer(true)","outer(false)");
    check(&passed,Some("--main-flow-only"),0,b"");
    check(&passed,None,31,b"dormant");
    check(&text.replace("bool local = !flag","bool local = 9"),None,1,b"");
}

#[cfg(target_os = "linux")]
#[test]
fn check_projects_typed_conditional_branch_returns_once_with_lexical_storage() {
    let project=project();
    let text=r#"%%start
bool(bool) gate = fn(flag) {
    core.require(flag, { .stdout = "condition"; .stderr = ""; .code = 17; .files = []; });
    flag
};
bool(bool) choose = fn(flag) {
    if (gate(flag)) {
        bool local = !flag;
        core.require(local, { .stdout = "then"; .stderr = ""; .code = 23; .files = []; });
        local
    } else {
        bool local = !flag;
        core.require(local, { .stdout = "else"; .stderr = ""; .code = 29; .files = []; });
        local
    }
};
bool result = choose(true);
core.require(result, { .stdout = "returned"; .stderr = ""; .code = 31; .files = []; });
%%end"#;
    let check=|code,stdout:&[u8],source:&str| {
        fs::write(project.0.join("main.w"),source).unwrap();
        for profile in ["dev","wasm"] {
            for scope in [None,Some("--main-flow-only")] {
                let mut args=vec!["check","--profile",profile];
                args.extend(scope);
                let output=std::process::Command::new(env!("CARGO_BIN_EXE_wosy")).current_dir(&project.0)
                    .args(&args).output().unwrap();
                assert_eq!(output.status.code(),Some(code),"{args:?}: {}",String::from_utf8_lossy(&output.stderr));
                assert_eq!(output.stdout,stdout,"{args:?}");
            }
        }
    };
    check(23,b"thenreturned",text);
    check(17,b"condition",&text.replace("choose(true)","choose(false)"));
    check(1,b"",&text.replacen("        local\n    } else","        9\n    } else",1));
}
