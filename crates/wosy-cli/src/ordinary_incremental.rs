//! Opt-in ordinary Build→Run through selected source and retained generations.
use super::*;
use std::{num::NonZeroUsize, os::unix::fs::{DirBuilderExt, PermissionsExt}, path::Path, sync::Arc, time::{Duration, Instant}};
use wosy_cli::{
    artifact_inputs::{ExecutedOrdinaryGeneration, OrdinaryCompilerCut, VerifiedCompilerPartition},
    local_build_daemon::{compare_owned_child, establish_local_build_source, stage_local_build_source, SourceStoreCustody},
    source_recovery::ClientSourceLimits,
    source_state::{AcknowledgedSourceGeneration, SqliteSourceState},
};
use wosy_daemon::BaseCstAdmissionLimits;
use wosy_project::{ArtifactConfig, ArtifactProfile, SelectedArtifactGeneration, StagedArtifactGeneration};

pub(super) fn enabled() -> bool {
    env::var_os("WOSY_INCREMENTAL").is_some_and(|value| value == "1")
}

fn require_private_directory(path: &Path) -> Result<(), String> {
    let metadata = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
    if !metadata.is_dir() || metadata.permissions().mode() & 0o777 != 0o700 {
        return Err(format!("{} is not a private incremental directory", path.display()));
    }
    Ok(())
}

fn private_directory(path: &Path) -> Result<(), String> {
    match fs::DirBuilder::new().mode(0o700).create(path) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
        Err(e) => return Err(e.to_string()),
    }
    require_private_directory(path)
}

fn sibling_store(artifact: &Path) -> std::path::PathBuf {
    artifact.join("incremental")
}

fn with_acknowledged_source<T>(
    root: &Path, target: &str, restore_lost_source: bool,
    read: impl FnOnce(Option<&wosy_daemon::SourceView>) -> Result<T, String>,
) -> Result<T, String> {
    let lookup = (|| -> Result<_, Box<dyn std::error::Error + Send + Sync>> {
        for path in [".wosy/client.sqlite", ".wosy/cst/nodes.sqlite"] {
            match fs::symlink_metadata(root.join(path)) {
                Ok(_) => {}
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
                Err(error) => return Err(error.into()),
            }
        }
        let custody = SourceStoreCustody::try_acquire(root)?.ok_or("incremental source store is busy")?;
        let state = SqliteSourceState::open(root, ClientSourceLimits {
            nodes: usize::MAX, encoded_bytes: usize::MAX,
        })?;
        Ok(state.capture_acknowledged_source(target)?.map(|selected| (selected, state, custody)))
    })().map_err(|error| format!("cannot open acknowledged authored CST: {error}"))?;
    let Some((selected, mut state, custody)) = lookup else { return read(None); };
    if !restore_lost_source {
        match fs::symlink_metadata(custody.store_path()) {
            Ok(_) => (),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return read(None),
            Err(error) => return Err(error.to_string()),
        }
    }
    let runtime = tokio::runtime::Builder::new_current_thread().enable_time().build().map_err(|error| error.to_string())?;
    runtime.block_on(async {
        let store = custody.open_store().map_err(|error| error.to_string())?;
        let result = async {
            let root = selected.selection().root;
            let mut view = store.snapshot(root).map_err(|error| error.to_string())?;
            if view.is_none() && restore_lost_source {
                if let Some(replay) = state.replay_captured_source(&selected).map_err(|error| error.to_string())? {
                    store.publish(root, &replay.source.delta).await.map_err(|error| error.to_string())?;
                    view = store.snapshot(root).map_err(|error| error.to_string())?;
                    if view.is_none() { return Err("replayed authored CST is absent from the selected source store".into()); }
                }
            }
            read(view.as_ref())
        }.await;
        store.close().await.map_err(|error| error.to_string())?;
        result
    })
}

fn authored_policy(categories: &[String]) -> wosy_protocol::ParserPolicy {
    wosy_protocol::ParserPolicy {
        schema: wosy_protocol::NodeId(*wosy_syntax::base_cst_schema()),
        categories: categories.to_vec(),
    }
}

pub(super) fn select_for_parse(
    root: &Path, target: &str, source: &SourceIdentity, categories: &[String],
) -> Result<Option<wosy_daemon::AuthoredFile>, String> {
    if !enabled() { return Ok(None); }
    let policy = authored_policy(categories);
    with_acknowledged_source(root, target, true, |view| match view {
        Some(view) => view.authored_parse_entry(target, source, &policy).map_err(|e| e.to_string()),
        None => Ok(None),
    })
}

pub(super) fn compile_with_selected_cst(
    root: &Path, target: &str, project: &ProjectContext, configuration: &ProjectConfiguration,
    layout: ScalarTargetLayout, exports: Option<&BTreeMap<String, String>>,
) -> Result<(LlvmPartition, Vec<SourceObservation>), String> {
    let policy = authored_policy(&project.comment_categories);
    with_acknowledged_source(root, target, false, |view| {
        let mut restored = 0_usize;
        let partition = compile_project_with_cst(root, project, configuration, layout, exports, |file, identity| {
            let Some(view) = view else { return Ok(None); };
            let found = view.authored_parse_file(target, &wosy_protocol::FileKey::from(file), identity, &policy)
                .map_err(|error| error.to_string())?.map(|file| file.cst);
            restored += usize::from(found.is_some());
            Ok(found)
        })?;
        if restored != 0 {
            eprintln!("incremental Build reused acknowledged authored CST for {restored} files in {target}");
        }
        Ok(partition)
    })
}

fn select_artifact(
    manifest: &Path, open: impl FnOnce(&Path) -> std::io::Result<Option<SelectedArtifactGeneration>>,
) -> Result<Option<SelectedArtifactGeneration>, String> {
    if !enabled() { return Ok(None); }
    let store = sibling_store(manifest.parent().ok_or("artifact manifest has no directory")?);
    match fs::symlink_metadata(&store) {
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error.to_string()),
        Ok(_) => {
            require_private_directory(&store)?;
            open(&store).map_err(|e| e.to_string())
        }
    }
}

pub(super) fn select_for_run(manifest: &Path) -> Result<Option<SelectedArtifactGeneration>, String> {
    select_artifact(manifest, SelectedArtifactGeneration::open)
}

pub(super) fn build(
    root: &Path, target: &str, profile: &str, ordinary_paths: &BuilderInputPaths,
    config: &ProjectConfiguration, config_identity: &str, artifact: &ArtifactConfig,
    artifact_profile: &ArtifactProfile, observations: &[SourceObservation], llvm: &LlvmPartition,
) -> Result<(), String> {
    let mut partition = Vec::new();
    llvm.write_text(&mut partition).map_err(|e| e.to_string())?;
    let pending = pending_builder_inputs(config, config_identity.into(), target, profile, artifact,
        artifact_profile, observations.to_vec(), blake3::hash(&partition).to_hex().to_string(), &ordinary_paths.output)?;
    let comparison = selected_source(root, target, profile, Some(&pending), false)
        .map_err(|error| format!("cannot compare the selected incremental compiler input: {error}"))?
        .ok_or("incremental Build has no acknowledged source selection")?;
    if !publish_generation(root, profile, ordinary_paths, pending, Some(&partition), comparison, false, None)? {
        return Err("incremental Build could not publish the newly compared compiler generation".into());
    }
    Ok(())
}

struct SelectedOrdinarySource {
    state: SqliteSourceState,
    acknowledged: AcknowledgedSourceGeneration,
    cut: Option<OrdinaryCompilerCut>,
    verified: Option<VerifiedCompilerPartition>,
}

pub(super) fn try_retained_partition(
    root: &Path, target: &str, profile: &str, paths: &BuilderInputPaths,
    config: &ProjectConfiguration, config_identity: &str, artifact: &ArtifactConfig,
    artifact_profile: &ArtifactProfile,
) -> Result<bool, String> {
    let manifest_path = paths.output.join("artifact-manifest.json");
    let Some(previous) = select_artifact(&manifest_path, SelectedArtifactGeneration::open_for_build)
        .map_err(|error| format!("cannot read retained compiler generation: {error}"))?
    else { return Ok(false); };
    let previous_manifest = previous.manifest();
    if previous_manifest.comptime.is_some() { return Ok(false); }
    let configuration_changed = previous_manifest.identity.configuration_identity != config_identity;
    let mut attempted = None;
    for refresh in [false, true] {
        if !refresh && configuration_changed { continue; }
        let Some(mut selected) = selected_source(root, target, profile, None, refresh)
            .map_err(|error| format!("cannot read the selected incremental compiler input: {error}"))?
        else { continue; };
        let Some(cut) = selected.cut.take() else { continue; };
        let current = (selected.acknowledged.selection().root, selected.acknowledged.generation());
        if attempted == Some(current) { break; }
        attempted = Some(current);
        let historical;
        let (certified, manifest) = match cut.retained(&previous).map_err(|error| error.to_string())? {
            Some(certified) => (certified, previous_manifest),
            None => {
                let Some((certified, prior)) = cut.retained_history(&sibling_store(&paths.output))
                    .map_err(|error| error.to_string())? else { continue; };
                historical = prior;
                (certified, historical.manifest())
            }
        };
        selected.verified = Some(certified);
        let pending = if refresh {
            let Some(pending) = selected.state.prepare_retained_ordinary_inputs(&selected.acknowledged,
                profile, &manifest.identity.llvm_input_identity, &paths.output, Duration::from_secs(120))
                .map_err(|error| error.to_string())?
            else { continue; };
            if pending.manifest.identity.configuration_identity != config_identity
                || pending.manifest.identity.artifact_identity != format!("{target}:{profile}:{}", artifact.artifact)
            {
                continue;
            }
            if pending.manifest.source_observations != manifest.source_observations {
                fn source_name(observed: &SourceObservation) -> (&str, &str, &Path) {
                    (&observed.source.project, &observed.source.package, observed.source.path.as_path())
                }
                let before: std::collections::HashMap<_, _> = manifest.source_observations.iter()
                    .map(|item| (source_name(item), &item.content_revision)).collect();
                let changed = pending.manifest.source_observations.iter()
                    .filter(|fresh| before.get(&source_name(fresh)) != Some(&&fresh.content_revision));
                if !persist_retained_cst(root, &selected.acknowledged, changed)? { continue; }
            }
            pending
        } else {
            pending_builder_inputs(config, config_identity.into(), target, profile, artifact,
                artifact_profile, manifest.source_observations.clone(), manifest.identity.llvm_input_identity.clone(), &paths.output)?
        };
        if publish_generation(root, profile, paths, pending, None, selected, true, None)? {
            return Ok(true);
        }
        // A live source edit can make the still-acknowledged cut stale.
        // Re-observe the workspace before considering a historical cut;
        // history never supplies source authority or a runnable binary.
    }
    Ok(false)
}

/// A refreshed annotation cut still publishes every changed exact authored
/// per-revision snapshot, without reparsing or substituting the old CST.
fn persist_retained_cst<'a>(
    root: &Path, source: &AcknowledgedSourceGeneration,
    changed: impl Iterator<Item = &'a SourceObservation>,
) -> Result<bool, String> {
    let Some(custody) = SourceStoreCustody::try_acquire(root).map_err(|error| error.to_string())?
        else { return Ok(false); };
    let runtime = tokio::runtime::Builder::new_current_thread().enable_time().build().map_err(|error| error.to_string())?;
    runtime.block_on(async {
        let store = custody.open_store().map_err(|error| error.to_string())?;
        let outcome = (|| {
            let Some(view) = store.snapshot(source.selection().root).map_err(|error| error.to_string())?
                else { return Ok(false); };
            for observation in changed {
                let authored = view.authored(&wosy_protocol::FileKey::from(&observation.source))
                    .map_err(|error| error.to_string())?.cst;
                let exact = compiler_source_identity(&observation.source, &observation.content_revision);
                if authored.source != exact { return Ok(false); }
                persist_cst(root, &authored.source.revision, &authored.snapshot_json_serializable())?;
            }
            Ok(true)
        })();
        store.close().await.map_err(|error| error.to_string())?;
        outcome
    })
}

pub(super) fn try_selected_comptime(
    root: &Path, target: &str, profile: &str, paths: &BuilderInputPaths,
    config_identity: &str, artifact_identity_name: &str,
) -> Result<bool, String> {
    use wosy_cli::source_state::{SelectedPairOrdinaryInputs, SelectedPairToolBudget};
    use wosy_daemon::{SelectedComptimePreparation, SourceStorageWorker};
    type BoxError = Box<dyn std::error::Error + Send + Sync>;

    if wosy_project::SelectedComptimeTools::load(root, target, profile)?.is_none() {
        return Ok(false);
    }
    enum Preparation {
        Finished(SqliteSourceState, SelectedPairOrdinaryInputs),
        Typed(SqliteSourceState, wosy_cli::source_state::AcknowledgedSourceGeneration),
        NoSites,
    }
    // Another selected route may run unsandboxed configured tools while
    // owning the source store. Never wait synchronously for that owner:
    // one of its tools could itself be this request. Contention must also
    // not silently switch a selected Build to the legacy compiler.
    let custody = SourceStoreCustody::try_acquire(root).map_err(|error| error.to_string())?
        .ok_or("selected comptime source store is busy; retry Build")?;
    let opened = (|| -> Result<_, BoxError> {
        let runtime = tokio::runtime::Builder::new_current_thread().enable_time().build()?;
        let store_path = custody.store_path();
        let store = runtime.block_on(async { custody.open_store() }).map(Arc::new)?;
        Ok((custody, runtime, store_path, store))
    })();
    let (custody, runtime, store_path, store) = opened
        .map_err(|error| format!("selected comptime source store could not open: {error}"))?;
    let budget = || SelectedPairToolBudget {
        watch_limits: wosy_project::packages::ComptimeWatchLimits {
            entries: usize::MAX, files: usize::MAX, content_bytes: u64::MAX,
        },
        evaluator_ir_bytes: usize::MAX, evaluator_module_bytes: u64::MAX, timeout: None,
    };
    let attempt = runtime.block_on(async {
        let mut state = SqliteSourceState::open(root, ClientSourceLimits { nodes: usize::MAX, encoded_bytes: usize::MAX })?;
        if !establish_local_build_source(&mut state, &store, target).await? { return Err("selected comptime did not acknowledge the current source".into()); }
        let selected = state.acknowledged_build_source(target)?.ok_or("selected comptime source is not acknowledged")?;
        let one = NonZeroUsize::MIN;
        let worker = SourceStorageWorker::new(Arc::clone(&store), tokio::runtime::Handle::current(), one, one, one)?;
        let session = worker.open_process_comptime(selected).await?.ok_or("selected comptime source lease was not acquired")?;
        let limits = BaseCstAdmissionLimits {
            records: usize::MAX, record_bytes: usize::MAX, graph_edges: usize::MAX,
            expanded_record_bytes: usize::MAX, cst_occurrences: usize::MAX, cst_depth: usize::MAX,
            authored_bytes: usize::MAX,
        };
        let result = match session.prepare_selected_wasip1_comptime(profile.to_owned(), limits, usize::MAX).await? {
            SelectedComptimePreparation::Pair(owner) => {
                state.prepare_selected_pair_ordinary_inputs(&owner, &store_path, &paths.output, budget(), || false).await?
            }
            SelectedComptimePreparation::Ordered(owner) => {
                state.prepare_selected_ordered_ordinary_inputs(&owner, &store_path, &paths.output, budget(), || false).await?
            }
            SelectedComptimePreparation::Exports(owner) => {
                state.prepare_selected_exports_ordinary_inputs(&owner, &store_path, &paths.output, budget(), || false).await?
            }
            // The verified authored module roster chooses this path
            // before evaluator preparation, not after a refused evaluator.
            SelectedComptimePreparation::ProjectTyped => {
                let exact = state.capture_acknowledged_source(target)?
                    .ok_or("typed project comptime source changed before preparation")?;
                return Ok(Preparation::Typed(state, exact));
            }
            SelectedComptimePreparation::NoSites => return Ok(Preparation::NoSites),
            SelectedComptimePreparation::Refused(reason) => {
                return Err(format!("selected comptime was refused: {reason:?}").into());
            }
        };
        let result = result.ok_or("selected comptime did not produce a current builder input")?;
        Ok::<_, BoxError>(Preparation::Finished(state, result))
    });
    let close = match Arc::into_inner(store) {
        Some(store) => runtime.block_on(store.close()).map_err(|error| error.to_string()),
        None => Err("incremental comptime worker retained the source store".into()),
    };
    drop(runtime);
    drop(custody);
    close.map_err(|error| format!("selected comptime source store close failed: {error}"))?;
    let (state, result) = match attempt.map_err(|error| error.to_string())? {
        Preparation::NoSites => return Ok(false),
        Preparation::Typed(mut state, exact) => {
            let result = state.prepare_selected_typed_ordinary_inputs(&exact, target, profile, &store_path,
                &paths.output, budget()).map_err(|error| error.to_string())?
                .ok_or("selected project comptime did not produce a current builder input")?;
            (state, result)
        }
        Preparation::Finished(state, inputs) => (state, inputs),
    };
    let pending = result.inputs();
    let identity = &pending.manifest.identity;
    if identity.configuration_identity != config_identity
        || identity.artifact_identity != format!("{target}:{profile}:{artifact_identity_name}")
    {
        return Err("selected comptime builder identity changed during preparation".into());
    }
    let (source, pending, partition, _runtime, compiler_partition) = result.into_builder_inputs();
    let selected = SelectedOrdinarySource { state, acknowledged: source, cut: None, verified: None };
    publish_generation(root, profile, paths, pending, Some(&partition), selected,
        false, Some(compiler_partition))
}

fn publish_generation(
    root: &Path, profile: &str, ordinary_paths: &BuilderInputPaths,
    mut pending: PendingBuilderInputs, partition: Option<&[u8]>,
    mut selected: SelectedOrdinarySource, warm: bool,
    comptime_partition: Option<wosy_cli::source_state::SelectedComptimePartitionReceipt>,
) -> Result<bool, String> {
    fs::create_dir_all(&ordinary_paths.output).map_err(|e| e.to_string())?;
    let destination = sibling_store(&ordinary_paths.output);
    private_directory(&destination)?;
    let stage = StagedArtifactGeneration::create(&destination).map_err(|e| e.to_string())?;
    let paths = BuilderInputPaths::new(stage.output_dir());
    pending.manifest.executable = paths.output.join("main");
    let selected_comptime = pending.manifest.comptime.is_some();
    if !selected.state.revalidate_ordinary_build_inputs(
        &selected.acknowledged, profile, &pending, Duration::from_secs(120),
    ).map_err(|error| error.to_string())? {
        return if warm && !selected_comptime { Ok(false) }
            else { Err("workspace changed before incremental build".into()) };
    }
    if warm {
        eprintln!("incremental build reused compiler LLVM for {}", selected.acknowledged.selection().root.hex());
    }
    let verified = if selected_comptime {
        comptime_partition.as_ref().map(|partition| partition.verified())
    } else {
        selected.verified.as_ref()
    }.ok_or("incremental Build has no verified compiler projection")?;
    let execution = ExecutedOrdinaryGeneration::execute(
        root, stage, pending, partition, profile, selected.acknowledged, verified,
    )?;
    let builder_elapsed = execution.builder_elapsed();
    if selected.state.publish_ordinary_build_generation(profile, execution,
        Duration::from_secs(120), usize::MAX).map_err(|e| e.to_string())?.is_none()
    {
        return Err("workspace changed during incremental build".into());
    }
    if let Some(partition) = comptime_partition {
        eprintln!("incremental build {} compiler LLVM after {} current comptime (LLVM {} us; evaluator tools {} us; final builder {} us)",
            if partition.reused() { "reused" } else { "compiled" },
            if partition.evaluator_reused() { "reusing" } else { "executing" }, partition.llvm_elapsed().as_micros(),
            partition.tools_elapsed().as_micros(), builder_elapsed.as_micros());
    }
    Ok(true)
}

fn selected_source(
    root: &Path, target: &str, profile: &str, pending: Option<&PendingBuilderInputs>, refresh: bool,
) -> Result<Option<SelectedOrdinarySource>, Box<dyn std::error::Error + Send + Sync>> {
    let mut runtime = tokio::runtime::Builder::new_current_thread();
    runtime.enable_time();
    if pending.is_some() { runtime.enable_io(); }
    let session = runtime.build()?;
    let Some(custody) = SourceStoreCustody::try_acquire(root)? else {
        if pending.is_some() { return Err("incremental source store is busy".into()); }
        return Ok(None);
    };
    session.block_on(async {
        let source_started = Instant::now();
        let mut state = SqliteSourceState::open(root, ClientSourceLimits { nodes: usize::MAX, encoded_bytes: usize::MAX })?;
        let store = Arc::new(custody.open_store()?);
        let result = async {
            let source = if pending.is_some() || refresh {
                stage_local_build_source(&mut state, &store, target).await?
            } else {
                state.capture_acknowledged_source(target)?
            };
            let Some(source) = source else { return Ok(None); };
            // The selected immutable graph never grants permission to use
            // stale workspace files. Publication still matches the live
            // selected generation and current manifest/builder configuration.
            let cut = OrdinaryCompilerCut::observe(&store, &source, profile)?;
            Ok::<_, Box<dyn std::error::Error + Send + Sync>>(Some((source, cut)))
        }.await;
        // SurrealKV's owner moves to the private child serially. Nothing
        // in the parent keeps this store open across process activation.
        Arc::try_unwrap(store).map_err(|_| "ordinary source publication retained its store")?.close().await?;
        let Some((staged, mut cut)) = result? else { return Ok(None); };
        let Some(pending) = pending else {
            return Ok(Some(SelectedOrdinarySource { state, acknowledged: staged, cut, verified: None }));
        };
        let source_elapsed = source_started.elapsed();
        let child_started = Instant::now();
        let Some((compared, replayed)) = compare_owned_child(&mut state, &custody, target, profile, pending).await? else { return Ok(None); };
        let source = compared.source().clone();
        if source.selection() != staged.selection() || source.generation() != staged.generation() { return Ok(None); }
        if cut.is_none() && replayed {
            // The exact graph did not exist when the source cut was staged.
            // Replay has closed; read its immutable root, never a newer cut.
            let store = custody.open_store()?;
            let observed = OrdinaryCompilerCut::observe(&store, &source, profile);
            store.close().await?;
            cut = observed?;
        }
        eprintln!("incremental compiler LLVM compared over local Unix socket for {target}:{profile} in an owned compiler process{} (source store {} us; owned comparison {} us)",
            if replayed { " after source replay" } else { "" },
            source_elapsed.as_micros(), child_started.elapsed().as_micros());
        Ok(Some(SelectedOrdinarySource { state, acknowledged: source, cut: None,
            verified: Some(VerifiedCompilerPartition::from_comparison(compared, cut.as_ref())) }))
    })
}
