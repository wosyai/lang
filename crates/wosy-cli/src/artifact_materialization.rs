//! Install the external builder's binary under its own verified digest.
//! A late build cannot replace a newer selection, and builder intermediates
//! are private to that invocation rather than committed artifact contents.
use crate::{
    artifact_selection::{self, LocalArtifact, Selection},
    daemon_client::{copy_partition, DaemonClient},
    incremental_project::Completed,
    target_manifest::{self, ExecutionPlan},
};
use std::{
    collections::BTreeMap, ffi::OsStr, fs::{self, File, OpenOptions}, future::Future, io::{self, Read}, path::{Component, Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering}, time::Duration,
};
use wosy_project::incremental_state::ClientState;
use wosy_protocol::{Artifact, Identity, Outcome};

pub struct Materialized {
    pub variant: Identity,
    pub executable: PathBuf,
    pub digest: Identity,
    pub rebuilt: bool,
}

pub struct VariantOutput<'a> {
    pub executable_name: &'a OsStr,
    pub plan: ExecutionPlan,
}

pub struct BranchRetention<'a> {
    pub branch: &'a str,
    /// Read when this Build starts; a concurrent newer pin is not ours
    /// to replace, even when the older builder eventually succeeds.
    pub previous: Option<Identity>,
}

pub struct BuildOutput<'a> {
    pub project: &'a Path,
    pub worktree: &'a str,
    /// Canonical executable name for each declared reachable variant.
    pub variants: BTreeMap<Identity, VariantOutput<'a>>,
    pub target: wosy_protocol::CommandTarget,
    pub transfer_chunk: u32,
    pub maximum_ir_bytes: u64,
    /// Chosen below the host lease and idle deadlines. External builders
    /// can take arbitrarily longer than a lease without losing their root.
    pub renew_every: Duration,
    pub retention: Option<BranchRetention<'a>>,
}

/// Preserve physical per-variant reuse while publishing Run selection only
/// for a complete Build target. A failed last builder cannot leave the
/// successfully assembled main artifact appearing runnable on its own.
pub async fn materialize<F, Fut>(
    daemon: &mut DaemonClient,
    selected: BuildOutput<'_>,
    completed: &Completed,
    mut build: F,
) -> io::Result<Vec<Materialized>>
where
    F: FnMut(Identity, PathBuf, PathBuf) -> Fut,
    Fut: Future<Output = io::Result<()>>,
{
    if completed.preparation_rejected || completed.result.outcome != Outcome::Accepted
        || completed.result.witness.is_some()
    {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "cannot materialize a rejected Build"));
    }
    if selected.renew_every.is_zero() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "artifact lease renewal interval must be positive"));
    }
    let variants = &completed.result.artifacts;
    let expected: std::collections::BTreeSet<_> = variants.iter().map(|artifact| artifact.variant).collect();
    if expected.is_empty() || expected.len() != variants.len() || !expected.iter().eq(selected.variants.keys()) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "client does not have exactly the Build artifact set"));
    }
    for variant in selected.variants.values() { validate_name(variant.executable_name)?; }
    let mut state = ClientState::open(selected.project).map_err(io::Error::other)?;
    if !state.current_build_candidate(selected.worktree, &completed.revision, completed.result.snapshot.0)
        .map_err(io::Error::other)?
    {
        return Err(io::Error::new(io::ErrorKind::Interrupted, "Build result no longer selects this target"));
    }
    let mut artifacts = Vec::with_capacity(variants.len());
    for artifact in variants {
        let name = selected.variants[&artifact.variant].executable_name;
        artifacts.push(materialize_variant(daemon, &selected, completed, artifact, name, &state,
            |ir, output| build(artifact.variant, ir, output)).await?);
    }
    let mut published = Vec::with_capacity(artifacts.len());
    for (requested, built) in variants.iter().zip(&artifacts) {
        let execution = &selected.variants[&built.variant];
        let executable = built.executable.strip_prefix(selected.project).map_err(io::Error::other)?.to_path_buf();
        published.push(target_manifest::Binary {
            variant: built.variant, recipe: requested.key, codegen: requested.codegen,
            partition: requested.partition, digest: built.digest, executable, plan: execution.plan.clone(),
        });
    }
    published.sort_by_key(|entry| entry.variant);
    let manifest = target_manifest::stage(selected.project, &target_manifest::Manifest {
        target: selected.target.clone(), build_root: completed.result.snapshot, event: Identity(completed.revision.event_id()),
        input: Identity(completed.revision.roots.input), executable_source: Identity(completed.revision.roots.executable),
        variants: published,
    })?;
    artifact_selection::remember(&mut state, selected.worktree, &completed.revision,
        completed.result.snapshot, variants.iter().zip(&artifacts).map(|(requested, built)| (requested, built.digest)), manifest)?;
    retain_branch(daemon, &mut state, &selected, completed).await?;
    Ok(artifacts)
}

async fn materialize_variant<Fut>(
    daemon: &mut DaemonClient, selected: &BuildOutput<'_>, completed: &Completed,
    artifact: &Artifact, executable_name: &OsStr, state: &ClientState,
    build: impl FnOnce(PathBuf, PathBuf) -> Fut,
) -> io::Result<Materialized>
where Fut: Future<Output = io::Result<()>>,
{
    let existing = state.artifact_selection(selected.worktree, artifact.variant.0)
        .map_err(io::Error::other)?.map(LocalArtifact::from);
    let store = selected.project.join(".wosy/artifacts/content");
    let executable_for = |digest| artifact_path(&store, executable_name, digest);
    if let Some(old) = &existing {
        let executable = executable_for(old.binary);
        if let Selection::RetainLocal { binary, .. } = artifact_selection::select(artifact, Some(old), &executable)? {
            return Ok(Materialized { variant: artifact.variant, executable, digest: binary, rebuilt: false });
        }
    }
    renew_build_lease(daemon, completed).await?;
    fs::create_dir_all(&store)?;
    let staging = Staging::create(&store)?;
    let ir_path = staging.0.join("partition.ll");
    let ir = OpenOptions::new().write(true).create_new(true).open(&ir_path)?;
    // Use the rooted streaming path for every size. Validate the complete
    // digest before exposing the path to the external builder.
    copy_partition(daemon, completed.result.snapshot, artifact.key, artifact.partition,
        selected.transfer_chunk, selected.maximum_ir_bytes, ir).await?;
    let output = staging.0.join("output");
    fs::create_dir(&output)?;
    let mut builder = std::pin::pin!(build(ir_path, output.clone()));
    loop {
        match tokio::time::timeout(selected.renew_every, builder.as_mut()).await {
            Ok(result) => { result?; break; }
            Err(_) => renew_build_lease(daemon, completed).await?,
        }
    }
    let binary = output.join(executable_name);
    let digest = digest_file(&binary)?;
    File::open(&binary)?.sync_all()?;
    let executable = executable_for(digest);
    let destination = executable.parent().ok_or_else(|| io::Error::other("artifact path has no destination"))?;
    fs::create_dir_all(destination)?;
    match fs::hard_link(&binary, &executable) {
        Ok(()) => {}
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
            if digest_file(&executable)? != digest {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "existing artifact disagrees with its address"));
            }
        }
        Err(error) => return Err(error),
    }
    File::open(destination)?.sync_all()?;
    File::open(&store)?.sync_all()?;
    Ok(Materialized { variant: artifact.variant, executable, digest, rebuilt: true })
}

/// Use the published Build root's actual renewable lease, not whichever
/// Check or Parse may since have selected the workspace's latest source.
async fn renew_build_lease(daemon: &mut DaemonClient, completed: &Completed) -> io::Result<()> {
    use wosy_protocol::{Request, Response};
    match daemon.request(Request::Renew { root: completed.result.snapshot, lease: completed.result.lease.id }).await? {
        Response::Retained => Ok(()),
        Response::MissingBase => Err(io::Error::new(io::ErrorKind::NotFound, "the selected Build root's lease expired")),
        Response::Failed { message } => Err(io::Error::other(message)),
        _ => Err(io::Error::new(io::ErrorKind::InvalidData, "no Build lease extension was acknowledged")),
    }
}

/// Call only after the verified binary has been selected on this source
/// event. A daemon-emitted IR partition alone is not a compiled branch.
async fn retain_branch(
    daemon: &mut DaemonClient, state: &mut ClientState, selected: &BuildOutput<'_>, completed: &Completed,
) -> io::Result<()> {
    let Some(retention) = &selected.retention else { return Ok(()); };
    if state.current_build_candidate(selected.worktree, &completed.revision, completed.result.snapshot.0)
        .map_err(io::Error::other)?
    {
        crate::retention::set_automatic(daemon, state,
            wosy_protocol::AutomaticPin::LatestBuild { branch: retention.branch.to_owned() },
            retention.previous, Some(completed.result.snapshot)).await?;
    }
    Ok(())
}

fn validate_name(name: &OsStr) -> io::Result<()> {
    let mut parts = Path::new(name).components();
    if !matches!(parts.next(), Some(Component::Normal(part)) if part == name) || parts.next().is_some() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected one executable filename"));
    }
    Ok(())
}

fn artifact_path(store: &Path, name: &OsStr, digest: Identity) -> PathBuf {
    store.join(blake3::Hash::from_bytes(digest.0).to_hex().as_str()).join(name)
}

pub struct RunReady {
    pub project: PathBuf,
    pub executable: PathBuf,
    pub manifest: PathBuf,
    pub runner: wosy_project::RunnerConfig,
    pub runtime_permissions: Vec<String>,
    pub runtime_mounts: Vec<wosy_project::comptime_config::ComptimeMount>,
}

impl RunReady {
    /// Construct the configured Unix runner invocation, without running it
    /// or starting a compiler. The caller owns the actual command lifecycle.
    pub fn runner_command(
        &self, arguments: impl IntoIterator<Item = std::ffi::OsString>,
    ) -> io::Result<std::process::Command> {
        if self.runner.argv_transport.is_some() {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "runner transport does not apply to Unix"));
        }
        let command = self.runner.command.first()
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "selected runner command is empty"))?;
        let mut process = std::process::Command::new(command);
        process.current_dir(&self.project).args(self.runner.command.iter().skip(1)).args(&self.runner.args)
            .env("WOSY_ARTIFACT_EXECUTABLE", &self.executable).arg(&self.manifest).arg("--").args(arguments);
        Ok(process)
    }
}

/// Reobserve files and profile only when this worktree has a selected Build.
/// A stale or missing binary is an error; this path never opens the daemon,
/// invokes Build or Check, or asks the builder to repair the selection.
pub fn select_current_run(
    target: crate::project_sources::LocalTarget, executable_name: &OsStr,
) -> Result<RunReady, crate::workspace_observer::ObservationError> {
    use crate::workspace_observer::observe_canonical_sources;
    use wosy_protocol::{artifact_variant, Projection};
    let selected = target.selected;
    let worktree = selected.worktree_key()?;
    let project = selected.project.root.clone();
    let mut sqlite = ClientState::open(&project)?;
    let no_manifest = || io::Error::new(io::ErrorKind::NotFound, "no manifest selected for the current Build");
    let current = sqlite.current(&worktree)?.ok_or_else(no_manifest)?;
    sqlite.runnable_manifest(&worktree, &current)?.ok_or_else(no_manifest)?;
    let command = selected.inputs.target.as_ref().ok_or_else(||
        io::Error::new(io::ErrorKind::InvalidInput, "Run has no resolved target/profile"))?;
    let (_, artifact, profile, _) = selected.configuration.artifact_profile(&command.target, &command.profile)
        .map_err(io::Error::other)?;
    let runner = selected.configuration.runners.get(&profile.run_runner).cloned()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "Run profile references an unknown runner"))?;
    let variant = artifact_variant(&target.package, &command.target, &artifact.artifact, &command.profile)?;
    let command = command.clone();
    let backend = profile.backend.clone();
    let output = profile.output.clone();
    let builder = selected.configuration.builders.get(&profile.builder).ok_or_else(||
        io::Error::new(io::ErrorKind::InvalidInput, "Run profile references an unknown builder"))?;
    let builder_identity = blake3::Hash::from_bytes(wosy_project::compilation_selection::builder_identity(builder)
        .map_err(io::Error::other)?).to_hex().to_string();
    let runtime_permissions = selected.runtime_permissions.clone();
    let runtime_mounts = selected.runtime_mounts.clone();
    let cst = crate::cst_store::CstStore::open(&project)?;
    let (inputs, files) = crate::project_sources::observe_target(&cst, &mut sqlite, &worktree, selected, Projection::Build)?;
    let observed = observe_canonical_sources(&mut sqlite, &cst, &worktree, inputs, Projection::Build, files)?;
    let revision = &observed.request.local;
    let registered = sqlite.runnable_manifest(&worktree, revision)?.ok_or_else(no_manifest)?;
    let (manifest, contents) = target_manifest::load(&project, Identity(registered.bytes))?;
    if contents.target != command || contents.build_root.0 != registered.root
        || contents.event.0 != revision.event_id() || contents.input.0 != revision.roots.input
        || contents.executable_source.0 != revision.roots.executable
    {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "target manifest is not the selected Build event").into());
    }
    let binary = contents.variants.iter().find(|entry| entry.variant == variant)
        .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "target manifest is missing its selected executable"))?;
    let selected_artifact = sqlite.runnable_artifact(&worktree, revision, variant.0)?
        .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "no binary selected for the current target revision"))?;
    let expected = Identity(selected_artifact.binary);
    let executable = artifact_path(&project.join(".wosy/artifacts/content"), executable_name, expected);
    validate_name(executable_name)?;
    if binary.digest != expected || binary.recipe.0 != selected_artifact.graph_key
        || binary.codegen.0 != selected_artifact.codegen || binary.partition.0 != selected_artifact.partition
        || executable.strip_prefix(&project).ok() != Some(binary.executable.as_path())
        || binary.plan.backend != backend || binary.plan.output != output || binary.plan.builder_identity != builder_identity
        || binary.plan.runner != runner || binary.plan.permissions != runtime_permissions || binary.plan.mounts != runtime_mounts
        || digest_file(&executable)? != expected
    {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "execution plan or executable disagrees with the selected Build").into());
    }
    Ok(RunReady { project, executable, manifest, runner, runtime_permissions, runtime_mounts })
}

fn digest_file(path: &Path) -> io::Result<Identity> {
    if !fs::symlink_metadata(path)?.file_type().is_file() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "builder output is not a regular file"));
    }
    let mut file = File::open(path)?;
    let mut hash = blake3::Hasher::new();
    let mut chunk = [0u8; 64 * 1024];
    loop {
        let n = file.read(&mut chunk)?;
        if n == 0 { break; }
        hash.update(&chunk[..n]);
    }
    Ok(Identity(*hash.finalize().as_bytes()))
}

struct Staging(PathBuf);
impl Staging {
    fn create(root: &Path) -> io::Result<Self> {
        static SERIAL: AtomicU64 = AtomicU64::new(0);
        let serial = SERIAL.fetch_add(1, Ordering::Relaxed);
        let path = root.join(format!(".build-{}-{serial}", std::process::id()));
        fs::create_dir(&path)?;
        Ok(Self(path))
    }
}
impl Drop for Staging {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

#[cfg(test)]
mod preflight_tests;
