//! The client, not the daemon, runs the consuming target's explicitly
//! selected evaluator builder and runner. A dependency cannot supply a
//! command through the fragment protocol.
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fs,
    io::{self, Read},
    path::{Component, Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
};
use wosy_project::{comptime_config::ComptimeMount, BuilderConfig, RunnerConfig};
use wosy_protocol::{ComptimeFragment, ComptimeResult, Identity, comptime_key::EffectiveComptimeInputs};

// A builder always emits to the manifest's module path, regardless of its
// object format. A selected runner receives that same manifest.
const MODULE_NAME: &str = "evaluator";

#[derive(Debug)]
struct InputsChanged;

impl std::fmt::Display for InputsChanged {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("effective comptime inputs changed")
    }
}

impl std::error::Error for InputsChanged {}

fn inputs_changed() -> io::Error { io::Error::new(io::ErrorKind::Interrupted, InputsChanged) }

pub(crate) fn is_inputs_changed(error: &io::Error) -> bool {
    error.get_ref().is_some_and(|cause| cause.is::<InputsChanged>())
}


pub struct SelectedEnvironment<'a> {
    pub root: &'a Path,
    pub builder: &'a BuilderConfig,
    pub runner: &'a RunnerConfig,
    pub permissions: &'a [String],
    pub mounts: &'a [ComptimeMount],
    pub parameters: &'a BTreeMap<String, serde_json::Value>,
    /// Derived from selected IR, compiler config, actual watched files and
    /// granted capabilities, independently of the daemon's expectation.
    pub effective_inputs: &'a EffectiveComptimeInputs,
    pub max_result_bytes: usize,
}

#[derive(Serialize)]
struct Manifest<'a> {
    module: &'a Path,
    parameters: &'a BTreeMap<String, serde_json::Value>,
    permissions: &'a [String],
    mounts: &'a [ComptimeMount],
    specialization: Identity,
}

#[derive(Deserialize, Serialize)]
struct Stored {
    module: Identity,
    value: Identity,
}

/// Bind a daemon-selected declaration to the same consuming profile that
/// authorized the command. The message carries no builder, runner or path.
pub fn admitted_command<'a>(
    selection: &'a wosy_project::compilation_selection::Selection,
    fragment: &ComptimeFragment,
) -> io::Result<(wosy_project::comptime_config::ComptimeCommands<'a>, wosy_project::comptime_watch::SelectedWatches)> {
    admitted_declaration(selection, &fragment.declaration)
}

fn admitted_declaration<'a>(
    selection: &'a wosy_project::compilation_selection::Selection,
    authored: &wosy_protocol::ComptimeDeclaration,
) -> io::Result<(wosy_project::comptime_config::ComptimeCommands<'a>, wosy_project::comptime_watch::SelectedWatches)> {
    let binding = authored.dependency_binding.as_deref();
    if !selection.comptime_package_matches(authored.package.0, binding) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "comptime declaration is not in the admitted package resolution"));
    }
    let configuration_error = |error: String| match selection.comptime_manifest_is_current() {
        Ok(false) => inputs_changed(),
        // Do not treat failed reads or invalid declarations as evidence of
        // a changed input. They retain the real underlying diagnostic.
        _ => io::Error::other(error),
    };
    let commands = selection.comptime_commands().map_err(configuration_error)?;
    let watches = selection.comptime_watches(binding, &authored.identifier).map_err(configuration_error)?;
    Ok((commands, watches))
}

/// Read only the files selected by the current consuming manifest. The
/// value does not contain daemon graph ids or grant the runner access.
pub fn observe_watches(
    selection: &wosy_project::compilation_selection::Selection,
    declaration: &wosy_protocol::ComptimeDeclaration,
) -> io::Result<wosy_protocol::comptime_key::WatchIdentities> {
    let (_, watches) = admitted_declaration(selection, declaration)?;
    let rules = watches.rules();
    let observed = watches.observe()?;
    wosy_protocol::comptime_key::WatchIdentities::observed(declaration, Identity(selection.local_package),
        &rules.owner, &rules.consumer, &observed.owner, &observed.consumer)
}

/// Observe the exact resolved owner and consumer roots for a selected
/// declaration, before either looking for a retained value or running it.
pub fn observe_watch_report(
    selection: &wosy_project::compilation_selection::Selection,
    declaration: &wosy_protocol::ComptimeDeclaration,
) -> io::Result<wosy_protocol::comptime_key::WatchReport> {
    let (_, selected) = admitted_declaration(selection, declaration)?;
    let rules = selected.rules();
    let observed_rules = wosy_protocol::comptime_key::WatchIdentities::rule_identity(
        declaration, Identity(selection.local_package), &rules.owner, &rules.consumer,
    )?;
    let observed = selected.observe()?;
    Ok(wosy_protocol::comptime_key::WatchReport {
        declaration: declaration.clone(), observed_rules,
        owner_files: observed.owner,
        consumer_files: observed.consumer,
    })
}

/// The challenge names authored declarations, not paths to read. Client
/// package resolution selects the actual owner and consumer roots.
pub fn observe_watch_challenge(
    selection: &wosy_project::compilation_selection::Selection,
    challenge: &wosy_protocol::comptime_key::WatchChallenge,
) -> io::Result<wosy_protocol::comptime_key::WatchBatch> {
    challenge.validate()?;
    let reports = challenge.declarations.iter().map(|declaration| observe_watch_report(selection, declaration))
        .collect::<io::Result<Vec<_>>>()?;
    let batch = wosy_protocol::comptime_key::WatchBatch { preparation: challenge.preparation, reports };
    challenge.admits(&batch)?;
    Ok(batch)
}

/// The observed watch set is refreshed before accepting a warm result
/// as well as before running a miss. This compares content and policy,
/// not timestamps or whether the runner happened to execute.
pub fn verify_watch_round(
    selection: &wosy_project::compilation_selection::Selection,
    reports: &[wosy_protocol::comptime_key::WatchReport],
) -> io::Result<()> {
    let mut selected = std::collections::BTreeSet::new();
    for prior in reports {
        if !selected.insert(&prior.declaration) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "duplicate watch report for one comptime declaration"));
        }
        let current = observe_watch_report(selection, &prior.declaration)?;
        if current != *prior { return Err(inputs_changed()); }
    }
    Ok(())
}

/// Stock invocation uses only commands and watched paths admitted by the
/// consuming selection. The compiler adapter supplies the graph identities
/// for the typed evaluator IR and these freshly observed client inputs.
pub fn evaluate_admitted(
    selection: &wosy_project::compilation_selection::Selection,
    preparation: Identity,
    fragment: ComptimeFragment,
    max_result_bytes: usize,
    validate_value: impl Fn(&[u8]) -> io::Result<()>,
) -> io::Result<ComptimeResult> {
    let declaration = fragment.declaration.clone();
    let specialization = fragment.specialization;
    let compiler_inputs = fragment.compiler_inputs;
    let parameters: BTreeMap<String, serde_json::Value> = serde_json::from_slice(&fragment.parameter_values_json)
        .map_err(io::Error::other)?;
    if serde_json::to_vec(&parameters).map_err(io::Error::other)? != fragment.parameter_values_json {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "compile-time parameters are not canonical"));
    }

    // Always derive the mutable watch inputs here. The canonical compiler
    // adapter supplies its selected IR/context, never the client's watches.
    let observed_inputs = |commands: &wosy_project::comptime_config::ComptimeCommands<'_>,
        watches: &wosy_project::comptime_watch::SelectedWatches| -> io::Result<EffectiveComptimeInputs> {
        let rules = watches.rules();
        let observed = watches.observe()?;
        let selection_evidence = wosy_project::comptime_config::ComptimeCommandEvidence::selected(selection, commands)
            .map_err(io::Error::other)?;
        let watches = wosy_protocol::comptime_key::WatchIdentities::observed(
            &declaration, Identity(selection.local_package), &rules.owner, &rules.consumer,
            &observed.owner, &observed.consumer,
        )?;
        Ok(EffectiveComptimeInputs::for_selection(
            &declaration, specialization, compiler_inputs, selection_evidence.fingerprints().into(), watches,
        ))
    };
    let (commands, watches) = admitted_command(selection, &fragment)?;
    let effective_inputs = observed_inputs(&commands, &watches)?;
    let selected = SelectedEnvironment {
        root: &selection.project.root, builder: commands.builder, runner: commands.runner,
        permissions: &commands.permissions, mounts: &commands.mounts, parameters: &parameters, max_result_bytes,
        effective_inputs: &effective_inputs,
    };
    evaluate(&selected, preparation, fragment, || {
        let (commands, watches) = admitted_declaration(selection, &declaration)?;
        observed_inputs(&commands, &watches)
    }, validate_value)
}

/// The compiler daemon supplied the canonical emitted LLVM partition.
/// The client can select the builder, but never emits or reinterprets IR.
pub fn evaluate(
    selected: &SelectedEnvironment<'_>,
    preparation: Identity,
    fragment: ComptimeFragment,
    reobserve_inputs: impl Fn() -> io::Result<EffectiveComptimeInputs>,
    validate_value: impl Fn(&[u8]) -> io::Result<()>,
) -> io::Result<ComptimeResult> {
    if !selected.root.is_absolute() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "comptime requires the resolved consuming project directory"));
    }
    let effective = selected.effective_inputs.identity()?;
    if fragment.declaration != selected.effective_inputs.declaration()
        || fragment.specialization.0 != selected.effective_inputs.specialize
        || fragment.compiler_inputs != selected.effective_inputs.compiler_inputs()
        || wosy_protocol::comptime_key::parameters_identity(&fragment.parameter_values_json) != fragment.compiler_inputs.compile_parameters
        || serde_json::to_vec(selected.parameters).map_err(io::Error::other)? != fragment.parameter_values_json
    {
        return Err(io::Error::new(io::ErrorKind::InvalidData,
            "evaluator request belongs to another package-local specialization"));
    }
    let verify_inputs = || -> io::Result<()> {
        if fragment.expected_inputs != effective || &reobserve_inputs()? != selected.effective_inputs {
            return Err(inputs_changed());
        }
        Ok(())
    };
    verify_inputs()?;
    let key = blake3::Hash::from_bytes(effective.0).to_hex().to_string();
    let cache = selected.root.join(".wosy/comptime/v2");
    let destination = cache.join(key);
    if let Some(bytes) = read_existing(&destination, selected.max_result_bytes)? {
        validate_value(&bytes)?;
        verify_inputs()?;
        return Ok(value(preparation, &fragment, bytes));
    }
    fs::create_dir_all(&cache)?;
    let temporary = Staging::create(&cache)?;
    let ir = temporary.0.join("evaluator.ll");
    let manifest_path = temporary.0.join("comptime-manifest.json");
    let module = temporary.0.join(MODULE_NAME);
    fs::write(&ir, &fragment.evaluator_ir)?;
    let manifest = Manifest {
        module: &module, parameters: selected.parameters, permissions: selected.permissions,
        mounts: selected.mounts, specialization: fragment.specialization,
    };
    fs::write(&manifest_path, serde_json::to_vec(&manifest).map_err(io::Error::other)?)?;
    let built = command(selected.root, &selected.builder.command, &selected.builder.args)?
        .arg(&ir).arg(&temporary.0).arg(&manifest_path)
        .env("WOSY_EVALUATOR_EXECUTABLE", &module).stdin(Stdio::null()).status()?;
    if !built.success() { return Err(io::Error::other(format!("comptime builder exited {built}"))); }
    let module_hash = digest(fs::File::open(&module)?)?;
    let mut runner = command(selected.root, &selected.runner.command, &selected.runner.args)?
        .arg(&manifest_path)
        .env("WOSY_EVALUATOR_EXECUTABLE", &module)
        .env("WOSY_EVALUATOR_EXTRA_CAPABILITIES",
            if selected.permissions.is_empty() && selected.mounts.is_empty() { "0" } else { "1" })
        .stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::inherit()).spawn()?;
    let out = runner.stdout.take().ok_or_else(|| io::Error::other("runner did not expose stdout"))?;
    let bytes = match read_bounded(out, selected.max_result_bytes) {
        Ok(bytes) => bytes,
        Err(error) => {
            let _ = runner.kill();
            let _ = runner.wait();
            return Err(error);
        }
    };
    let status = runner.wait()?;
    if !status.success() { return Err(io::Error::other(format!("comptime runner exited {status}"))); }
    validate_value(&bytes)?;
    // Do not label the result with identities observed before a toolchain,
    // permission or watched-input change while the evaluator was running.
    verify_inputs()?;
    let stored = Stored { module: module_hash, value: Identity(*blake3::hash(&bytes).as_bytes()) };
    fs::write(temporary.0.join("value"), &bytes)?;
    fs::write(temporary.0.join("digests.json"), serde_json::to_vec(&stored).map_err(io::Error::other)?)?;
    fs::remove_file(ir)?;
    fs::remove_file(manifest_path)?;
    if let Err(error) = fs::rename(&temporary.0, &destination) {
        let Some(published) = read_existing(&destination, selected.max_result_bytes)? else { return Err(error); };
        if published != bytes {
            return Err(io::Error::new(io::ErrorKind::InvalidData,
                "equal comptime inputs yielded different concurrently evaluated values"));
        }
        verify_inputs()?;
    }
    Ok(value(preparation, &fragment, bytes))
}

fn value(preparation: Identity, fragment: &ComptimeFragment, value: Vec<u8>) -> ComptimeResult {
    ComptimeResult { preparation, fragment: fragment.fragment, specialization: fragment.specialization,
        effective_inputs: fragment.expected_inputs, value }
}

fn command(root: &Path, configured: &[String], arguments: &[String]) -> io::Result<Command> {
    let (program, fixed) = configured.split_first()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "selected command is empty"))?;
    let path = Path::new(program);
    let project_relative = path.is_relative() && (path.components().count() > 1
        || matches!(path.components().next(), Some(Component::CurDir)));
    let mut command = if project_relative { Command::new(root.join(path)) } else { Command::new(path) };
    command.current_dir(root).args(fixed).args(arguments);
    Ok(command)
}

fn read_existing(directory: &Path, limit: usize) -> io::Result<Option<Vec<u8>>> {
    let metadata = match fs::read(directory.join("digests.json")) {
        Ok(bytes) => bytes,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error),
    };
    let stored: Stored = serde_json::from_slice(&metadata).map_err(io::Error::other)?;
    let bytes = read_bounded(fs::File::open(directory.join("value"))?, limit)?;
    if stored.value.0 != *blake3::hash(&bytes).as_bytes()
        || stored.module != digest(fs::File::open(directory.join(MODULE_NAME))?)?
    {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "retained evaluator or value digest mismatch"));
    }
    Ok(Some(bytes))
}

fn read_bounded(input: impl Read, limit: usize) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    input.take(limit.saturating_add(1) as u64).read_to_end(&mut bytes)?;
    if bytes.len() > limit { return Err(io::Error::other("comptime value exceeds the selected byte budget")); }
    Ok(bytes)
}

fn digest(input: impl Read) -> io::Result<Identity> {
    let mut input = input;
    let mut buffer = [0u8; 64 * 1024];
    let mut digest = blake3::Hasher::new();
    loop {
        let count = input.read(&mut buffer)?;
        if count == 0 { break; }
        digest.update(&buffer[..count]);
    }
    Ok(Identity(*digest.finalize().as_bytes()))
}

struct Staging(PathBuf);
impl Staging {
    fn create(root: &Path) -> io::Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let path = root.join(format!(".stage-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        fs::create_dir(&path)?;
        Ok(Self(path))
    }
}
impl Drop for Staging {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn changed_watches_are_detected_before_emitting_or_running_the_evaluator() {
        let project = std::env::current_dir().unwrap();
        // Neither command may run; only the received request and a changed
        // watch identity are needed to exercise this cancellation.
        let builder = BuilderConfig { command: vec![], args: vec![], toolchain_identity: "fixture".into() };
        let runner = RunnerConfig { command: vec![], args: vec![], argv_transport: None };
        let leaf = Identity([2; 32]);
        let input = EffectiveComptimeInputs {
            package: [1; 32], identifier: "compiler_bundle".into(), dependency_binding: None,
            fragment_ir: leaf, result_schema: leaf, specialize: [3; 32], consumed_values: leaf,
            target_and_profile: leaf, runner_and_toolchain: leaf,
            compile_parameters: wosy_protocol::comptime_key::parameters_identity(b"{}"),
            build_permissions: leaf, comptime_builder: leaf, watch_rules: leaf,
            matching_files: [("owner/watched.txt".into(), leaf)].into(),
        };
        let fragment = ComptimeFragment {
            declaration: input.declaration(), fragment: Identity([4; 32]), specialization: Identity(input.specialize),
            evaluator_ir: vec![1], compiler_inputs: input.compiler_inputs(), parameter_values_json: b"{}".to_vec(), expected_inputs: input.identity().unwrap(),
        };
        let selection = SelectedEnvironment {
            root: &project, builder: &builder, runner: &runner, permissions: &[], mounts: &[],
            parameters: &BTreeMap::new(), effective_inputs: &input, max_result_bytes: 64,
        };
        let mut changed = input.clone();
        changed.matching_files.insert("owner/watched.txt".into(), Identity([5; 32]));
        let result = evaluate(&selection, Identity([6; 32]), fragment,
            || Ok(changed.clone()),
            |_| panic!("no evaluator result exists for superseded inputs"));
        let error = result.unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::Interrupted);
        assert!(is_inputs_changed(&error));
        assert!(!is_inputs_changed(&io::Error::new(io::ErrorKind::Interrupted, "an unrelated OS interruption")));
    }
}
