//! Exactly the ordinary no-cache builder inputs. No invocation or publication.
use std::{borrow::Cow, path::{Path, PathBuf}};
use wosy_project::{ArtifactConfig, ArtifactIdentity, ArtifactManifest, ArtifactProfile, BuilderConfig,
    ProjectConfiguration, SourceObservation};

#[cfg(target_os = "linux")]
mod ordinary_generation;
#[cfg(target_os = "linux")]
pub use ordinary_generation::{ExecutedOrdinaryGeneration, OrdinaryCompilerCut, VerifiedCompilerPartition};

/// Invoke the already-selected builder without publishing a generation.
pub fn invoke_unpublished_builder(
    root: &std::path::Path,
    paths: &BuilderInputPaths,
    inputs: &PendingBuilderInputs,
) -> Result<(), String> {
    let pending_bytes = serde_json::to_vec_pretty(&inputs.manifest).map_err(|error| error.to_string())?;
    std::fs::write(&paths.pending_manifest, pending_bytes).map_err(|error| error.to_string())?;
    invoke_configured_builder(root, paths, inputs)
}

fn invoke_configured_builder(root: &Path, paths: &BuilderInputPaths, inputs: &PendingBuilderInputs) -> Result<(), String> {
    let arguments = paths.arguments();
    invoke_direct(root, &inputs.builder.command, &inputs.builder.args, &arguments.each_ref().map(|arg| arg.as_ref()))
}

fn invoke_direct(
    root: &std::path::Path,
    command: &[String],
    configured_args: &[String],
    args: &[&str],
) -> Result<(), String> {
    let executable = command
        .first()
        .ok_or_else(|| "configured command is empty".to_owned())?;
    let mut process = std::process::Command::new(executable);
    process
        .current_dir(root)
        .args(command.iter().skip(1))
        .args(configured_args)
        .args(args);
    let status = process
        .status()
        .map_err(|error| format!("failed to invoke {executable}: {error}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("{executable} exited with {status}"))
    }
}

pub struct BuilderInputPaths {
    pub output: PathBuf,
    pub partition: PathBuf,
    pub runtime: PathBuf,
    pub pending_manifest: PathBuf,
}

impl BuilderInputPaths {
    pub fn new(output: PathBuf) -> Self {
        Self {
            partition: output.join("partition.ll"),
            runtime: output.join("runtime.ll"),
            pending_manifest: output.join("artifact-manifest.pending.json"),
            output,
        }
    }

    pub fn arguments(&self) -> [Cow<'_, str>; 4] {
        [&self.partition, &self.output, &self.pending_manifest, &self.runtime].map(|path| path.to_string_lossy())
    }
}

/// The ordinary Build's manifest and literal command configuration; no
/// codegen cache key, materialization, or authority to skip a builder.
pub struct PendingBuilderInputs {
    pub manifest: ArtifactManifest,
    pub builder: BuilderConfig,
}

pub fn pending_builder_inputs(
    configuration: &ProjectConfiguration, configuration_identity: String, target: &str, profile: &str,
    artifact: &ArtifactConfig, artifact_profile: &ArtifactProfile, source_observations: Vec<SourceObservation>,
    llvm_input_identity: String, output: &Path,
) -> Result<PendingBuilderInputs, String> {
    let source_identity = wosy_project::source_identity(&source_observations);
    let (identity, builder) = artifact_identity(configuration_identity, configuration, target, profile,
        artifact, artifact_profile, source_identity, llvm_input_identity)?;
    Ok(PendingBuilderInputs {
        manifest: ArtifactManifest { identity, executable: output.join("main"), source_observations, comptime: None, committed_builder_output: None },
        builder: builder.clone(),
    })
}

/// Ordinary configuration, literal command and canonical source evidence
/// taken from the same exact live observation, never from the remote reply.
pub(crate) struct ObservedBuilderBasis {
    pub project: PathBuf,
    pub configuration: ProjectConfiguration,
    pub configuration_identity: String,
    pub source: Vec<SourceObservation>,
}

pub fn project_configuration_identity(
    manifest: &[u8],
    configuration: &ProjectConfiguration,
) -> Result<String, String> {
    let manifest_identity = blake3::hash(manifest);
    // A manifest that declared source_root used to route its own namespaces
    // from the project root. Do not accept a pre-change artifact that observed
    // those other files, even if they still exist with the original bytes.
    let manifest_identity = if configuration.module_source_root.is_some() {
        blake3::Hasher::new()
            .update(b"wosy-selected-package-namespace-root-v1\0")
            .update(manifest_identity.as_bytes())
            .finalize()
    } else {
        manifest_identity
    };
    if configuration.resolved_packages.is_empty() {
        return Ok(manifest_identity.to_hex().to_string());
    }
    fn field(hasher: &mut blake3::Hasher, bytes: &[u8]) {
        hasher.update(&(bytes.len() as u64).to_le_bytes());
        hasher.update(bytes);
    }
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"wosy-package-closure-v2\0");
    hasher.update(manifest_identity.as_bytes());
    hasher.update(&(configuration.resolved_packages.len() as u64).to_le_bytes());
    for (name, package) in &configuration.resolved_packages {
        let source_root: std::path::PathBuf = package.identity.path.as_path().components()
            .filter_map(|component| match component {
                std::path::Component::Normal(name) => Some(name),
                _ => None,
            }).collect();
        field(&mut hasher, name.as_bytes());
        field(&mut hasher, source_root.as_os_str().as_encoded_bytes());
        if let Some(pin) = &package.git_pin_identity {
            field(&mut hasher, b"git");
            field(&mut hasher, pin.as_bytes());
            let patches = package.patch_stack_id
                .ok_or_else(|| format!("Git dependency {name} has no verified patch stack"))?;
            field(&mut hasher, patches.as_bytes());
        } else {
            field(&mut hasher, b"local");
            let local = package.local_root_identity.as_ref()
                .ok_or_else(|| format!("local dependency {name} has no canonical path"))?;
            field(&mut hasher, local.as_os_str().as_encoded_bytes());
        }
        hasher.update(&(package.dependencies.len() as u64).to_le_bytes());
        for dependency in &package.dependencies {
            field(&mut hasher, dependency.as_bytes());
        }
    }
    let identity = hasher.finalize();
    Ok(identity.to_hex().to_string())
}

fn artifact_identity<'a>(
    configuration_identity: String,
    configuration: &'a ProjectConfiguration,
    target: &str,
    profile: &str,
    artifact: &wosy_project::ArtifactConfig,
    artifact_profile: &wosy_project::ArtifactProfile,
    source_identity: String,
    llvm_input_identity: String,
) -> Result<(ArtifactIdentity, &'a BuilderConfig), String> {
    let builder = configuration
        .builders
        .get(&artifact_profile.builder)
        .ok_or_else(|| format!("builder {} is missing", artifact_profile.builder))?;
    let runner = configuration
        .runners
        .get(&artifact_profile.run_runner)
        .ok_or_else(|| format!("runner {} is missing", artifact_profile.run_runner))?;
    Ok((ArtifactIdentity {
        source_identity,
        configuration_identity,
        artifact_identity: format!("{target}:{profile}:{}", artifact.artifact),
        backend: artifact_profile.backend.clone(),
        output: artifact_profile.output.clone(),
        builder_identity: serde_json::to_string(builder).map_err(|error| error.to_string())?,
        runner_identity: serde_json::to_string(runner).map_err(|error| error.to_string())?,
        llvm_input_identity,
        compiler_identity: compiler_identity(),
        llvm_identity: llvm_identity(),
        builder_toolchain_identity: builder.toolchain_identity.clone(),
    }, builder))
}

/// Older CLI builds ignored unknown manifest fields. Force them to reject
/// the multi-site generation instead of running after checking only site 1.
pub fn expected_artifact_compiler_identity(comptime: Option<&wosy_project::ArtifactComptimeObservation>) -> String {
    let mut identity = compiler_identity();
    if comptime.is_some_and(|observed| !observed.additional_sites.is_empty()) {
        identity.push_str(":ordered-comptime-v1");
    }
    identity
}

const TYPED_RECEIPT_MARKER: &str = ":typed-terminal-receipt-v1:";

/// Commit exact evaluator evidence and its ordinary LLVM partition without
/// another file or a new manifest schema. This is a consistency commitment,
/// not a signature or an input-closure guarantee for an opaque builder.
pub fn checked_typed_artifact_compiler_identity(
    observation: &wosy_project::ArtifactComptimeObservation, partition: &str,
    target: &str, profile: &str,
) -> Result<String, String> {
    if observation.observed_evaluators.len() != observation.additional_sites.len() + 1
        || observation.observed_evaluators.iter().all(|item| item.typed_scalar.is_some())
        || !wosy_protocol::ComptimeResultRoot::matches_observed_artifact(observation, target, profile)
            .map_err(|error| error.to_string())?
    {
        return Err("retained typed evaluator result roster is incomplete or inconsistent".into());
    }
    let mut sites = std::collections::BTreeSet::new();
    if std::iter::once(observation.site.as_str())
        .chain(observation.additional_sites.iter().map(|site| site.site.as_str()))
        .zip(&observation.observed_evaluators)
        .any(|(name, evaluator)| name.is_empty() || !sites.insert(name)
            || evaluator.typed_scalar.as_ref().is_some_and(|value| value.site != name))
    {
        return Err("retained typed evaluator result roster repeats a site".into());
    }
    let mut digest = blake3::Hasher::new_derive_key("Wosy persisted typed ordinary evaluator evidence v1");
    serde_json::to_writer(&mut digest, &(target, profile, partition, observation))
        .map_err(|error| error.to_string())?;
    Ok(format!("{}{TYPED_RECEIPT_MARKER}{}", expected_artifact_compiler_identity(Some(observation)), digest.finalize().to_hex()))
}

pub fn revalidated_artifact_compiler_identity(
    manifest: &ArtifactManifest, target: &str, profile: &str,
) -> Result<String, String> {
    if let Some((recorded_compiler, recorded_commitment)) = manifest.identity.compiler_identity.split_once(TYPED_RECEIPT_MARKER) {
        let observation = manifest.comptime.as_ref().ok_or("retained typed evaluator observation is missing")?;
        let expected = checked_typed_artifact_compiler_identity(observation, &manifest.identity.llvm_input_identity, target, profile)?;
        let (_, expected_commitment) = expected.split_once(TYPED_RECEIPT_MARKER)
            .ok_or("expected typed evaluator commitment is missing")?;
        if recorded_compiler.is_empty() || recorded_commitment != expected_commitment {
            return Err("retained typed evaluator commitment does not match its generation".into());
        }
        // Validate the record independently of whether its compiler is current.
        // The caller compares the full recomputed identity before reuse or Run.
        return Ok(expected);
    }
    // Generations published by the earlier typed frontdoor did not commit
    // all observer fields, but their existing roster can still be checked.
    if let Some(observation) = &manifest.comptime {
        if !observation.observed_evaluators.is_empty()
            && observation.observed_evaluators.iter().all(|item| item.typed_scalar.is_none())
        {
            checked_typed_artifact_compiler_identity(observation, &manifest.identity.llvm_input_identity, target, profile)?;
        }
    }
    Ok(expected_artifact_compiler_identity(manifest.comptime.as_ref()))
}

pub fn compiler_identity() -> String {
    wosy_compiler::COMPILER_IDENTITY.to_owned()
}

pub fn llvm_identity() -> String {
    wosy_compiler::LLVM_ADAPTER_IDENTITY.to_owned()
}
