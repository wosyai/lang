//! Custody over one actual ordinary builder run, not an immutable tool image.
use crate::source_state::AcknowledgedSourceGeneration;
use super::{invoke_configured_builder, BuilderInputPaths, PendingBuilderInputs};
use std::{fs, path::{Path, PathBuf}, time::{Duration, Instant}};
use wosy_project::{PreparedArtifactGeneration, StagedArtifactGeneration};

/// Owns one successful builder invocation and its still-unpublished output.
/// No constructor accepts a caller-supplied exit status or previous binary.
/// This is not an attestation of the builder's transitive inputs or behavior.
pub struct ExecutedOrdinaryGeneration {
    source: Option<AcknowledgedSourceGeneration>,
    inputs: PendingBuilderInputs,
    prepared: PreparedArtifactGeneration,
    builder_elapsed: Duration,
}

impl ExecutedOrdinaryGeneration {
    pub fn execute(
        project: &Path, mut stage: StagedArtifactGeneration, mut inputs: PendingBuilderInputs,
        partition: Option<&[u8]>, profile: &str, source: Option<AcknowledgedSourceGeneration>,
        verified: Option<&VerifiedCompilerPartition>,
    ) -> Result<Self, String> {
        if inputs.manifest.committed_builder_output.is_some() {
            return Err("ordinary builder observation must come from this execution".into());
        }
        if source.is_none() && (inputs.manifest.comptime.is_some() || verified.is_some()) {
            return Err("unselected ordinary build cannot publish a selected compiler receipt".into());
        }
        if source.as_ref().is_some_and(|source| Path::new(&source.selection().project) != project) {
            return Err("ordinary builder source does not belong to this workspace".into());
        }
        if !stage.is_workspace_subdirectory(project).map_err(|error| error.to_string())? {
            return Err("ordinary builder output is outside its selected workspace".into());
        }
        let identity = &inputs.manifest.identity;
        let supplied_digest;
        let (partition, digest) = match (partition, verified) {
            (Some(bytes), _) => {
                supplied_digest = blake3::hash(bytes).to_hex();
                (bytes, supplied_digest.as_str())
            }
            (None, Some(receipt)) => (receipt.retained.as_deref()
                .ok_or("verified receipt does not own retained LLVM bytes")?, receipt.digest.as_str()),
            (None, None) => return Err("ordinary builder requires materialized LLVM".into()),
        };
        if digest != identity.llvm_input_identity {
            return Err("ordinary builder partition differs from its selected LLVM identity".into());
        }
        if let Some(source) = source.as_ref() {
            if !verified.is_some_and(|verified| verified.matches(source, profile, digest)) {
                return Err("ordinary builder input differs from its verified compiler projection".into());
            }
        }
        let paths = BuilderInputPaths::new(stage.output_dir());
        if inputs.manifest.executable != paths.output.join("main") {
            return Err("ordinary builder output does not match its reservation".into());
        }
        let runtime = wosy_compiler::core_runtime(&identity.backend, &identity.output)?;
        let pending = serde_json::to_vec_pretty(&inputs.manifest).map_err(|error| error.to_string())?;
        stage.materialize_owned_builder_inputs(partition, runtime.as_bytes(), &pending).map_err(|error| error.to_string())?;
        let started = Instant::now();
        invoke_configured_builder(project, &paths, &inputs)?;
        let builder_elapsed = started.elapsed();
        stage.finish_owned_builder_inputs().map_err(|error| error.to_string())?;
        let mut output = stage.capture_output().map_err(|error| error.to_string())?;
        inputs.manifest.committed_builder_output = Some(output.committed_observation().map_err(|error| error.to_string())?);
        if let Some(key) = verified.and_then(|verified| verified.key.as_ref()) {
            // Only retained compiler LLVM; never emit a tool or binary
            // cache receipt from an ordinary, unsealed tool environment.
            let _ = stage.record_compiler_partition(key, &identity.llvm_input_identity);
        }
        let prepared = stage.prepare_with_output(&inputs.manifest, output).map_err(|error| error.to_string())?;
        Ok(Self { source, inputs, prepared, builder_elapsed })
    }

    pub fn builder_elapsed(&self) -> Duration { self.builder_elapsed }

    /// Only the ordinary no-comparison fallback uses this path. It validates
    /// the live manifest, without claiming an acknowledged generation.
    pub fn publish_without_selection(
        self, validate_current: impl FnOnce(&wosy_project::ArtifactManifest) -> Result<(), String>,
    ) -> Result<PathBuf, String> {
        if self.source.is_some() {
            return Err("selected builder output requires its source-generation reservation".into());
        }
        // Reobserve the workspace against the exact typed builder input,
        // not against a second read of an unpublished scratch pathname.
        validate_current(&self.inputs.manifest)?;
        self.prepared.publish().map_err(|error| error.to_string())
    }

    pub(crate) fn into_selected_parts(self)
        -> Option<(AcknowledgedSourceGeneration, PendingBuilderInputs, PreparedArtifactGeneration)>
    {
        Some((self.source?, self.inputs, self.prepared))
    }
}

/// Exact rooted no-comptime compiler projection. It is not evidence that
/// a particular LLVM partition was produced until comparison or readback.
pub struct OrdinaryCompilerCut {
    source: AcknowledgedSourceGeneration,
    profile: String,
    key: blake3::Hash,
    runtime: wosy_protocol::NodeId,
}

impl OrdinaryCompilerCut {
    pub fn observe(
        store: &wosy_daemon::SourceStore, source: &AcknowledgedSourceGeneration, profile: &str,
    ) -> Result<Option<Self>, Box<dyn std::error::Error + Send + Sync>> {
        let Some(view) = store.snapshot(source.selection().root)? else { return Ok(None); };
        let Some(inputs) = view.ordinary_executable_llvm_inputs(profile)? else { return Ok(None); };
        let image = wosy_protocol::compiler_image_digest(fs::File::open("/proc/self/exe")?)?;
        // The child confirms the exact LLVM bytes already emitted by the
        // client. The receipt retains that client result; it cannot assign
        // the client's mapped-runtime identity to arbitrary child-only IR.
        let Some(runtime) = wosy_daemon::current_compiler_runtime_fingerprint() else { return Ok(None); };
        let mut key = blake3::Hasher::new_derive_key("Wosy ordinary executable no-comptime compiler result v5");
        key.update(&image.0).update(&runtime.0).update(&inputs.0);
        Ok(Some(Self { source: source.clone(), profile: profile.to_owned(), key: key.finalize(), runtime }))
    }

    fn compiler_runtime_matches(&self) -> bool {
        wosy_daemon::current_compiler_runtime_fingerprint() == Some(self.runtime)
    }

    pub fn retained(
        &self, prior: &wosy_project::SelectedArtifactGeneration,
    ) -> std::io::Result<Option<VerifiedCompilerPartition>> {
        if prior.manifest().comptime.is_some() || !self.compiler_runtime_matches() { return Ok(None); }
        let Some(bytes) = prior.retained_compiler_partition(&self.key)? else { return Ok(None); };
        if !self.compiler_runtime_matches() { return Ok(None); }
        let digest = prior.manifest().identity.llvm_input_identity.clone();
        let mut verified = VerifiedCompilerPartition::issued(self.source.clone(), &self.profile, digest, Some(self.key));
        verified.retained = Some(bytes);
        Ok(Some(verified))
    }

    pub fn retained_history(
        &self, store: &Path,
    ) -> std::io::Result<Option<(VerifiedCompilerPartition, wosy_project::SelectedArtifactGeneration)>> {
        let Some(prior) = wosy_project::SelectedArtifactGeneration::open_compiler_history(store, &self.key)? else {
            return Ok(None);
        };
        Ok(self.retained(&prior)?.map(|verified| (verified, prior)))
    }

    fn for_comparison(&self, source: &AcknowledgedSourceGeneration, profile: &str) -> Option<blake3::Hash> {
        (self.source.selection() == source.selection() && self.source.generation() == source.generation()
            && self.profile == profile && self.compiler_runtime_matches()).then_some(self.key)
    }
}

/// LLVM-only authority tied to the actual producer's exact source delivery.
/// It is not an artifact cache key or a builder-toolchain attestation.
pub struct VerifiedCompilerPartition {
    source: AcknowledgedSourceGeneration,
    profile: String,
    digest: String,
    key: Option<blake3::Hash>,
    retained: Option<Vec<u8>>,
}

impl VerifiedCompilerPartition {
    pub(crate) fn issued(source: AcknowledgedSourceGeneration, profile: &str, digest: String, key: Option<blake3::Hash>) -> Self {
        Self { source, profile: profile.to_owned(), digest, key, retained: None }
    }

    pub fn from_comparison(
        comparison: crate::local_build_daemon::ComparedOrdinaryLlvm, cut: Option<&OrdinaryCompilerCut>,
    ) -> Self {
        let (source, profile, digest) = comparison.into_parts();
        let key = cut.and_then(|cut| cut.for_comparison(&source, &profile));
        Self::issued(source, &profile, digest, key)
    }

    fn matches(&self, source: &AcknowledgedSourceGeneration, profile: &str, digest: &str) -> bool {
        self.source.selection() == source.selection() && self.source.generation() == source.generation()
            && self.profile == profile && self.digest == digest
    }
}
