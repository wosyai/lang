//! Custody over one actual ordinary builder run, not an immutable tool image.
use crate::source_state::AcknowledgedSourceGeneration;
use super::{invoke_unpublished_builder, BuilderInputPaths, PendingBuilderInputs};
use std::{fs, path::{Path, PathBuf}, time::{Duration, Instant}};
use wosy_project::{PreparedArtifactGeneration, StagedArtifactGeneration};

/// Owns one successful builder invocation and its still-unpublished output.
/// No constructor accepts a caller-supplied exit status or previous binary.
/// This is not an attestation of the builder's transitive inputs or behavior.
pub struct ExecutedOrdinaryGeneration {
    source: Option<AcknowledgedSourceGeneration>,
    inputs: PendingBuilderInputs,
    prepared: PreparedArtifactGeneration,
    manifest_path: PathBuf,
    builder_elapsed: Duration,
}

impl ExecutedOrdinaryGeneration {
    pub fn execute(
        project: &Path, mut stage: StagedArtifactGeneration, inputs: PendingBuilderInputs,
        partition: &[u8], source: Option<AcknowledgedSourceGeneration>,
        compiler_partition_key: Option<&blake3::Hash>,
    ) -> Result<Self, String> {
        if source.is_none() && (inputs.manifest.comptime.is_some() || compiler_partition_key.is_some()) {
            return Err("unselected ordinary build cannot publish a selected compiler receipt".into());
        }
        if source.as_ref().is_some_and(|source| Path::new(&source.selection().project) != project) {
            return Err("ordinary builder source does not belong to this workspace".into());
        }
        if !stage.is_workspace_subdirectory(project).map_err(|error| error.to_string())? {
            return Err("ordinary builder output is outside its selected workspace".into());
        }
        let identity = &inputs.manifest.identity;
        let digest = blake3::hash(partition);
        if digest.to_hex().as_str() != identity.llvm_input_identity {
            return Err("ordinary builder partition differs from its selected LLVM identity".into());
        }
        let paths = BuilderInputPaths::new(stage.output_dir());
        if inputs.manifest.executable != paths.output.join("main") {
            return Err("ordinary builder output does not match its reservation".into());
        }
        let runtime = wosy_compiler::core_runtime(&identity.backend, &identity.output)?;
        stage.materialize_llvm_inputs(partition, runtime.as_bytes()).map_err(|error| error.to_string())?;
        let started = Instant::now();
        invoke_unpublished_builder(project, &paths, &inputs)?;
        let builder_elapsed = started.elapsed();
        fs::remove_file(&paths.pending_manifest).map_err(|error| error.to_string())?;
        if let Some(key) = compiler_partition_key {
            // Only retained compiler LLVM; never emit a tool or binary
            // cache receipt from an ordinary, unsealed tool environment.
            let _ = stage.record_compiler_partition(key, &identity.llvm_input_identity);
        }
        let prepared = stage.prepare(&inputs.manifest).map_err(|error| error.to_string())?;
        Ok(Self { source, inputs, prepared, manifest_path: paths.output.join("artifact-manifest.json"), builder_elapsed })
    }

    pub fn builder_elapsed(&self) -> Duration { self.builder_elapsed }

    /// Only the ordinary no-comparison fallback uses this path. It validates
    /// the live manifest, without claiming an acknowledged generation.
    pub fn publish_without_selection(
        self, validate_current: impl FnOnce(&Path) -> Result<(), String>,
    ) -> Result<PathBuf, String> {
        if self.source.is_some() {
            return Err("selected builder output requires its source-generation reservation".into());
        }
        validate_current(&self.manifest_path)?;
        self.prepared.publish().map_err(|error| error.to_string())
    }

    pub(crate) fn into_selected_parts(self)
        -> Option<(AcknowledgedSourceGeneration, PendingBuilderInputs, PreparedArtifactGeneration)>
    {
        Some((self.source?, self.inputs, self.prepared))
    }
}
