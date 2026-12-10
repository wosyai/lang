//! Common client and daemon interpretation of a resolved target. The host
//! must still authenticate the workspace before comparing a wire request.
use crate::{compile_parameters, comptime_config, CompilationMetadata, ProjectConfiguration, ProjectContext, ResolvedPackage, TargetLayout};
use std::{collections::BTreeMap, path::Path};

pub const CHECKED_ACCESS_POLICY: &str = "checked_access.w";
pub const INTEGER_MODES_POLICY: &str = "integer_modes.w";

pub struct Selection {
    pub project: ProjectContext,
    pub configuration: ProjectConfiguration,
    pub target: String,
    pub profile: String,
    pub target_layout: TargetLayout,
    pub check_dependency: Option<crate::dependency_checks::PrimaryCheck>,
    pub runtime_permissions: Vec<String>,
    pub runtime_mounts: Vec<comptime_config::ComptimeMount>,
    pub statement_limit: i64,
    pub parameter_overrides: BTreeMap<String, String>,
    pub compile_parameters: compile_parameters::Parameters,
    pub project_configuration: [u8; 32],
    manifest_digest: [u8; 32],
    pub dependency_inputs: [u8; 32],
    pub profile_inputs: [u8; 32],
    /// Stable within one local workspace; the revision is a separate event.
    pub local_package: [u8; 32],
    /// Git dependencies are addressed by their verified pin plus exact patch
    /// and source root. Local dependencies belong to the actual resolved path.
    pub package_sources: BTreeMap<(String, String), [u8; 32]>,
}

impl Selection {
    pub fn load(
        root: &Path, target: Option<&str>, profile: Option<&str>, overrides: &BTreeMap<String, String>,
    ) -> Result<Self, String> {
        let root = root.canonicalize().map_err(|error| format!("cannot resolve workspace root: {error}"))?;
        let (configuration, manifest, metadata) = ProjectConfiguration::load_compilation_metadata(&root)?;
        let target = configuration.resolve_target(target)?;
        let selected = manifest.as_table().get("targets").and_then(|targets| targets.as_table())
            .and_then(|targets| targets.get(&target)).and_then(|target| target.as_table())
            .ok_or_else(|| "resolved target has no declaration".to_owned())?;
        let profile = profile.or_else(|| selected.get("default_profile").and_then(|value| value.as_str()))
            .filter(|value| !value.is_empty()).ok_or_else(|| "selected target has no default profile".to_owned())?;
        let profile = profile.to_owned();
        let (_target, _artifact, artifact_profile, target_profile) =
            configuration.artifact_profile(&target, &profile)?;
        let target_layout = artifact_profile.target_layout()?;
        let (runtime_permissions, runtime_mounts) = comptime_config::runtime_capabilities(
            &root, manifest.as_table(), &target, &target_profile.main_artifact, &profile)?;
        let profile_inputs = fingerprint("Wosy selected compilation profile v1",
            &(&target, &profile, target_profile, artifact_profile, overrides))?;
        let compile_parameters = compile_parameters::Parameters::load(
            manifest.as_table(), selected, compile_parameters::profile_table(selected, &profile)?,
            overrides, configuration.resolved_packages.keys().cloned(),
        )?;
        let statement_limit = comptime_config::lowered_statement_limit(manifest.as_table())?;
        let project = ProjectContext::from_manifest(&root, &target, manifest.as_table())?;
        let root_name = root.to_str().ok_or_else(|| "workspace identity is not UTF-8".to_owned())?;
        let local_package = fingerprint("Wosy workspace package identity v1", &(root_name, &project.package))?;
        let mut package_sources = BTreeMap::new();
        let mut dependencies = BTreeMap::new();
        for (binding, resolved) in &configuration.resolved_packages {
            let address = package_address(resolved)?;
            package_sources.insert((resolved.identity.project.clone(), binding.clone()), address);
            dependencies.insert(binding, (address, &resolved.dependencies, &resolved.comment_categories));
        }
        let project_configuration = match metadata {
            CompilationMetadata { manifest, lock, metadata } =>
                fingerprint("Wosy project compiler metadata v1", &(manifest, lock, metadata))?,
        };
        let dependency_inputs = fingerprint("Wosy selected dependency closure v1", &(&metadata.lock, dependencies))?;
        package_sources.insert((root_name.to_owned(), project.package.clone()), local_package);
        Ok(Self { project, configuration, target, profile, target_layout, check_dependency: None, runtime_permissions, runtime_mounts, statement_limit,
            parameter_overrides: overrides.clone(), compile_parameters, project_configuration, dependency_inputs,
            manifest_digest: metadata.manifest, profile_inputs, local_package, package_sources })
    }
    /// The logical artifact name selected by the primary flow. Never the
    /// manifest's key for that artifact and never a backend/cache identity.
    /// Package-wide Check callers must not substitute this for another flow.
    pub fn primary_artifact_name(&self) -> Result<&str, String> {
        if let Some(dependency) = &self.check_dependency { return Ok(&dependency.main_artifact_name); }
        let (_, artifact, _, _) = self.configuration.artifact_profile(&self.target, &self.profile)?;
        Ok(&artifact.artifact)
    }

    pub fn comptime_package_matches(&self, package: [u8; 32], dependency_binding: Option<&str>) -> bool {
        let Some(binding) = dependency_binding else { return package == self.local_package; };
        let Some(resolved) = self.configuration.resolved_packages.get(binding) else { return false; };
        self.package_sources.get(&(resolved.identity.project.clone(), binding.to_owned())) == Some(&package)
    }

    /// Resolve only the watch rules of the actual owning package plus the
    /// consumer's qualified additions. All file content is still observed
    /// by the client before running the evaluator, not by the daemon.
    pub fn comptime_watches(
        &self, binding: Option<&str>, identifier: &str,
    ) -> Result<crate::comptime_watch::SelectedWatches, String> {
        use crate::comptime_watch::{SelectedWatches, WatchRules};
        let root = &self.project.root;
        let consumer = self.reopen_selected_manifest()?;
        let (owner, rules) = if let Some(binding) = binding {
            let package = self.configuration.resolved_packages.get(binding)
                .ok_or_else(|| format!("comptime watch owner {binding:?} is not resolved"))?;
            let manifest = crate::dependency_checks::manifest(package)?;
            let manifest = toml_edit::ImDocument::parse(manifest).map_err(|error| error.to_string())?;
            (package.project_root.clone(), WatchRules::selected(manifest.as_table(), consumer.as_table(), Some(binding), identifier)?)
        } else {
            (root.clone(), WatchRules::selected(consumer.as_table(), consumer.as_table(), None, identifier)?)
        };
        Ok(SelectedWatches::new(owner, root.clone(), rules))
    }

    /// The profile selected by the consuming command supplies builder,
    /// runner, and build capabilities. Even dependency evaluation cannot
    /// pick a command from its own manifest or from the daemon payload.
    pub fn comptime_commands(&self) -> Result<comptime_config::ComptimeCommands<'_>, String> {
        let manifest = self.reopen_selected_manifest()?;
        comptime_config::selected(&self.project.root, &self.configuration, manifest.as_table(),
            &self.target, &self.profile).map(comptime_config::ComptimeProfile::commands)
    }

    /// Recheck only the configuration identity captured in this selection.
    /// A missing/invalid observation is different from a known change.
    pub fn comptime_manifest_is_current(&self) -> Result<bool, String> {
        let snapshot = crate::packages::ProjectSnapshot::reader(&self.project.root)?;
        Ok(*blake3::hash(snapshot.manifest()?.as_bytes()).as_bytes() == self.manifest_digest)
    }

    fn reopen_selected_manifest(&self) -> Result<toml_edit::ImDocument<String>, String> {
        let snapshot = crate::packages::ProjectSnapshot::reader(&self.project.root)?;
        let manifest = snapshot.manifest()?;
        if *blake3::hash(manifest.as_bytes()).as_bytes() != self.manifest_digest {
            return Err("consuming manifest changed during comptime selection".into());
        }
        toml_edit::ImDocument::parse(manifest).map_err(|error| error.to_string())
    }

    /// Compare the exact manifest of the independent dependency selected by
    /// the reader. A move to another manifest requires an actual re-observation.
    pub fn check_dependency(mut self, binding: &str, manifest: [u8; 32]) -> Result<Option<Self>, String> {
        let selected = crate::dependency_checks::PrimaryCheck::selected(&self, binding)?;
        if selected.manifest != manifest { return Ok(None); }
        self.profile_inputs = Self::dependency_profile_identity(self.profile_inputs, &selected)?;
        self.target_layout = selected.target_layout;
        self.check_dependency = Some(selected);
        Ok(Some(self))
    }

    pub fn dependency_profile_identity(
        consumer_profile: [u8; 32], selection: &crate::dependency_checks::PrimaryCheck,
    ) -> Result<[u8; 32], String> {
        fingerprint("Wosy selected dependency Check profile v1", &(consumer_profile, selection))
    }

}

fn package_address(package: &ResolvedPackage) -> Result<[u8; 32], String> {
    if let Some(pin) = &package.git_pin_identity {
        let patch = package.patch_stack_id.ok_or_else(|| format!("package {} has no patch identity", package.name))?;
        fingerprint("Wosy pinned package source address v1",
            &(pin.as_bytes(), patch.as_bytes(), package.identity.path.as_path()))
    } else {
        let local = package.local_root_identity.as_ref()
            .ok_or_else(|| format!("package {} has no resolved local root", package.name))?;
        fingerprint("Wosy local package source address v1", &(local, &package.identity.path))
    }
}

fn fingerprint(domain: &'static str, value: &impl serde::Serialize) -> Result<[u8; 32], String> {
    let bytes = serde_json::to_vec(value).map_err(|error| error.to_string())?;
    let mut digest = blake3::Hasher::new_derive_key(domain);
    digest.update(&bytes);
    Ok(*digest.finalize().as_bytes())
}


/// Stable across local daemon restarts but invalid after replacing the
/// workspace directory. The Unix host separately verifies its peer UID.
#[cfg(unix)]
pub fn local_workspace_identity(root: &Path) -> std::io::Result<(std::path::PathBuf, [u8; 32])> {
    use std::os::unix::fs::MetadataExt;
    let root = root.canonicalize()?;
    let dir = std::fs::symlink_metadata(&root)?;
    if !dir.is_dir() {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "registered workspace must be a directory"));
    }
    let mut id = blake3::Hasher::new_derive_key("Wosy native workspace scope v1");
    id.update(root.as_os_str().as_encoded_bytes());
    id.update(&dir.dev().to_be_bytes());
    id.update(&dir.ino().to_be_bytes());
    Ok((root, *id.finalize().as_bytes()))
}

/// Builder identity is part of both the daemon's codegen recipe and the
/// client's selected artifact manifest. Runner configuration is not included.
pub fn builder_identity(builder: &crate::BuilderConfig) -> Result<[u8; 32], serde_json::Error> {
    let mut hash = blake3::Hasher::new_derive_key("Wosy resolved artifact builder v1");
    hash.update(&serde_json::to_vec(builder)?);
    Ok(*hash.finalize().as_bytes())
}
