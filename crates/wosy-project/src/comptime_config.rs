//! The command and capabilities are selected from the consuming target's
//! pinned profile. Dependency evaluator fragments cannot override them.
use crate::{BuilderConfig, ProjectConfiguration, RunnerConfig};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use toml_edit::{Item, Table, Value};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MountAccess { Read, ReadWrite }

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ComptimeMount {
    pub host_path: PathBuf,
    pub guest_path: String,
    pub access: MountAccess,
}

pub struct ComptimeProfile<'config, 'manifest> {
    pub builder: &'config BuilderConfig,
    pub runner: &'config RunnerConfig,
    pub permissions: Vec<String>,
    pub mounts: Vec<ComptimeMount>,
    /// Resolved compile-time parameters still add source defaults, package
    /// namespaces and CLI overrides. This is the target-specific table only.
    pub params: Option<&'manifest Table>,
}

pub struct ComptimeCommands<'config> {
    pub builder: &'config BuilderConfig,
    pub runner: &'config RunnerConfig,
    pub permissions: Vec<String>,
    pub mounts: Vec<ComptimeMount>,
}

/// Exact selected command descriptions. Both client and daemon obtain these
/// from the ordinary consuming target resolver, never from evaluator IR.
pub struct ComptimeCommandEvidence {
    pub records: [Vec<u8>; 4],
}

impl ComptimeCommandEvidence {
    pub fn selected(
        selection: &crate::compilation_selection::Selection, commands: &ComptimeCommands<'_>,
    ) -> Result<Self, serde_json::Error> {
        Ok(Self { records: [
            serde_json::to_vec(&("comptime-target-v1", selection.local_package, &selection.target, &selection.profile, selection.target_layout))?,
            serde_json::to_vec(&("comptime-runner-v1", commands.runner, &commands.builder.toolchain_identity))?,
            serde_json::to_vec(&("comptime-capabilities-v1", &commands.permissions, &commands.mounts))?,
            serde_json::to_vec(&("comptime-builder-v1", commands.builder))?,
        ] })
    }

    pub fn fingerprints(&self) -> [[u8; 32]; 4] {
        self.records.each_ref().map(|data| Self::fingerprint(data))
    }

    pub fn fingerprint(data: &[u8]) -> [u8; 32] {
        let mut hash = blake3::Hasher::new_derive_key("Wosy compile-time command evidence v1");
        hash.update(data);
        *hash.finalize().as_bytes()
    }
}

impl<'config> ComptimeProfile<'config, '_> {
    pub fn commands(self) -> ComptimeCommands<'config> {
        ComptimeCommands { builder: self.builder, runner: self.runner, permissions: self.permissions, mounts: self.mounts }
    }
}

pub fn selected<'config, 'manifest>(
    root: &Path,
    configuration: &'config ProjectConfiguration,
    manifest: &'manifest Table,
    target: &str,
    profile: &str,
) -> Result<ComptimeProfile<'config, 'manifest>, String> {
    let chosen = table(table(table(table(manifest, "targets")?, target)?, "profiles")?, profile)?;
    let builder = required(chosen, "comptime_builder")?;
    let runner = required(chosen, "comptime_runner")?;
    let builder = configuration.builders.get(builder)
        .ok_or_else(|| format!("selected comptime builder {builder} is not declared"))?;
    let runner = configuration.runners.get(runner)
        .ok_or_else(|| format!("selected comptime runner {runner} is not declared"))?;
    let (permissions, mounts) = capabilities(root, chosen, "build_permissions", "build_mounts", true)?;
    let params = chosen.get("params").map(|value|
        value.as_table().ok_or_else(|| "profile params must be a table".to_owned())).transpose()?;
    Ok(ComptimeProfile { builder, runner, permissions, mounts, params })
}

/// Runtime capabilities come only from the selected artifact profile.
pub fn runtime_capabilities(root: &Path, manifest: &Table, target: &str, artifact: &str, profile: &str)
    -> Result<(Vec<String>, Vec<ComptimeMount>), String>
{
    let chosen = table(table(table(table(table(table(manifest, "targets")?, target)?, "artifacts")?,
        artifact)?, "profiles")?, profile)?;
    capabilities(root, chosen, "run_permissions", "run_mounts", false)
}

fn capabilities(
    root: &Path, chosen: &Table, permission_key: &str, mount_key: &str, required: bool,
) -> Result<(Vec<String>, Vec<ComptimeMount>), String> {
    let permissions = contents(chosen, permission_key, required)?.map(|value|
        value.as_str().filter(|text| !text.is_empty()).map(str::to_owned)
            .ok_or_else(|| format!("{permission_key} must contain nonempty strings")))
        .collect::<Result<Vec<_>, _>>()?;
    let mounts = contents(chosen, mount_key, required)?.map(|value| {
        let item = value.as_inline_table().ok_or_else(|| format!("{mount_key} must contain mount tables"))?;
        let field = |name: &'static str| item.get(name).and_then(Value::as_str).filter(|v| !v.is_empty())
            .ok_or_else(|| format!("{mount_key} entry must declare {name}"));
        let host = Path::new(field("host_path")?);
        let guest_path = field("guest_path")?.to_owned();
        if !guest_path.starts_with('/') || guest_path.split('/').any(|part| part == "." || part == "..") {
            return Err(format!("{mount_key} guest_path must be a resolved absolute guest path"));
        }
        let access = match field("access")? {
            "read" => MountAccess::Read,
            "read_write" => MountAccess::ReadWrite,
            other => return Err(format!("unknown {mount_key} access {other}")),
        };
        Ok(ComptimeMount { host_path: root.join(host), guest_path, access })
    }).collect::<Result<_, String>>()?;
    Ok((permissions, mounts))
}

fn contents<'a>(root: &'a Table, name: &str, required: bool)
    -> Result<impl Iterator<Item = &'a Value>, String>
{
    let values = if required || root.contains_key(name) { Some(array(root, name)?) } else { None };
    Ok(values.into_iter().flat_map(toml_edit::Array::iter))
}

pub fn lowered_statement_limit(manifest: &Table) -> Result<i64, String> {
    table(manifest, "limits")?.get("max_lowered_statements_per_file").and_then(Item::as_integer)
        .filter(|n| *n >= 0).ok_or_else(|| "limits.max_lowered_statements_per_file must be a nonnegative integer".into())
}

fn table<'a>(root: &'a Table, name: &str) -> Result<&'a Table, String> {
    root.get(name).and_then(Item::as_table).ok_or_else(|| format!("missing manifest table {name}"))
}

fn required<'a>(root: &'a Table, name: &str) -> Result<&'a str, String> {
    root.get(name).and_then(Item::as_str).filter(|value| !value.is_empty())
        .ok_or_else(|| format!("selected target profile must declare {name}"))
}

fn array<'a>(root: &'a Table, name: &str) -> Result<&'a toml_edit::Array, String> {
    root.get(name).and_then(Item::as_array).ok_or_else(|| format!("selected target profile must declare {name} as an array"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runtime_grants_belong_to_the_exact_artifact_and_never_to_comptime() {
        let manifest = toml_edit::ImDocument::parse(r#"
[targets.app.profiles.dev]
build_permissions = ["network"]
build_mounts = []
[targets.app.artifacts.main.profiles.dev]
run_permissions = ["filesystem:media"]
run_mounts = [{ host_path = "media", guest_path = "/content", access = "read" }]
[targets.app.artifacts.worker.profiles.dev]
run_permissions = []
"#).unwrap();
        let root = Path::new("/selected-project");
        let (grants, mounts) = runtime_capabilities(root, manifest.as_table(), "app", "main", "dev").unwrap();
        assert_eq!(grants, ["filesystem:media"]);
        assert_eq!(mounts, [ComptimeMount {
            host_path: root.join("media"), guest_path: "/content".into(), access: MountAccess::Read,
        }]);
        assert_eq!(runtime_capabilities(root, manifest.as_table(), "app", "worker", "dev").unwrap(),
            (Vec::new(), Vec::new()));
        assert!(runtime_capabilities(root, manifest.as_table(), "app", "worker", "release").is_err());
    }
}
