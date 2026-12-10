//! The command and capabilities are selected from the consuming target's
//! pinned profile. Dependency evaluator fragments cannot override them.
use crate::{BuilderConfig, ProjectConfiguration, RunnerConfig};
use serde::Serialize;
use std::path::{Path, PathBuf};
use toml_edit::{Item, Table, Value};

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MountAccess { Read, ReadWrite }

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ComptimeMount {
    pub host_path: PathBuf,
    pub guest_path: String,
    pub access: MountAccess,
}

pub struct ComptimeProfile<'a> {
    pub builder: &'a BuilderConfig,
    pub runner: &'a RunnerConfig,
    pub permissions: Vec<String>,
    pub mounts: Vec<ComptimeMount>,
    /// Resolved compile-time parameters still add source defaults, package
    /// namespaces and CLI overrides. This is the target-specific table only.
    pub params: Option<&'a Table>,
}

pub fn selected<'a>(
    root: &Path,
    configuration: &'a ProjectConfiguration,
    manifest: &'a Table,
    target: &str,
    profile: &str,
) -> Result<ComptimeProfile<'a>, String> {
    let chosen = table(table(table(table(manifest, "targets")?, target)?, "profiles")?, profile)?;
    let builder = required(chosen, "comptime_builder")?;
    let runner = required(chosen, "comptime_runner")?;
    let builder = configuration.builders.get(builder)
        .ok_or_else(|| format!("selected comptime builder {builder} is not declared"))?;
    let runner = configuration.runners.get(runner)
        .ok_or_else(|| format!("selected comptime runner {runner} is not declared"))?;
    let permissions = array(chosen, "build_permissions")?.iter().map(|value|
        value.as_str().filter(|text| !text.is_empty()).map(str::to_owned)
            .ok_or_else(|| "build permission must be a nonempty string".to_owned()))
        .collect::<Result<Vec<_>, _>>()?;
    let mounts = array(chosen, "build_mounts")?.iter().map(|value| {
        let item = value.as_inline_table().ok_or_else(|| "build mount must be a table".to_owned())?;
        let field = |name: &'static str| item.get(name).and_then(Value::as_str).filter(|v| !v.is_empty())
            .ok_or_else(|| format!("build mount must declare {name}"));
        let host = Path::new(field("host_path")?);
        let guest_path = field("guest_path")?.to_owned();
        if !guest_path.starts_with('/') || guest_path.split('/').any(|part| part == "." || part == "..") {
            return Err("build mount guest_path must be a resolved absolute guest path".into());
        }
        let access = match field("access")? {
            "read" => MountAccess::Read,
            "read_write" => MountAccess::ReadWrite,
            other => return Err(format!("unknown build mount access {other}")),
        };
        Ok(ComptimeMount { host_path: root.join(host), guest_path, access })
    }).collect::<Result<_, String>>()?;
    let params = chosen.get("params").map(|value|
        value.as_table().ok_or_else(|| "profile params must be a table".to_owned())).transpose()?;
    Ok(ComptimeProfile { builder, runner, permissions, mounts, params })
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
