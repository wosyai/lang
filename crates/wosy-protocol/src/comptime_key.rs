//! Effective input identity used without sharing graph database handles.
//! A daemon projects its typed node identities; a client projects identities
//! from the actual commands, input settings and watches it observed.
use crate::{ComptimeDeclaration, Identity};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, io};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct EffectiveComptimeInputs {
    pub package: [u8; 32],
    pub dependency_binding: Option<String>,
    pub identifier: String,
    pub fragment_ir: Identity,
    pub result_schema: Identity,
    pub specialize: [u8; 32],
    pub consumed_values: Identity,
    pub target_and_profile: Identity,
    pub runner_and_toolchain: Identity,
    pub compile_parameters: Identity,
    pub build_permissions: Identity,
    pub comptime_builder: Identity,
    pub watch_rules: Identity,
    pub matching_files: BTreeMap<String, Identity>,
}

/// The compiler-owned portion of a selected evaluator identity. The
/// client cannot derive this from the LLVM text or its ambient filesystem.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CompilerInputs {
    pub fragment_ir: Identity,
    pub result_schema: Identity,
    pub consumed_values: Identity,
    pub compile_parameters: Identity,
}

/// Exact wire identities independent of the graph's node encoding.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CommandIdentities {
    pub target_and_profile: Identity,
    pub runner_and_toolchain: Identity,
    pub build_permissions: Identity,
    pub comptime_builder: Identity,
}

impl From<[[u8; 32]; 4]> for CommandIdentities {
    fn from(value: [[u8; 32]; 4]) -> Self {
        let [target_and_profile, runner_and_toolchain, build_permissions, comptime_builder] = value.map(Identity);
        Self { target_and_profile, runner_and_toolchain, build_permissions, comptime_builder }
    }
}

pub fn parameters_identity(canonical_json: &[u8]) -> Identity {
    let mut hash = blake3::Hasher::new_derive_key("Wosy effective evaluator parameter values v1");
    hash.update(canonical_json);
    Identity(*hash.finalize().as_bytes())
}

impl EffectiveComptimeInputs {
    pub fn for_selection(
        declaration: &ComptimeDeclaration, specialization: Identity,
        compiler: CompilerInputs, commands: CommandIdentities, watches: WatchIdentities,
    ) -> Self {
        Self {
            package: declaration.package.0, dependency_binding: declaration.dependency_binding.clone(),
            identifier: declaration.identifier.clone(), specialize: specialization.0,
            fragment_ir: compiler.fragment_ir, result_schema: compiler.result_schema,
            consumed_values: compiler.consumed_values, compile_parameters: compiler.compile_parameters,
            target_and_profile: commands.target_and_profile, runner_and_toolchain: commands.runner_and_toolchain,
            build_permissions: commands.build_permissions, comptime_builder: commands.comptime_builder,
            watch_rules: watches.rules, matching_files: watches.files,
        }
    }

    pub fn compiler_inputs(&self) -> CompilerInputs {
        CompilerInputs {
            fragment_ir: self.fragment_ir, result_schema: self.result_schema,
            consumed_values: self.consumed_values, compile_parameters: self.compile_parameters,
        }
    }

    pub fn declaration(&self) -> ComptimeDeclaration {
        ComptimeDeclaration { package: Identity(self.package),
            dependency_binding: self.dependency_binding.clone(), identifier: self.identifier.clone() }
    }

    pub fn select_commands(&mut self, selected: CommandIdentities) {
        self.target_and_profile = selected.target_and_profile;
        self.runner_and_toolchain = selected.runner_and_toolchain;
        self.build_permissions = selected.build_permissions;
        self.comptime_builder = selected.comptime_builder;
    }

    pub fn identity(&self) -> io::Result<Identity> {
        if !valid_local_name(&self.identifier) || self.dependency_binding.as_deref()
            .is_some_and(|binding| !valid_local_name(binding))
        {
            return Err(io::Error::new(io::ErrorKind::InvalidData,
                "comptime evaluator lacks its package-local identifier"));
        }
        let mut hash = blake3::Hasher::new_derive_key("Wosy comptime evaluator inputs v4");
        hash.update(&serde_json::to_vec(self).map_err(io::Error::other)?);
        Ok(Identity(*hash.finalize().as_bytes()))
    }
}

fn valid_local_name(name: &str) -> bool { !name.is_empty() && !name.contains(':') }

/// Client-owned file content observations, not rules, file handles,
/// mounts or authoritative compiler inputs. An observed empty map is
/// explicit; it cannot substitute for an absent report.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WatchReport {
    pub declaration: ComptimeDeclaration,
    pub observed_rules: Identity,
    pub owner_files: BTreeMap<String, [u8; 32]>,
    pub consumer_files: BTreeMap<String, [u8; 32]>,
}

/// One selected draft may ask the client to observe only its reached
/// declarations. The same declaration can feed multiple specializations.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WatchChallenge {
    pub preparation: Identity,
    pub declarations: Vec<ComptimeDeclaration>,
}

/// Acknowledgement of one exact challenge. The contents are client input,
/// never a compiler verdict, graph reference, or a permission grant.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WatchBatch {
    pub preparation: Identity,
    pub reports: Vec<WatchReport>,
}

impl WatchChallenge {
    pub fn validate(&self) -> io::Result<()> {
        if self.declarations.is_empty() || !self.declarations.is_sorted_by(|left, right| left < right)
            || self.declarations.iter().any(|declaration| !valid_declaration(declaration))
        {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "noncanonical comptime watch challenge"));
        }
        Ok(())
    }

    pub fn admits(&self, batch: &WatchBatch) -> io::Result<()> {
        self.validate()?;
        if self.preparation != batch.preparation
            || self.declarations.iter().ne(batch.reports.iter().map(|report| &report.declaration))
        {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "comptime watch batch does not answer its exact preparation"));
        }
        Ok(())
    }
}

fn valid_declaration(declaration: &ComptimeDeclaration) -> bool {
    valid_local_name(&declaration.identifier)
        && declaration.dependency_binding.as_deref().is_none_or(valid_local_name)
}

/// A wire identity for client-observed files, independent of how the daemon
/// stores a watch rule or file fact in its graph.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WatchIdentities {
    pub rules: Identity,
    pub files: BTreeMap<String, Identity>,
}

impl WatchIdentities {
    pub fn rule_identity(
        declaration: &ComptimeDeclaration, consumer: Identity, owner_rules: &[String], consumer_rules: &[String],
    ) -> io::Result<Identity> {
        if !valid_declaration(declaration)
            || !owner_rules.is_sorted_by(|a, b| a < b) || !consumer_rules.is_sorted_by(|a, b| a < b)
        {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "noncanonical comptime watch rules"));
        }
        observation_id("Wosy comptime client watch rules v1",
            &(declaration, consumer, owner_rules, consumer_rules))
    }

    pub fn observed(
        declaration: &ComptimeDeclaration, consumer: Identity,
        owner_rules: &[String], consumer_rules: &[String],
        owner_files: &BTreeMap<String, [u8; 32]>, consumer_files: &BTreeMap<String, [u8; 32]>,
    ) -> io::Result<Self> {
        let rules = Self::rule_identity(declaration, consumer, owner_rules, consumer_rules)?;
        let mut files = BTreeMap::new();
        for (side, package, observed) in [
            ("owner", declaration.package, owner_files),
            ("consumer", consumer, consumer_files),
        ] {
            for (path, content) in observed {
                if path.contains('\\') || path.split('/').any(|part| matches!(part, "" | "." | "..")) {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "noncanonical comptime watched path"));
                }
                let identity = observation_id("Wosy comptime client watched content v1", &(side, package, path, content))?;
                files.insert(format!("{side}/{path}"), identity);
            }
        }
        Ok(Self { rules, files })
    }
}

fn observation_id(key: &'static str, value: &impl Serialize) -> io::Result<Identity> {
    let mut hash = blake3::Hasher::new_derive_key(key);
    hash.update(&serde_json::to_vec(value).map_err(io::Error::other)?);
    Ok(Identity(*hash.finalize().as_bytes()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn watch_batch_requires_each_reached_declaration_and_same_draft() {
        let owner = Identity([3; 32]);
        let local = |identifier: &str| ComptimeDeclaration { package: owner, dependency_binding: None, identifier: identifier.into() };
        let left = local("first");
        let right = local("second");
        let exactly = |declaration: ComptimeDeclaration| WatchReport {
            declaration, observed_rules: Identity([8; 32]), owner_files: BTreeMap::new(), consumer_files: BTreeMap::new(),
        };
        let challenge = WatchChallenge { preparation: Identity([9; 32]), declarations: vec![left.clone(), right.clone()] };
        let mut batch = WatchBatch { preparation: challenge.preparation, reports: vec![exactly(left.clone()), exactly(right)] };
        assert!(challenge.admits(&batch).is_ok(), "empty file sets are valid observations");
        batch.reports.swap(0, 1);
        assert!(challenge.admits(&batch).is_err());
        batch.reports.swap(0, 1);
        batch.preparation = Identity([7; 32]);
        assert!(challenge.admits(&batch).is_err());
        batch.preparation = challenge.preparation;
        batch.reports.pop();
        assert!(challenge.admits(&batch).is_err(), "missing report differs from an empty set");
        let noncanonical = WatchChallenge { preparation: challenge.preparation, declarations: vec![left.clone(), left] };
        assert!(noncanonical.validate().is_err());
    }

    #[test]
    fn watches_bind_owning_package_consumer_and_content_without_graph_addresses() {
        let declaration = ComptimeDeclaration { package: Identity([3; 32]), dependency_binding: Some("dep".into()),
            identifier: "schema".into() };
        let consumer = Identity([8; 32]);
        let mut owner: BTreeMap<String, [u8; 32]> = [("same.txt".into(), [7; 32])].into();
        let consumer_files = owner.clone();
        let owner_rules = ["same.txt".to_owned()];
        let create = |owner: &BTreeMap<_, _>| WatchIdentities::observed(&declaration, consumer, &owner_rules,
            &[], owner, &consumer_files).unwrap();
        let first = create(&owner);
        assert_ne!(first.files["owner/same.txt"], first.files["consumer/same.txt"]);
        owner.insert("same.txt".into(), [9; 32]);
        let changed = create(&owner);
        assert_eq!(first.rules, changed.rules);
        assert_ne!(first.files["owner/same.txt"], changed.files["owner/same.txt"]);
        assert_eq!(first.files["consumer/same.txt"], changed.files["consumer/same.txt"]);
        assert!(WatchIdentities::observed(&declaration, consumer, &[], &[],
            &[("../foreign".into(), [9; 32])].into(), &BTreeMap::new()).is_err());
    }
}
