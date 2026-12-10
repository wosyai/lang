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

impl EffectiveComptimeInputs {
    pub fn declaration(&self) -> ComptimeDeclaration {
        ComptimeDeclaration { package: Identity(self.package),
            dependency_binding: self.dependency_binding.clone(), identifier: self.identifier.clone() }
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
        if !valid_local_name(&declaration.identifier) || declaration.dependency_binding.as_deref()
            .is_some_and(|binding| !valid_local_name(binding))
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
