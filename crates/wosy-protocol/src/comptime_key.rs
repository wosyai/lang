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
