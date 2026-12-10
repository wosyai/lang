//! Identity and provenance for one declared artifact/profile. Binary bytes and
//! runtime launch settings cannot influence the code-generation cache key.
use crate::graph::{BlobId, Edge, EdgeKind, Error, Node, NodeId, NodeKind};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ArtifactKey(pub(crate) [u8; 32]);

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ArtifactInputs {
    /// Stable declared package identity; the selected source revision is a
    /// separate graph input so independent packages cannot collide by name.
    pub package: [u8; 32],
    pub artifact: String,
    pub profile: String,
    pub target: String,
    pub backend: String,
    pub output: String,
    pub producer: [u8; 32],
    pub compiler_rules: [u8; 32],
    pub builder: [u8; 32],
    pub builder_arguments: Vec<String>,
    pub source: NodeId,
    pub patches: Vec<NodeId>,
    pub dependencies: NodeId,
    /// Graph identity for full provenance, including compiler prerequisites.
    pub partitioned_ir: NodeId,
    /// Canonical partition bytes, unaffected by equivalent provenance changes.
    pub ir_content: BlobId,
    pub comptime_values: NodeId,
    pub build_inputs: NodeId,
    pub parameters: BTreeMap<String, String>,
}

impl ArtifactInputs {
    pub fn key(&self) -> Result<ArtifactKey, Error> {
        let mut hash = blake3::Hasher::new_derive_key("Wosy artifact inputs v3");
        hash.update(&serde_json::to_vec(self)?);
        Ok(ArtifactKey(*hash.finalize().as_bytes()))
    }

    pub fn variant_identity(&self) -> Result<wosy_protocol::Identity, Error> {
        let mut hash = blake3::Hasher::new_derive_key("Wosy declared artifact variant v2");
        hash.update(&serde_json::to_vec(&(&self.package, &self.target, &self.artifact, &self.profile))?);
        Ok(wosy_protocol::Identity(*hash.finalize().as_bytes()))
    }

    /// Code generation compares only inputs that can change the binary.
    /// Source revision and lock/patch receipts stay in the signed full key.
    pub fn codegen_identity(&self) -> Result<wosy_protocol::Identity, Error> {
        let mut hash = blake3::Hasher::new_derive_key("Wosy artifact codegen inputs v3");
        let variant = (&self.package, &self.artifact, &self.profile, &self.target, &self.backend, &self.output);
        let compiler = (self.producer, self.compiler_rules, self.builder, &self.builder_arguments);
        let program = (self.ir_content, self.comptime_values, self.build_inputs, &self.parameters);
        hash.update(&serde_json::to_vec(&(variant, compiler, program))?);
        Ok(wosy_protocol::Identity(*hash.finalize().as_bytes()))
    }

    /// Preserve the exact inputs for later signature verification. The
    /// variant/key returned to the client is not itself a build receipt.
    pub fn recipe_node(&self) -> Result<Node, Error> {
        let inputs = [
            self.source, self.dependencies, self.partitioned_ir, self.comptime_values, self.build_inputs,
        ].into_iter().chain(self.patches.iter().copied());
        let links = inputs.enumerate().map(|(slot, to)| Ok(Edge {
            kind: EdgeKind::DerivedFrom,
            slot: u32::try_from(slot).map_err(|_| Error::Invalid("artifact recipe input index exceeds format"))?,
            to,
        })).collect::<Result<Vec<_>, Error>>()?;
        Node::new(NodeKind::ArtifactRecipe, serde_json::to_vec(self)?, links)
    }

    pub(crate) fn from_recipe(node: &Node) -> Result<Self, Error> {
        if node.kind() != NodeKind::ArtifactRecipe {
            return Err(Error::Invalid("selected graph node is not an artifact recipe"));
        }
        let value: Self = serde_json::from_slice(node.data())?;
        if value.recipe_node()?.id()? != node.id()? {
            return Err(Error::Invalid("artifact recipe disagrees with its typed dependencies"));
        }
        Ok(value)
    }

    /// Keeping a verified local binary does not authorize it under a new
    /// signed provenance record. Remote acceptance still checks the full key.
    pub fn can_retain(&self, selected: &VerifiedArtifact) -> Result<bool, Error> {
        Ok(self.codegen_identity()? == selected.manifest.inputs.codegen_identity()?)
    }

}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Manifest {
    pub inputs: ArtifactInputs,
    pub key: ArtifactKey,
    pub binary: BlobId,
}

impl Manifest {
    pub fn new(inputs: ArtifactInputs, binary: BlobId) -> Result<Self, Error> {
        Ok(Self { key: inputs.key()?, inputs, binary })
    }

    /// Signs the exact canonical input list and the digest, not its location.
    pub fn signing_message(&self) -> Result<Vec<u8>, Error> {
        let mut bytes = b"Wosy artifact manifest v3\0".to_vec();
        bytes.extend(serde_json::to_vec(self)?);
        Ok(bytes)
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SignedArtifact {
    pub manifest: Manifest,
    pub signer: String,
    pub signature: Vec<u8>,
}

pub trait Verification {
    /// Verify with the declared algorithm/key from the exact locked manifest.
    fn verify_signature(&self, public_key: &[u8], signed: &[u8], signature: &[u8]) -> Result<bool, Error>;
    /// Verify the binary bytes in the CAS against the signed digest before use.
    fn verify_blob(&self, id: BlobId) -> Result<bool, Error>;
}

pub struct VerifiedArtifact {
    manifest: Manifest,
    signer: String,
    signature: Vec<u8>,
}

impl VerifiedArtifact {
    pub fn accept(
        candidate: SignedArtifact,
        expected: &ArtifactInputs,
        keys_from_locked_source: &BTreeMap<String, Vec<u8>>,
        verifier: &impl Verification,
    ) -> Result<Self, Error> {
        if candidate.manifest.inputs != *expected || candidate.manifest.key != expected.key()? {
            return Err(Error::Invalid("artifact manifest inputs are not the exact requested variant"));
        }
        let key = keys_from_locked_source.get(&candidate.signer)
            .ok_or(Error::Invalid("artifact signer not authorized by locked dependency"))?;
        if !verifier.verify_signature(key, &candidate.manifest.signing_message()?, &candidate.signature)?
            || !verifier.verify_blob(candidate.manifest.binary)?
        {
            return Err(Error::Invalid("artifact signature or binary digest did not verify"));
        }
        Ok(Self {
            manifest: candidate.manifest,
            signer: candidate.signer,
            signature: candidate.signature,
        })
    }

    pub fn graph_node(&self) -> Result<Node, Error> {
        artifact_node(&self.manifest, &self.signer, &self.signature)
    }
}

pub(crate) fn artifact_node(manifest: &Manifest, signer: &str, signature: &[u8]) -> Result<Node, Error> {
        if manifest.inputs.key()? != manifest.key {
            return Err(Error::Invalid("artifact manifest key disagrees with its inputs"));
        }
        let inputs = &manifest.inputs;
        let derived = [
            inputs.source, inputs.dependencies, inputs.partitioned_ir, inputs.comptime_values,
            inputs.build_inputs,
        ].into_iter().chain(inputs.patches.iter().copied());
        let edges = derived.enumerate().map(|(slot, to)| {
            Ok(Edge {
                kind: EdgeKind::DerivedFrom, to,
                slot: u32::try_from(slot).map_err(|_| Error::Invalid("artifact dependency index exceeds format"))?,
            })
        }).collect::<Result<Vec<_>, Error>>()?;
        let data = serde_json::to_vec(&(manifest, signer, signature))?;
        Ok(Node::new(NodeKind::ArtifactManifest, data, edges)?.with_blobs(vec![manifest.binary]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equivalent_ir_bytes_retain_codegen_without_inheriting_old_recipe_identity() {
        let node = |label| Node::new(NodeKind::TargetInput, vec![label], vec![]).unwrap().id().unwrap();
        let blob = |label| serde_json::from_slice::<BlobId>(&serde_json::to_vec(&[label; 32]).unwrap()).unwrap();
        let first = ArtifactInputs {
            package: [13; 32], artifact: "main".into(), profile: "debug".into(), target: "app".into(),
            backend: "llvm".into(), output: "native".into(), producer: [1; 32], compiler_rules: [2; 32],
            builder: [3; 32], builder_arguments: vec![], source: node(4), patches: vec![],
            dependencies: node(5), partitioned_ir: node(6), ir_content: blob(7u8),
            comptime_values: node(8), build_inputs: node(9), parameters: BTreeMap::new(),
        };
        let other_package = ArtifactInputs { package: [14; 32], ..first.clone() };
        assert_ne!(first.variant_identity().unwrap(), other_package.variant_identity().unwrap());
        let relocated = ArtifactInputs { source: node(10), partitioned_ir: node(11), ..first.clone() };
        assert_eq!(first.codegen_identity().unwrap(), relocated.codegen_identity().unwrap());
        assert_ne!(first.key().unwrap(), relocated.key().unwrap());
        assert_ne!(first.recipe_node().unwrap().id().unwrap(), relocated.recipe_node().unwrap().id().unwrap());
        let changed = ArtifactInputs { ir_content: blob(12u8), ..relocated };
        assert_ne!(first.codegen_identity().unwrap(), changed.codegen_identity().unwrap());
    }
}
