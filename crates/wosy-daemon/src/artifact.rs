//! Identity and provenance for one declared artifact/profile. Binary bytes and
//! runtime launch settings cannot influence the code-generation cache key.
use crate::graph::{BlobId, Edge, EdgeKind, Error, Node, NodeId, NodeKind};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ArtifactKey(pub(crate) [u8; 32]);

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ArtifactInputs {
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
    pub partitioned_ir: NodeId,
    pub comptime_values: NodeId,
    pub build_inputs: NodeId,
    pub parameters: BTreeMap<String, String>,
}

impl ArtifactInputs {
    pub fn key(&self) -> Result<ArtifactKey, Error> {
        let mut hash = blake3::Hasher::new_derive_key("Wosy artifact inputs v1");
        hash.update(&serde_json::to_vec(self)?);
        Ok(ArtifactKey(*hash.finalize().as_bytes()))
    }

    /// The accepted local binary may be retained only by comparing its
    /// recorded partition and code-generation inputs with the new demand.
    /// A changed source or patch root still requires new signed provenance
    /// for publishing or remote acceptance, even when no local rebuild is needed.
    pub fn can_retain(&self, selected: &VerifiedArtifact) -> Result<bool, Error> {
        let saved = &selected.manifest.inputs;
        Ok(self.artifact == saved.artifact
            && self.profile == saved.profile
            && self.target == saved.target
            && self.backend == saved.backend
            && self.output == saved.output
            && self.producer == saved.producer
            && self.compiler_rules == saved.compiler_rules
            && self.builder == saved.builder
            && self.builder_arguments == saved.builder_arguments
            && self.partitioned_ir == saved.partitioned_ir
            && self.comptime_values == saved.comptime_values
            && self.build_inputs == saved.build_inputs
            && self.parameters == saved.parameters)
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
        let mut bytes = b"Wosy artifact manifest v1\0".to_vec();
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
