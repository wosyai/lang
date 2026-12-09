//! The index locates signed candidates using locked input identity, not
//! a client-supplied graph address. A lookup does not trust cached signatures
//! or bytes, and multiple independently signed candidates can coexist.
use super::{load, prefix_end, Error, GraphRead, Node, NodeId, NodeKind};
use crate::artifact::{artifact_node, ArtifactInputs, ArtifactKey, Manifest, SignedArtifact, Verification, VerifiedArtifact};
use std::collections::BTreeMap;
use surrealkv::{LSMIterator, Transaction};

const ARTIFACT: u8 = 11;

fn prefix(key: ArtifactKey) -> Vec<u8> {
    let mut bytes = vec![ARTIFACT];
    bytes.extend_from_slice(&key.0);
    bytes
}

fn index(key: ArtifactKey, id: NodeId) -> Vec<u8> {
    let mut bytes = prefix(key);
    bytes.extend_from_slice(&id.0);
    bytes
}

fn record(node: &Node) -> Result<Option<SignedArtifact>, Error> {
    if node.kind() != NodeKind::ArtifactManifest { return Ok(None); }
    let (manifest, signer, signature): (Manifest, String, Vec<u8>) = serde_json::from_slice(node.data())?;
    if artifact_node(&manifest, &signer, &signature)? != *node {
        return Err(Error::Invalid("artifact metadata is not canonical"));
    }
    Ok(Some(SignedArtifact { manifest, signer, signature }))
}

pub(super) fn register(tx: &mut Transaction, id: NodeId, node: &Node) -> Result<(), Error> {
    if let Some(candidate) = record(node)? {
        tx.set(index(candidate.manifest.key, id), Vec::new())?;
    }
    Ok(())
}

pub(super) fn remove(tx: &mut Transaction, id: NodeId, node: &Node) -> Result<(), Error> {
    if let Some(candidate) = record(node)? {
        tx.delete(index(candidate.manifest.key, id))?;
    }
    Ok(())
}

impl GraphRead<'_> {
    /// Called for an artifact selected by the daemon's real dependency and
    /// Build resolution. expected and signer keys come from that resolver,
    /// not a raw user query against the global graph.
    pub fn reusable_artifact(
        &self,
        expected: &ArtifactInputs,
        locked_keys: &BTreeMap<String, Vec<u8>>,
        verifier: &impl Verification,
    ) -> Result<Option<VerifiedArtifact>, Error> {
        let key = expected.key()?;
        let start = prefix(key);
        let end = prefix_end(&start);
        let mut scan = self.tx.range(start, end)?;
        scan.seek_first()?;
        while scan.valid() {
            let address: [u8; 32] = scan.key().user_key().get(33..).and_then(|tail| tail.try_into().ok())
                .ok_or(Error::Invalid("invalid artifact index locator"))?;
            let candidate = record(&load(&self.tx, NodeId(address))?)?
                .ok_or(Error::Invalid("artifact index refers to a different node type"))?;
            if candidate.manifest.key != key {
                return Err(Error::Invalid("artifact index disagrees with signed key"));
            }
            match VerifiedArtifact::accept(candidate, expected, locked_keys, verifier) {
                Ok(artifact) => return Ok(Some(artifact)),
                Err(Error::Invalid(_)) => (),
                Err(error) => return Err(error),
            }
            scan.next()?;
        }
        Ok(None)
    }
}
