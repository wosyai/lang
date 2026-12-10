//! Only the real Check producer emits witness bytes. The graph retains its
//! exact scope, while the client reads the selected one without re-analysis.
use crate::{
    graph::{BlobId, CasStore, Edge, EdgeKind, Error, GraphStore, Node, NodeId, NodeKind, Retainer, RootKind, UploadedBlob},
    projection::{CheckRecord, Producer},
};
use serde::{Deserialize, Serialize};
use std::io;
use wosy_protocol::{Identity, Response};

#[derive(Serialize, Deserialize)]
struct RetainedWitness {
    producer: [u8; 32],
    digest: BlobId,
    length: u64,
}

pub fn stage<'cas>(
    cas: &'cas CasStore,
    producer: [u8; 32],
    byte_budget: u64,
    inputs: impl IntoIterator<Item = NodeId>,
    emit: impl FnOnce(&mut dyn io::Write) -> io::Result<()>,
) -> Result<(Node, UploadedBlob<'cas>), Error> {
    let mut dependencies = Vec::new();
    for (slot, to) in inputs.into_iter().enumerate() {
        dependencies.push(Edge { kind: EdgeKind::DerivedFrom,
            slot: u32::try_from(slot).map_err(|_| Error::Invalid("witness input index exceeds format"))?, to });
    }
    if dependencies.is_empty() { return Err(Error::Invalid("witness lacks its typed analysis inputs")); }
    let upload = cas.import_generated(byte_budget, emit)?;
    let metadata = RetainedWitness { producer, digest: upload.id(), length: upload.total_bytes() };
    let node = Node::new(NodeKind::Witness, serde_json::to_vec(&metadata)?, dependencies)?
        .with_blobs(vec![metadata.digest]);
    verify_node(&node, producer)?;
    Ok((node, upload))
}

fn decode(node: &Node, producer: [u8; 32]) -> Result<RetainedWitness, Error> {
    if node.kind() != NodeKind::Witness || node.edges().is_empty() {
        return Err(Error::Invalid("selected Check witness lacks its analysis subjects"));
    }
    let stored: RetainedWitness = serde_json::from_slice(node.data())?;
    if stored.producer != producer || node.blobs() != [stored.digest] || stored.length == 0 {
        return Err(Error::Invalid("witness does not belong to the versioned Check result"));
    }
    Ok(stored)
}
pub(crate) fn verify_node(node: &Node, producer: [u8; 32]) -> Result<(), Error> {
    decode(node, producer).map(|_| ())
}

pub struct Selection {
    pub root: Identity,
    pub witness: Identity,
    pub offset: u64,
    pub bytes: usize,
}

pub(crate) async fn read(
    store: &GraphStore, cas: &CasStore, principal: Retainer, now: u64, selected: Selection,
) -> Result<Response, Error> {
    cas.check_owner(store)?;
    let Some((_, read)) = store.read_authorized(selected.root, principal, now).await?
        else { return Ok(Response::MissingBase); };
    let Some(result) = read.component_async(RootKind::Check).await?
        else { return Ok(Response::MissingBase); };
    let (producer, record): (Producer, CheckRecord) = serde_json::from_slice(result.data())?;
    let Producer::Check { version } = producer else { return Err(Error::Invalid("witness root is not Check")); };
    if selected.witness != record.witness.wire() || selected.bytes == 0 {
        return Err(Error::Invalid("Check did not select this witness payload"));
    }
    let node = read.selected_child_async(&result, selected.witness).await?
        .ok_or(Error::Invalid("Check witness is outside the selected result"))?;
    let witness = decode(&node, version)?;
    let bytes = cas.read_chunk(witness.digest, selected.offset, selected.bytes, witness.length)?;
    drop(read);
    Ok(Response::WitnessChunk {
        witness: selected.witness, digest: witness.digest.wire(),
        offset: selected.offset, total_bytes: witness.length, bytes,
    })
}
