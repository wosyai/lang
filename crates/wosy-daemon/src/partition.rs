//! Large IR lives in the daemon CAS. A client can read only a partition
//! directly selected by an artifact of its authorized Build snapshot.
use crate::{
    graph::{BlobId, CasStore, Edge, EdgeKind, Error, GraphStore, Node, NodeId, NodeKind, Retainer, RootKind},
    projection::{BuildRecord, Producer},
};
use serde::{Deserialize, Serialize};
use wosy_protocol::{Identity, Response};

#[derive(Serialize, Deserialize)]
pub struct Partition {
    pub producer: [u8; 32],
    pub total_bytes: u64,
    pub blob: BlobId,
}

impl Partition {
    pub(crate) fn from_graph(node: &Node) -> Result<Self, Error> {
        if node.kind() != NodeKind::ArtifactPartition {
            return Err(Error::Invalid("selected value is not an artifact partition"));
        }
        let partition: Self = serde_json::from_slice(node.data())?;
        if node.blobs() != [partition.blob] {
            return Err(Error::Invalid("partition CAS address does not belong to its graph node"));
        }
        Ok(partition)
    }

    pub fn graph_node(&self, observed_inputs: impl IntoIterator<Item = NodeId>) -> Result<Node, Error> {
        let edges = observed_inputs.into_iter().enumerate().map(|(slot, to)| {
            Ok(Edge { kind: EdgeKind::DerivedFrom,
                slot: u32::try_from(slot).map_err(|_| Error::Invalid("partition input index exceeds format"))?, to })
        }).collect::<Result<Vec<_>, Error>>()?;
        Ok(Node::new(NodeKind::ArtifactPartition, serde_json::to_vec(self)?, edges)?.with_blobs(vec![self.blob]))
    }
}

pub struct Selection {
    pub root: Identity,
    pub artifact: Identity,
    pub partition: Identity,
    pub offset: u64,
    pub bytes: usize,
}

pub(crate) async fn read(
    store: &GraphStore, cas: &CasStore, principal: Retainer, now: u64, selected: Selection,
) -> Result<Response, Error> {
    cas.check_owner(store)?;
    let Some((_, read)) = store.read_authorized(selected.root, principal, now).await?
        else { return Ok(Response::MissingBase); };
    let Some(build_node) = read.component_async(RootKind::Build).await? else { return Ok(Response::MissingBase); };
    let (producer, build): (Producer, BuildRecord) = serde_json::from_slice(build_node.data())?;
    let Producer::Build { version } = producer else { return Err(Error::Invalid("artifact root is not a Build")); };
    let Some(selection) = build.artifacts.iter().find(|entry|
        entry.key == selected.artifact && entry.partition == selected.partition)
    else { return Err(Error::Invalid("artifact partition is not selected by this Build")); };
    let recipe = read.selected_child_async(&build_node, selection.recipe.wire()).await?
        .ok_or(Error::Invalid("selected artifact lacks a rooted recipe"))?;
    let inputs = crate::artifact::ArtifactInputs::from_recipe(&recipe)?;
    if inputs.key()?.0 != selected.artifact.0 || inputs.partitioned_ir.wire() != selected.partition
        || inputs.producer != version
    {
        return Err(Error::Invalid("rooted artifact recipe disagrees with the requested partition"));
    }
    let node = read.selected_child_async(&build_node, selected.partition).await?
        .ok_or(Error::Invalid("Build could not locate its retained partition"))?;
    if node.kind() != NodeKind::ArtifactPartition || selected.bytes == 0 {
        return Err(Error::Invalid("invalid partition selection"));
    }
    let partition = Partition::from_graph(&node)?;
    if partition.producer != version || partition.blob != inputs.ir_content {
        return Err(Error::Invalid("partition CAS address does not belong to its graph node"));
    }
    // Keep the graph read barrier live until the requested bytes are read.
    let bytes = cas.read_chunk(partition.blob, selected.offset, selected.bytes, partition.total_bytes)?;
    drop(read);
    Ok(Response::PartitionChunk {
        partition: selected.partition, digest: partition.blob.wire(),
        offset: selected.offset, total_bytes: partition.total_bytes, bytes,
    })
}
