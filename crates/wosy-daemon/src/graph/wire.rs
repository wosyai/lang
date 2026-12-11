//! Compact graph value format. Adjacency keys use the same explicit tags.

use super::{BlobId, Edge, EdgeKind, Error, Node, NodeId, NodeKind, FORMAT};

const HEADER: usize = 17;
const EDGE: usize = 37;
const BLOB: usize = 32;
// Keep the canonical graph tag used by the compiler composition. Tags 49
// and 50 belong to comptime node kinds not in this substrate branch.
const EFFECTIVE_PACKAGE_VIEW_TAG: u8 = 51;

const KINDS: &[NodeKind] = &[
    NodeKind::Snapshot, NodeKind::ProjectConfig, NodeKind::SourceTree, NodeKind::AnnotationTree,
    NodeKind::File, NodeKind::Token, NodeKind::Cst, NodeKind::Ast, NodeKind::Lowered, NodeKind::Ir,
    NodeKind::Flow, NodeKind::Resolution, NodeKind::Type, NodeKind::Ownership, NodeKind::Borrow,
    NodeKind::Dependency, NodeKind::Relation, NodeKind::Constraint, NodeKind::AbstractState,
    NodeKind::Possibility, NodeKind::ProofSummary, NodeKind::Requirement, NodeKind::Witness,
    NodeKind::PackageSource, NodeKind::PackagePatch, NodeKind::TargetInput, NodeKind::Comptime,
    NodeKind::Build, NodeKind::Check, NodeKind::ArtifactPartition, NodeKind::ArtifactManifest,
    NodeKind::Recording, NodeKind::Provenance, NodeKind::ReadReceipt, NodeKind::PreparedFact,
    NodeKind::ComptimeInvocation, NodeKind::ArtifactRecipe, NodeKind::AstFragment,
    NodeKind::ComptimeSource, NodeKind::ComptimeDraft, NodeKind::ComptimeTyping,
    NodeKind::ComptimeLexicalAst, NodeKind::ComptimeWatchPolicy, NodeKind::ComptimeWatchedFile,
    NodeKind::ComptimeResultSchema, NodeKind::FileLineageIndex, NodeKind::FileIncarnation,
    NodeKind::ComptimeLookup,
    NodeKind::ComptimeEvaluatorIr,
];

fn u32_bytes(n: usize) -> Result<[u8; 4], Error> {
    Ok(u32::try_from(n).map_err(|_| Error::Invalid("graph value exceeds format"))?.to_be_bytes())
}

pub(super) fn hash(bytes: &[u8]) -> NodeId {
    let mut hasher = blake3::Hasher::new_derive_key("Wosy compiler graph node v1");
    hasher.update(bytes);
    NodeId(*hasher.finalize().as_bytes())
}

pub(super) fn encode(node: &Node) -> Result<Vec<u8>, Error> {
    if node.format != FORMAT { return Err(Error::Invalid("unknown graph node format")); }
    let kind = if node.kind == NodeKind::PackageEffectiveView {
        EFFECTIVE_PACKAGE_VIEW_TAG
    } else {
        KINDS.iter().position(|kind| *kind == node.kind)
            .ok_or(Error::Invalid("missing node type tag"))? as u8
    };
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&FORMAT.to_be_bytes());
    bytes.push(kind);
    bytes.extend_from_slice(&u32_bytes(node.data.len())?);
    bytes.extend_from_slice(&u32_bytes(node.edges.len())?);
    bytes.extend_from_slice(&u32_bytes(node.blobs.len())?);
    bytes.extend_from_slice(&node.data);
    for edge in &node.edges {
        bytes.push(edge.kind as u8);
        bytes.extend_from_slice(&edge.slot.to_be_bytes());
        bytes.extend_from_slice(&edge.to.0);
    }
    for blob in &node.blobs { bytes.extend_from_slice(&blob.0); }
    Ok(bytes)
}

fn at<const N: usize>(bytes: &[u8], start: usize) -> Result<[u8; N], Error> {
    bytes.get(start..start + N).and_then(|data| data.try_into().ok())
        .ok_or(Error::Invalid("truncated graph value"))
}

fn field(bytes: &[u8], start: usize) -> Result<usize, Error> {
    Ok(u32::from_be_bytes(at(bytes, start)?) as usize)
}

fn extent(base: usize, count: usize, width: usize) -> Result<usize, Error> {
    count.checked_mul(width).and_then(|delta| base.checked_add(delta))
        .ok_or(Error::Invalid("graph value length overflow"))
}

pub(super) fn edge_kind(tag: u8) -> Result<EdgeKind, Error> {
    Ok(match tag {
        1 => EdgeKind::Contains,
        2 => EdgeKind::DerivedFrom,
        3 => EdgeKind::About,
        4 => EdgeKind::Violates,
        5 => EdgeKind::Uses,
        6 => EdgeKind::AppliesTo,
        7 => EdgeKind::Retains,
        _ => return Err(Error::Invalid("unknown edge kind tag")),
    })
}

pub(super) fn decode(bytes: &[u8]) -> Result<Node, Error> {
    if bytes.len() < HEADER || u32::from_be_bytes(at(bytes, 0)?) != FORMAT {
        return Err(Error::Invalid("unknown graph node format"));
    }
    let kind = if bytes[4] == EFFECTIVE_PACKAGE_VIEW_TAG {
        NodeKind::PackageEffectiveView
    } else {
        *KINDS.get(bytes[4] as usize).ok_or(Error::Invalid("unknown graph node type"))?
    };
    let data_end = extent(HEADER, field(bytes, 5)?, 1)?;
    let edges_end = extent(data_end, field(bytes, 9)?, EDGE)?;
    let end = extent(edges_end, field(bytes, 13)?, BLOB)?;
    if end != bytes.len() { return Err(Error::Invalid("graph value extent mismatch")); }
    let mut edges = Vec::new();
    for row in bytes[data_end..edges_end].chunks_exact(EDGE) {
        let edge = Edge {
            kind: edge_kind(row[0])?,
            slot: u32::from_be_bytes(at(row, 1)?),
            to: NodeId(at(row, 5)?),
        };
        if edges.last().is_some_and(|previous: &Edge| (previous.kind, previous.slot) >= (edge.kind, edge.slot)) {
            return Err(Error::Invalid("noncanonical graph edge order"));
        }
        edges.push(edge);
    }
    let mut blobs = Vec::new();
    for row in bytes[edges_end..].chunks_exact(BLOB) {
        let blob = BlobId::from_digest(at(row, 0)?);
        if blobs.last().is_some_and(|previous| *previous >= blob) {
            return Err(Error::Invalid("noncanonical graph blob order"));
        }
        blobs.push(blob);
    }
    Ok(Node { format: FORMAT, kind, data: bytes[HEADER..data_end].to_vec(), edges, blobs })
}
