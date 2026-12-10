//! Sparse authorized lookup of a single immutable evaluator value: one path
//! of graph nodes, not deserialization of all earlier evaluator outputs.

use super::{ComptimeInputs, ComptimeValue};
use crate::graph::{Edge, EdgeKind, Error, GraphRead, Node, NodeId, NodeKind, RootKind};

const LEAF_ENTRIES: usize = 8;

pub(super) fn build(
    entries: impl IntoIterator<Item = ([u8; 32], NodeId)>,
    slot: Index,
    nodes: &mut Vec<Node>,
) -> Result<Option<Edge>, Error> {
    let rows = entries.into_iter().collect::<Vec<_>>();
    if rows.is_empty() { return Ok(None); }
    let root = write_page(&rows, 0, nodes)?;
    Ok(Some(Edge { kind: EdgeKind::About, slot: slot as u32, to: root }))
}

#[derive(Clone, Copy)]
pub(super) enum Index { Value = 0, Invocation = 1 }

pub(super) fn invocation_key(fragment: [u8; 32], specialization: [u8; 32]) -> [u8; 32] {
    let mut hash = blake3::Hasher::new_derive_key("Wosy comptime invocation index v1");
    hash.update(&fragment);
    hash.update(&specialization);
    *hash.finalize().as_bytes()
}

fn write_page(rows: &[([u8; 32], NodeId)], depth: usize, nodes: &mut Vec<Node>) -> Result<NodeId, Error> {
    let (data, edges) = if rows.len() <= LEAF_ENTRIES {
        let mut data = vec![0];
        let mut edges = Vec::with_capacity(rows.len());
        for (slot, (key, value)) in rows.iter().enumerate() {
            data.extend_from_slice(key);
            edges.push(Edge { kind: EdgeKind::Uses, slot: slot as u32, to: *value });
        }
        (data, edges)
    } else {
        // Sorted, distinct validated keys. A compressed common prefix
        // prevents a private multi-level chain for every lone key.
        let a = &rows[0].0;
        let b = &rows[rows.len() - 1].0;
        let split = (depth..a.len()).find(|&byte| a[byte] != b[byte])
            .ok_or(Error::Invalid("comptime index keys are not distinct"))?;
        let mut data = vec![1];
        data.extend_from_slice(&a[depth..split]);
        let mut edges = Vec::new();
        for group in rows.chunk_by(|a, b| a.0[split] == b.0[split]) {
            let to = write_page(group, split + 1, nodes)?;
            edges.push(Edge { kind: EdgeKind::Contains, slot: u32::from(group[0].0[split]), to });
        }
        (data, edges)
    };
    let node = Node::new(NodeKind::ComptimeLookup, data, edges)?;
    let id = node.id()?;
    nodes.push(node);
    Ok(id)
}

pub(super) async fn read(
    graph: &GraphRead<'_>, expected: &ComptimeInputs,
) -> Result<Option<ComptimeValue>, Error> {
    let key = expected.key()?;
    let Some(node) = lookup(graph, Index::Value, key.0).await? else { return Ok(None); };
    let (recorded, output) = ComptimeValue::read_graph_value(&node)?;
    if output.evaluated_key != key || &recorded != expected {
        return Err(Error::Invalid("indexed evaluator value has incompatible inputs"));
    }
    Ok(Some(output))
}

pub(super) async fn lookup(
    graph: &GraphRead<'_>, index: Index, key: [u8; 32],
) -> Result<Option<Node>, Error> {
    let Some(root) = graph.component_async(RootKind::Comptime).await? else { return Ok(None); };
    if !root.data().is_empty() { return Err(Error::Invalid("expected accepted comptime root")); }
    let Some(mut page) = graph.selected_relation_async(&root, EdgeKind::About, index as u32).await?
        else { return Ok(None); };
    let mut depth = 0usize;
    loop {
        if page.kind() != NodeKind::ComptimeLookup { return Err(Error::Invalid("invalid comptime index page")); }
        let Some((kind, data)) = page.data().split_first() else {
            return Err(Error::Invalid("empty comptime index page"));
        };
        match *kind {
            0 => {
                let mut keys = data.chunks_exact(32);
                if !keys.remainder().is_empty() || keys.len() != page.edges().len()
                    || keys.len() > LEAF_ENTRIES || keys.len() == 0
                    || !keys.clone().is_sorted_by(|a, b| a < b)
                    || !page.edges().iter().enumerate().all(|(slot, edge)|
                        edge.kind == EdgeKind::Uses && edge.slot as usize == slot)
                {
                    return Err(Error::Invalid("invalid comptime value leaf"));
                }
                let Some(slot) = keys.position(|candidate| candidate == key) else { return Ok(None); };
                return graph.selected_relation_async(&page, EdgeKind::Uses, slot as u32).await?
                    .ok_or(Error::Invalid("missing indexed compile-time record")).map(Some);
            }
            1 => {
                let split = depth + data.len();
                if split >= key.len() || page.edges().len() < 2 || page.edges().iter().any(|edge|
                    edge.kind != EdgeKind::Contains || edge.slot > u32::from(u8::MAX))
                {
                    return Err(Error::Invalid("invalid comptime radix branch"));
                }
                if key[depth..split] != *data { return Ok(None); }
                let Some(next) = graph.selected_relation_async(&page, EdgeKind::Contains, u32::from(key[split])).await?
                    else { return Ok(None); };
                page = next;
                depth = split + 1;
            }
            _ => return Err(Error::Invalid("unknown comptime index format")),
        }
    }
}

/// Diagnostic/recovery enumeration is deliberately separate from point lookup.
pub(super) async fn invocations(graph: &GraphRead<'_>, root: &Node) -> Result<Vec<Node>, Error> {
    let Some(root) = graph.selected_relation_async(root, EdgeKind::About, Index::Invocation as u32).await?
        else { return Err(Error::Invalid("missing compile-time invocation index")); };
    let mut pending = vec![root];
    let mut all = Vec::new();
    while let Some(page) = pending.pop() {
        if page.kind() != NodeKind::ComptimeLookup { return Err(Error::Invalid("invalid comptime index page")); }
        match page.data().first() {
            Some(0) => all.extend(graph.selected_children_async(&page, EdgeKind::Uses).await?),
            Some(1) => pending.extend(graph.selected_children_async(&page, EdgeKind::Contains).await?),
            _ => return Err(Error::Invalid("unknown comptime index format")),
        }
    }
    Ok(all)
}
