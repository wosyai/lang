//! The daemon selects fragments, never executes them. The client runs the
//! builder/runner and contributes immutable, context-bound result nodes.
use crate::graph::{Edge, EdgeKind, Error, Node, NodeId, NodeKind};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ComptimeInputs {
    pub fragment_ir: NodeId,
    pub specialize: [u8; 32],
    pub consumed_values: NodeId,
    pub target_and_profile: NodeId,
    pub runner_and_toolchain: NodeId,
    pub compile_parameters: NodeId,
    pub build_permissions: NodeId,
    pub comptime_builder: NodeId,
    /// Includes both the package's watch policy and consumer watch_add, so a
    /// change of matching semantics cannot reuse a coincidentally equal set.
    pub watch_rules: NodeId,
    pub matching_files: BTreeMap<String, NodeId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ComptimeKey([u8; 32]);

impl ComptimeInputs {
    pub fn key(&self) -> Result<ComptimeKey, Error> {
        let mut hash = blake3::Hasher::new_derive_key("Wosy comptime evaluator inputs v1");
        hash.update(&serde_json::to_vec(self)?);
        Ok(ComptimeKey(*hash.finalize().as_bytes()))
    }

    fn edges(&self) -> Result<Vec<Edge>, Error> {
        [
            self.fragment_ir, self.consumed_values, self.target_and_profile,
            self.runner_and_toolchain, self.compile_parameters, self.build_permissions,
            self.comptime_builder, self.watch_rules,
        ].into_iter().chain(self.matching_files.values().copied()).enumerate()
            .map(|(slot, to)| Ok(Edge {
                kind: EdgeKind::DerivedFrom,
                slot: u32::try_from(slot).map_err(|_| Error::Invalid("comptime input index exceeds format"))?,
                to,
            })).collect()
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ComptimeValue {
    pub evaluated_key: ComptimeKey,
    pub value: Vec<u8>,
}

impl ComptimeValue {
    pub fn verify(&self, expected: &ComptimeInputs) -> Result<Node, Error> {
        if self.evaluated_key != expected.key()? {
            return Err(Error::Invalid("comptime result came from a different input context"));
        }
        Ok(Node::new(
            NodeKind::Comptime,
            serde_json::to_vec(&(expected, self))?,
            expected.edges()?,
        )?)
    }
}

pub fn result_root(results: impl IntoIterator<Item = (ComptimeKey, Node)>) -> Result<(Node, Vec<Node>), Error> {
    let mut results: Vec<_> = results.into_iter().collect();
    results.sort_unstable_by_key(|(key, _)| key.0);
    if results.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(Error::Invalid("two comptime results for one selected invocation"));
    }
    let mut edges = Vec::new();
    let mut nodes = Vec::new();
    for (slot, (_, node)) in results.into_iter().enumerate() {
        if node.kind() != NodeKind::Comptime {
            return Err(Error::Invalid("non-comptime node in result set"));
        }
        edges.push(Edge {
            kind: EdgeKind::Contains,
            slot: u32::try_from(slot).map_err(|_| Error::Invalid("comptime result index exceeds format"))?,
            to: node.id()?,
        });
        nodes.push(node);
    }
    Ok((Node::new(NodeKind::Comptime, Vec::new(), edges)?, nodes))
}
