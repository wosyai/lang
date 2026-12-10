//! The daemon selects fragments, never executes them. The client runs the
//! builder/runner and contributes immutable, context-bound result nodes.
use crate::graph::{Edge, EdgeKind, Error, Node, NodeId, NodeKind};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ComptimeInputs {
    /// Stable package identity; changing an unrelated file should not
    /// replace it with a new package identity or hide the original owner.
    pub package: [u8; 32],
    pub identifier: String,
    pub fragment_ir: NodeId,
    pub result_schema: NodeId,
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

impl ComptimeKey {
    pub fn wire(self) -> wosy_protocol::Identity { wosy_protocol::Identity(self.0) }
}

impl ComptimeInputs {
    pub fn key(&self) -> Result<ComptimeKey, Error> {
        if self.identifier.is_empty() {
            return Err(Error::Invalid("comptime evaluator lacks its package-local identifier"));
        }
        let mut hash = blake3::Hasher::new_derive_key("Wosy comptime evaluator inputs v3");
        hash.update(&serde_json::to_vec(self)?);
        Ok(ComptimeKey(*hash.finalize().as_bytes()))
    }

    fn edges(&self) -> Result<Vec<Edge>, Error> {
        [
            self.fragment_ir, self.consumed_values, self.target_and_profile,
            self.runner_and_toolchain, self.compile_parameters, self.build_permissions,
            self.comptime_builder, self.watch_rules, self.result_schema,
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

/// Keep invocation identity separate from evaluator equivalence. Two sites
/// with the same IR, specialization and dependencies may share one value
/// without becoming the same occurrence or losing either binding.
type Invocation = ([u8; 32], [u8; 32]);

fn result_root(results: impl IntoIterator<Item = (Invocation, ComptimeKey, Node)>) -> Result<(Node, Vec<Node>), Error> {
    let mut bindings = BTreeMap::new();
    let mut values: BTreeMap<[u8; 32], (NodeId, Node)> = BTreeMap::new();
    for (invocation, key, value) in results {
        let id = value.id()?;
        if value.kind() != NodeKind::Comptime {
            return Err(Error::Invalid("non-comptime node in result set"));
        }
        match values.entry(key.0) {
            std::collections::btree_map::Entry::Occupied(entry) if entry.get().0 != id =>
                return Err(Error::Invalid("one comptime evaluator context returned different values")),
            std::collections::btree_map::Entry::Occupied(_) => {}
            std::collections::btree_map::Entry::Vacant(entry) => { entry.insert((id, value)); }
        }
        if bindings.insert(invocation, (key, id)).is_some() {
            return Err(Error::Invalid("duplicate comptime invocation binding"));
        }
    }
    let mut edges = Vec::new();
    let mut nodes: Vec<_> = values.into_values().map(|(_, value)| value).collect();
    for (slot, (invocation, (key, id))) in bindings.into_iter().enumerate() {
        let binding = Node::new(NodeKind::ComptimeInvocation,
            serde_json::to_vec(&(invocation, key))?,
            vec![Edge { kind: EdgeKind::Uses, slot: 0, to: id }])?;
        edges.push(Edge {
            kind: EdgeKind::Contains,
            slot: u32::try_from(slot).map_err(|_| Error::Invalid("comptime result index exceeds format"))?,
            to: binding.id()?,
        });
        nodes.push(binding);
    }
    Ok((Node::new(NodeKind::Comptime, Vec::new(), edges)?, nodes))
}

/// A preparation enumerates the invocations actually requested by its
/// compiler. A transport result cannot add an invocation of its own or
/// omit one. The prior graph supplies already validated retained values.
pub struct ExpectedInvocation {
    pub fragment: wosy_protocol::Identity,
    pub inputs: ComptimeInputs,
    pub retained: Option<ComptimeValue>,
}

pub fn accept_results(
    preparation: wosy_protocol::Identity,
    expected: Vec<ExpectedInvocation>,
    submitted: Vec<wosy_protocol::ComptimeResult>,
    mut validate: impl FnMut(&ExpectedInvocation, &ComptimeValue) -> Result<(), Error>,
) -> Result<(Node, Vec<Node>), Error> {
    let mut supplied = BTreeMap::new();
    for value in submitted {
        let invocation = (value.fragment.0, value.specialization.0);
        if value.preparation != preparation || supplied.insert(invocation, value).is_some() {
            return Err(Error::Invalid("unexpected or duplicate comptime result"));
        }
    }
    let mut verified = Vec::new();
    for mut request in expected {
        let key = request.inputs.key()?;
        let invocation = (request.fragment.0, request.inputs.specialize);
        let sent = supplied.remove(&invocation);
        let value = match (request.retained.take(), sent) {
            (Some(value), None) => value,
            (None, Some(value)) => ComptimeValue {
                evaluated_key: ComptimeKey(value.effective_inputs.0),
                value: value.value,
            },
            (Some(_), Some(_)) => return Err(Error::Invalid("client supplied a retained comptime invocation")),
            (None, None) => return Err(Error::Invalid("missing comptime result for selected invocation")),
        };
        if value.evaluated_key != key {
            return Err(Error::Invalid("comptime result came from a different input context"));
        }
        validate(&request, &value)?;
        verified.push((invocation, key, value.verify(&request.inputs)?));
    }
    if !supplied.is_empty() {
        return Err(Error::Invalid("client supplied an invocation that Prepare did not request"));
    }
    result_root(verified)
}

#[cfg(test)]
mod tests {
    use super::*;
    use wosy_protocol::{ComptimeResult, Identity};

    fn inputs() -> ComptimeInputs {
        let id = Node::new(NodeKind::Lowered, vec![1], Vec::new()).unwrap().id().unwrap();
        ComptimeInputs {
            package: [14; 32],
            identifier: "schema_bundle".into(),
            fragment_ir: id,
            result_schema: id,
            specialize: [9; 32],
            consumed_values: id,
            target_and_profile: id,
            runner_and_toolchain: id,
            compile_parameters: id,
            build_permissions: id,
            comptime_builder: id,
            watch_rules: id,
            matching_files: BTreeMap::new(),
        }
    }

    /// Fixture represents a canonical one-byte scalar, not an analysis
    /// producer. The live callback belongs to the real compiler.
    fn one_byte(_: &ExpectedInvocation, value: &ComptimeValue) -> Result<(), Error> {
        if value.value.len() == 1 { Ok(()) } else { Err(Error::Invalid("expected one-byte fixture value")) }
    }

    #[test]
    fn retained_and_fresh_comptime_select_the_same_graph_value() {
        let preparation = Identity([1; 32]);
        let fragment = Identity([2; 32]);
        let inputs = inputs();
        let key = inputs.key().unwrap();
        let submitted = ComptimeResult {
            preparation,
            fragment,
            specialization: Identity(inputs.specialize),
            effective_inputs: Identity(key.0),
            value: vec![42],
        };
        let expectation = |retained| ExpectedInvocation {
            fragment,
            inputs: inputs.clone(),
            retained,
        };
        let (cold, _) = accept_results(preparation, vec![expectation(None)], vec![submitted.clone()], one_byte).unwrap();
        let (warm, _) = accept_results(preparation, vec![expectation(Some(ComptimeValue {
            evaluated_key: key, value: vec![42],
        }))], vec![], one_byte).unwrap();
        assert_eq!(cold.id().unwrap(), warm.id().unwrap());
        let wrong_context = ComptimeResult { effective_inputs: Identity([3; 32]), ..submitted };
        assert!(accept_results(preparation, vec![expectation(None)], vec![wrong_context], one_byte).is_err());
        assert!(accept_results(preparation, vec![expectation(None)], vec![], one_byte).is_err());
    }

    #[test]
    fn equivalent_evaluations_retain_distinct_invocation_sites() {
        let preparation = Identity([1; 32]);
        let input = inputs();
        let value = ComptimeValue { evaluated_key: input.key().unwrap(), value: vec![42] };
        let invocation = |site, value: ComptimeValue| ExpectedInvocation {
            fragment: Identity([site; 32]), inputs: input.clone(), retained: Some(value),
        };
        let (one, _) = accept_results(preparation, vec![invocation(8, value.clone())], vec![], one_byte).unwrap();
        let (two, nodes) = accept_results(preparation, vec![
            invocation(7, value.clone()), invocation(8, value.clone()),
        ], vec![], one_byte).unwrap();
        assert_ne!(one.id().unwrap(), two.id().unwrap());
        assert_eq!(nodes.iter().filter(|node| node.kind() == NodeKind::Comptime).count(), 1);
        let binds: Vec<_> = nodes.iter().filter(|node| node.kind() == NodeKind::ComptimeInvocation).collect();
        assert_eq!(binds.len(), 2);
        assert_ne!(binds[0].id().unwrap(), binds[1].id().unwrap());
        assert_eq!(binds[0].edges(), binds[1].edges());

        let mut divergent = value.clone();
        divergent.value = vec![99];
        assert!(accept_results(preparation, vec![
            invocation(7, value), invocation(8, divergent),
        ], vec![], one_byte).is_err());
    }
}
