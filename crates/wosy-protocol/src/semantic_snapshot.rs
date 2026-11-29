//! Canonical immutable semantic graph topology. An authored source root,
//! digest alone or wire packet never authorizes publication of these nodes.
use super::{Kind, Node, NodeId, SourcePreparationParts};
use serde::{Deserialize, Serialize};

const VERSION: u16 = 1;

/// Content identity of a full semantic snapshot, not a mutable selection,
/// pin or retention grant. Children are in the spec-defined order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SemanticSnapshotRoot(NodeId);

#[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SemanticSnapshotScope {
    pub authored: NodeId,
    pub project: String,
    pub target: String,
    pub profile: String,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SemanticSnapshotChildren {
    pub configuration: NodeId,
    pub executable: NodeId,
    pub annotations: NodeId,
    pub dependencies: NodeId,
    pub comptime: NodeId,
    pub build: NodeId,
    pub check: NodeId,
}

impl SemanticSnapshotRoot {
    /// The producer must already hold verified typed projection custody.
    /// No source or result blob is copied into the small aggregate root.
    pub fn encode(
        scope: &SemanticSnapshotScope, parts: &SourcePreparationParts<'_>,
        comptime: NodeId, build: NodeId, check: NodeId,
    ) -> Result<(Self, Node), serde_json::Error> {
        let root = Node {
            kind: Kind::SemanticSnapshot,
            data: serde_json::to_vec(&(VERSION, scope))?,
            children: vec![parts.config, parts.executable, parts.annotation, parts.dependencies, comptime, build, check],
        };
        Ok((Self(Node::id(&root.encode())), root))
    }

    pub fn decode(node: &Node) -> Option<(Self, SemanticSnapshotScope, SemanticSnapshotChildren)> {
        if node.kind != Kind::SemanticSnapshot { return None; }
        let (version, scope): (u16, SemanticSnapshotScope) = serde_json::from_slice(&node.data).ok()?;
        if version != VERSION || scope.project.is_empty() || scope.target.is_empty() || scope.profile.is_empty() {
            return None;
        }
        if serde_json::to_vec(&(VERSION, &scope)).ok()?.as_slice() != node.data {
            return None;
        }
        let [configuration, executable, annotations, dependencies, comptime, build, check] =
            <[NodeId; 7]>::try_from(node.children.as_slice()).ok()?;
        Some((Self(Node::id(&node.encode())), scope, SemanticSnapshotChildren {
            configuration, executable, annotations, dependencies, comptime, build, check,
        }))
    }

    /// Interpret an identifier from a local selector. This does not
    /// attest that the immutable root exists or has complete closure.
    pub fn from_identity(id: NodeId) -> Self { Self(id) }

    pub fn identity(self) -> NodeId { self.0 }
}
