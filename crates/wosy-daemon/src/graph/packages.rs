//! The Git source index maps an exact locked revision to one global
//! package source. Edits are separate graph overlay nodes.
use super::{load, Edge, EdgeKind, Error, GraphStore, Node, NodeId, NodeKind};
use serde::{Deserialize, Serialize};
use surrealkv::{Mode, Transaction};

const GIT: u8 = 6;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct GitPackageKey {
    /// Canonical resolver identity without persisting URL userinfo or tokens.
    origin: [u8; 32],
    revision: String,
    tree: String,
}

impl GitPackageKey {
    pub fn from_canonical_origin(origin: &str, revision: &str, tree: &str) -> Result<Self, Error> {
        let object = |v: &str| matches!(v.len(), 40 | 64) &&
            v.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'));
        if origin.is_empty() || origin.as_bytes().contains(&0)
            || !object(revision) || !object(tree) || revision.len() != tree.len()
        {
            return Err(Error::Invalid("invalid canonical locked repository revision"));
        }
        let mut hash = blake3::Hasher::new_derive_key("Wosy canonical Git origin v1");
        hash.update(origin.as_bytes());
        Ok(Self {
            origin: *hash.finalize().as_bytes(),
            revision: revision.to_owned(),
            tree: tree.to_owned(),
        })
    }

    fn index(&self) -> Vec<u8> {
        let mut key = vec![GIT];
        key.extend_from_slice(&self.origin);
        key.extend_from_slice(self.revision.as_bytes());
        key.push(0);
        key.extend_from_slice(self.tree.as_bytes());
        key
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct PackageRevision {
    pub identity: GitPackageKey,
    pub executable_source: NodeId,
    pub annotations: NodeId,
}

impl PackageRevision {
    pub fn graph_node(&self) -> Result<Node, Error> {
        Node::new(NodeKind::PackageSource, serde_json::to_vec(self)?, vec![
            Edge { kind: EdgeKind::Contains, slot: 0, to: self.executable_source },
            Edge { kind: EdgeKind::Contains, slot: 1, to: self.annotations },
        ])
    }

    pub fn overlay(&self, base_package: NodeId, patched_source: NodeId, patch: NodeId) -> Result<Node, Error> {
        if self.graph_node()?.id()? != base_package {
            return Err(Error::Invalid("patch requested for a different base package"));
        }
        Node::new(NodeKind::PackagePatch, serde_json::to_vec(&self.identity)?, vec![
            Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: base_package },
            Edge { kind: EdgeKind::DerivedFrom, slot: 1, to: patch },
            Edge { kind: EdgeKind::Contains, slot: 0, to: patched_source },
        ])
    }
}

fn package(node: &Node) -> Result<Option<PackageRevision>, Error> {
    if node.kind() != NodeKind::PackageSource { return Ok(None); }
    let row: PackageRevision = serde_json::from_slice(node.data())?;
    if row.graph_node()? != *node { return Err(Error::Invalid("noncanonical package source")); }
    Ok(Some(row))
}

pub(super) fn register(tx: &mut Transaction, id: NodeId, node: &Node) -> Result<(), Error> {
    if let Some(row) = package(node)? {
        let index = row.identity.index();
        if let Some(previous) = tx.get_for_update(&index)? {
            if previous.as_slice() != id.0 {
                return Err(Error::Invalid("locked Git source is already bound to another root"));
            }
        } else {
            tx.set(index, id.0.to_vec())?;
        }
    }
    Ok(())
}

pub(super) fn remove(tx: &mut Transaction, id: NodeId, node: &Node) -> Result<(), Error> {
    if let Some(row) = package(node)? {
        let index = row.identity.index();
        if tx.get_for_update(&index)?.is_some_and(|current| current.as_slice() == id.0) {
            tx.delete(index)?;
        }
    }
    Ok(())
}

impl GraphStore {
    /// Internal dependency lookup after the resolver authorized the exact
    /// origin, revision and tree. Not a public graph capability.
    pub fn git_package(&self, identity: &GitPackageKey) -> Result<Option<(NodeId, PackageRevision)>, Error> {
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        let Some(bytes) = tx.get(identity.index())? else { return Ok(None); };
        let id = NodeId(bytes.try_into().map_err(|_| Error::Invalid("invalid package root index"))?);
        let node = load(&tx, id)?;
        let row = package(&node)?.ok_or(Error::Invalid("package index refers to another node type"))?;
        if row.identity != *identity { return Err(Error::Invalid("package index identity mismatch")); }
        Ok(Some((id, row)))
    }
}
