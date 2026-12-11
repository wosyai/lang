//! The Git source index maps an exact locked revision to one global
//! package source. Edits are separate graph overlay nodes.
use super::{load, Edge, EdgeKind, Error, GraphStore, Node, NodeId, NodeKind};
use serde::{Deserialize, Serialize};
use surrealkv::{Mode, Transaction};

const GIT: u8 = 6;
const GIT_OVERLAY: u8 = 26;
const GIT_EFFECTIVE: u8 = 27;

fn overlay_index(base: NodeId, change: NodeId) -> [u8; 65] {
    let mut result = [0; 65];
    result[0] = GIT_OVERLAY;
    result[1..33].copy_from_slice(&base.0);
    result[33..].copy_from_slice(&change.0);
    result
}

fn effective_index(base: NodeId, verified_baseline: [u8; 32]) -> [u8; 65] {
    let mut bytes = [0; 65];
    bytes[0] = GIT_EFFECTIVE;
    bytes[1..33].copy_from_slice(&base.0);
    bytes[33..].copy_from_slice(&verified_baseline);
    bytes
}

#[derive(Clone, Copy)]
struct EffectiveSource {
    base: NodeId,
    baseline: [u8; 32],
    executable: NodeId,
    annotations: NodeId,
}

impl EffectiveSource {
    fn node(self) -> Result<Node, Error> {
        Node::new(NodeKind::PackageEffectiveView, self.baseline.to_vec(), vec![
            Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: self.base },
            Edge { kind: EdgeKind::Contains, slot: 0, to: self.executable },
            Edge { kind: EdgeKind::Contains, slot: 1, to: self.annotations },
        ])
    }

    fn read(node: &Node) -> Result<Option<Self>, Error> {
        if node.kind() != NodeKind::PackageEffectiveView { return Ok(None); }
        let (Some(base), Some(executable), Some(annotations)) = (
            node.edge(EdgeKind::DerivedFrom, 0), node.edge(EdgeKind::Contains, 0), node.edge(EdgeKind::Contains, 1),
        ) else { return Err(Error::Invalid("incomplete package effective source view")); };
        let value = Self {
            base: base.to, executable: executable.to, annotations: annotations.to,
            baseline: node.data().try_into().map_err(|_| Error::Invalid("invalid sealed package source identity"))?,
        };
        if value.node()? != *node { return Err(Error::Invalid("noncanonical package effective source view")); }
        Ok(Some(value))
    }
}

fn overlay_from_effective(
    row: &PackageRevision, effective: EffectiveSource, change: NodeId,
) -> Result<Node, Error> {
    let overlay = row.overlay_with_annotations(effective.base, effective.executable, effective.annotations, change)?;
    let mut edges = overlay.edges().to_vec();
    edges.push(Edge { kind: EdgeKind::Uses, slot: 0, to: effective.node()?.id()? });
    Node::new(NodeKind::PackagePatch, overlay.data().to_vec(), edges)
}

pub(super) fn patch_record(identity: &GitPackageKey, stack: [u8; 32]) -> Result<Node, Error> {
    Node::new(NodeKind::Dependency, serde_json::to_vec(&("verified-project-package-patch-v1", identity, stack))?, vec![])
}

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

    fn index(&self, schema: Option<&wosy_protocol::Identity>) -> Vec<u8> {
        let mut key = vec![GIT];
        key.extend_from_slice(&self.origin);
        key.extend_from_slice(self.revision.as_bytes());
        key.push(0);
        key.extend_from_slice(self.tree.as_bytes());
        if let Some(schema) = schema { key.extend_from_slice(&schema.0); }
        key
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct PackageRevision {
    pub identity: GitPackageKey,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_schema: Option<wosy_protocol::Identity>,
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
        self.overlay_with_annotations(base_package, patched_source, self.annotations, patch)
    }

    /// A patch may change typed comments independently of executable
    /// syntax. When it does not, retain the very same pristine annotation
    /// root rather than cloning it under the consumer's identity.
    pub fn overlay_with_annotations(&self, base_package: NodeId, patched_source: NodeId,
        annotations: NodeId, patch: NodeId) -> Result<Node, Error>
    {
        if self.graph_node()?.id()? != base_package {
            return Err(Error::Invalid("patch requested for a different base package"));
        }
        let mut dependencies = vec![
            Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: base_package },
            Edge { kind: EdgeKind::DerivedFrom, slot: 1, to: patch },
            Edge { kind: EdgeKind::Contains, slot: 0, to: patched_source },
        ];
        // The existing compact form means the annotation root is inherited
        // through the pristine package, not that annotations are missing.
        if annotations != self.annotations {
            dependencies.push(Edge { kind: EdgeKind::Contains, slot: 1, to: annotations });
        }
        Node::new(NodeKind::PackagePatch, serde_json::to_vec(&self.identity)?, dependencies)
    }
}

/// Accept the client's full initial lowered CST only against files the
/// package manager read from the exact pinned original. This is source
/// admission, not compiling those files or scheduling Build or Check.
fn package(node: &Node) -> Result<Option<PackageRevision>, Error> {
    if node.kind() != NodeKind::PackageSource { return Ok(None); }
    let row: PackageRevision = serde_json::from_slice(node.data())?;
    if row.graph_node()? != *node { return Err(Error::Invalid("noncanonical package source")); }
    Ok(Some(row))
}

fn validate_package_roots(tx: &Transaction, row: &PackageRevision) -> Result<(), Error> {
    if load(tx, row.executable_source)?.kind() != NodeKind::SourceTree
        || load(tx, row.annotations)?.kind() != NodeKind::AnnotationTree
    {
        return Err(Error::Invalid("locked Git source has the wrong executable or annotation root type"));
    }
    Ok(())
}

pub(super) fn register(tx: &mut Transaction, id: NodeId, node: &Node) -> Result<(), Error> {
    if let Some(row) = package(node)? {
        validate_package_roots(tx, &row)?;
        let index = row.identity.index(row.source_schema.as_ref());
        if let Some(previous) = tx.get_for_update(&index)? {
            if previous.as_slice() != id.0 {
                return Err(Error::Invalid("locked Git source is already bound to another root"));
            }
        } else {
            tx.set(index, id.0.to_vec())?;
        }
    } else if let Some(source) = EffectiveSource::read(node)? {
        let base = load(tx, source.base)?;
        let row = package(&base)?.ok_or(Error::Invalid("effective package source lacks its original"))?;
        validate_package_roots(tx, &row)?;
        if load(tx, source.executable)?.kind() != NodeKind::SourceTree
            || load(tx, source.annotations)?.kind() != NodeKind::AnnotationTree
        { return Err(Error::Invalid("effective package source has the wrong source plane type")); }
        let index = effective_index(source.base, source.baseline);
        match tx.get_for_update(index.as_slice())? {
            Some(known) if known.as_slice() == id.0 => {}
            Some(_) => return Err(Error::Invalid("sealed package bytes select two canonical source views")),
            None => tx.set(index.as_slice(), id.0.to_vec())?,
        }
    } else if node.kind() == NodeKind::PackagePatch {
        let (Some(base), Some(change), Some(effective)) = (
            node.edge(EdgeKind::DerivedFrom, 0), node.edge(EdgeKind::DerivedFrom, 1),
            node.edge(EdgeKind::Contains, 0),
        ) else {
            return Err(Error::Invalid("patch overlay lacks provenance or effective source"));
        };
        let base_node = load(tx, base.to)?;
        let row = package(&base_node)?.ok_or(Error::Invalid("patch overlay does not refer to a pristine package"))?;
        validate_package_roots(tx, &row)?;
        let annotations = node.edge(EdgeKind::Contains, 1).map_or(row.annotations, |edge| edge.to);
        let expected = if let Some(shared) = node.edge(EdgeKind::Uses, 0) {
            let found = load(tx, shared.to)?;
            let source = EffectiveSource::read(&found)?.ok_or(Error::Invalid("overlay has no selected effective source"))?;
            if (source.base, source.executable, source.annotations) != (base.to, effective.to, annotations) {
                return Err(Error::Invalid("overlay and selected effective source disagree"));
            }
            overlay_from_effective(&row, source, change.to)?
        } else { row.overlay_with_annotations(base.to, effective.to, annotations, change.to)? };
        if expected != *node || load(tx, effective.to)?.kind() != NodeKind::SourceTree
            || load(tx, annotations)?.kind() != NodeKind::AnnotationTree
        {
            return Err(Error::Invalid("patch overlay disagrees with its exact pristine source or graph type"));
        }
        let index = overlay_index(base.to, change.to);
        match tx.get_for_update(index.as_slice())? {
            Some(prior) if prior.as_slice() == id.0 => {}
            Some(_) => return Err(Error::Invalid("one exact package patch selected two effective roots")),
            None => tx.set(index.as_slice(), id.0.to_vec())?,
        }
    }
    Ok(())
}

pub(super) fn remove(tx: &mut Transaction, id: NodeId, node: &Node) -> Result<(), Error> {
    if let Some(row) = package(node)? {
        let index = row.identity.index(row.source_schema.as_ref());
        if tx.get_for_update(&index)?.is_some_and(|current| current.as_slice() == id.0) {
            tx.delete(index)?;
        }
    } else if let Some(source) = EffectiveSource::read(node)? {
        let index = effective_index(source.base, source.baseline);
        if tx.get_for_update(index.as_slice())?.is_some_and(|known| known.as_slice() == id.0) {
            tx.delete(index.as_slice())?;
        }
    } else if node.kind() == NodeKind::PackagePatch {
        let (Some(base), Some(change)) = (node.edge(EdgeKind::DerivedFrom, 0), node.edge(EdgeKind::DerivedFrom, 1))
            else { return Err(Error::Invalid("retired package overlay lacks its original index key")); };
        let index = overlay_index(base.to, change.to);
        if tx.get_for_update(index.as_slice())?.is_some_and(|current| current.as_slice() == id.0) { tx.delete(index.as_slice())?; }
    }
    Ok(())
}

#[derive(Clone, Debug, Eq, PartialEq)]

impl GraphStore {
    /// Resolve an exact previously accepted overlay only after selecting
    /// its pristine base by the authorized origin, tree, and producer
    /// schema. The caller cannot ask for an arbitrary graph node ID.
    pub(crate) fn git_overlay(&self, base: NodeId, identity: &GitPackageKey, stack: [u8; 32])
        -> Result<Option<NodeId>, Error>
    {
        let change = patch_record(identity, stack)?.id()?;
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        let Some(bytes) = tx.get(overlay_index(base, change).as_slice())? else { return Ok(None); };
        let id = NodeId(bytes.try_into().map_err(|_| Error::Invalid("invalid package overlay index identity"))?);
        let node = load(&tx, id)?;
        if node.kind() != NodeKind::PackagePatch
            || node.edge(EdgeKind::DerivedFrom, 0).map(|edge| edge.to) != Some(base)
            || node.edge(EdgeKind::DerivedFrom, 1).map(|edge| edge.to) != Some(change)
        {
            return Err(Error::Invalid("package overlay index is not established by the selected base and patch"));
        }
        Ok(Some(id))
    }

    fn git_effective_source(&self, base: NodeId, baseline: [u8; 32]) -> Result<Option<EffectiveSource>, Error> {
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        let Some(bytes) = tx.get(effective_index(base, baseline).as_slice())? else { return Ok(None); };
        let id = NodeId(bytes.try_into().map_err(|_| Error::Invalid("invalid effective package index identity"))?);
        let node = load(&tx, id)?;
        let source = EffectiveSource::read(&node)?.ok_or(Error::Invalid("package index does not select effective source"))?;
        if (source.base, source.baseline) != (base, baseline) {
            return Err(Error::Invalid("package effective index disagrees with its selected inputs"));
        }
        Ok(Some(source))
    }

    pub(crate) fn has_effective_package_view(&self, base: NodeId, baseline: [u8; 32]) -> Result<bool, Error> {
        Ok(self.git_effective_source(base, baseline)?.is_some())
    }

    /// Internal dependency lookup after the resolver authorized the exact
    /// origin, revision and tree. Not a public graph capability.
    pub fn git_package(&self, identity: &GitPackageKey) -> Result<Option<(NodeId, PackageRevision)>, Error> {
        self.git_package_for_schema(identity, None)
    }

    pub fn git_package_for_schema(&self, identity: &GitPackageKey, schema: Option<wosy_protocol::Identity>)
        -> Result<Option<(NodeId, PackageRevision)>, Error>
    {
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        let Some(bytes) = tx.get(identity.index(schema.as_ref()))? else { return Ok(None); };
        let id = NodeId(bytes.try_into().map_err(|_| Error::Invalid("invalid package root index"))?);
        let node = load(&tx, id)?;
        let row = package(&node)?.ok_or(Error::Invalid("package index refers to another node type"))?;
        if row.identity != *identity || row.source_schema != schema {
            return Err(Error::Invalid("package index identity mismatch"));
        }
        validate_package_roots(&tx, &row)?;
        Ok(Some((id, row)))
    }
}


#[cfg(test)]
pub(super) fn verified_overlay_fixture(
    row: &PackageRevision, base: NodeId, baseline: [u8; 32], executable: NodeId, patch: NodeId,
) -> Result<(Node, Node), Error> {
    let source = EffectiveSource { base, baseline, executable, annotations: row.annotations };
    Ok((source.node()?, overlay_from_effective(row, source, patch)?))
}
