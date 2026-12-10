//! AST lookup is a typed storage index, not visibility of arbitrary content.
//! Every candidate is selected from a file header already reachable through a
//! source capability. A newly connected project can share its locked files.
use super::{load, Edge, EdgeKind, Error, GraphRead, Node, NodeId, NodeKind};
use serde::Deserialize;
use surrealkv::Transaction;
use wosy_protocol::Identity;
use wosy_syntax::SourceIdentity;

const AST: u8 = 13;

#[derive(Deserialize)]
struct Header {
    producer: [u8; 32],
    declarations: Source,
}

#[derive(Deserialize)]
struct Source { source: SourceIdentity }

fn key(file: NodeId, source: &SourceIdentity, producer: [u8; 32]) -> Result<Vec<u8>, Error> {
    let mut key = vec![AST];
    let mut hash = blake3::Hasher::new_derive_key("Wosy AST source identity v1");
    hash.update(&serde_json::to_vec(source)?);
    key.extend_from_slice(&file.0);
    key.extend_from_slice(&producer);
    key.extend_from_slice(hash.finalize().as_bytes());
    Ok(key)
}

fn entry(node: &Node) -> Result<Option<Vec<u8>>, Error> {
    if node.kind() != NodeKind::Ast { return Ok(None); }
    let [Edge { kind: EdgeKind::DerivedFrom, slot: 0, to }] = node.edges() else {
        return Err(Error::Invalid("AST must depend on one typed file header"));
    };
    let metadata: Header = serde_json::from_slice(node.data())?;
    Ok(Some(key(*to, &metadata.declarations.source, metadata.producer)?))
}

pub(super) fn register(tx: &mut Transaction, id: NodeId, ast: &Node) -> Result<(), Error> {
    if let Some(address) = entry(ast)? {
        match tx.get_for_update(&address)? {
            Some(previous) if previous.as_slice() == id.0 => {}
            Some(_) => return Err(Error::Invalid("same AST source and producer yielded incompatible nodes")),
            None => tx.set(address, id.0.to_vec())?,
        }
    }
    Ok(())
}

pub(super) fn remove(tx: &mut Transaction, id: NodeId, ast: &Node) -> Result<(), Error> {
    if let Some(address) = entry(ast)? {
        if tx.get_for_update(&address)?.is_some_and(|entry| entry.as_slice() == id.0) {
            tx.delete(address)?;
        }
    }
    Ok(())
}

impl GraphRead<'_> {
    pub(crate) fn selected_file_ast(
        &self,
        package: Identity,
        path: &str,
        project_name: String,
        package_name: String,
        producer: [u8; 32],
    ) -> Result<Option<(NodeId, SourceIdentity, Option<Node>)>, Error> {
        let Some((file, source)) = self.selected_file_provenance(package, path, project_name, package_name)?
            else { return Ok(None); };
        let address = key(file, &source, producer)?;
        let Some(bytes) = self.tx.get(&address)? else { return Ok(Some((file, source, None))); };
        let node = load(&self.tx, NodeId(bytes.try_into().map_err(|_| Error::Invalid("invalid AST index"))?))?;
        if entry(&node)?.as_ref() != Some(&address) {
            return Err(Error::Invalid("AST index does not match the selected file and producer"));
        }
        Ok(Some((file, source, Some(node))))
    }
}


#[cfg(feature = "compiler-kernel")]
impl super::GraphStore {
    /// A selected Prepare may lazily load compiler inputs, one node at a time.
    /// Never expose this lookup by arbitrary node id on the wire.
    pub(crate) fn with_selected_asts<T>(
        &self, snapshot: super::SnapshotId,
        read: impl FnOnce(&Node, &mut dyn FnMut(usize) -> Result<Node, Error>) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let tx = self.tree.begin_with_mode(surrealkv::Mode::ReadOnly)?;
        let root = super::read_root(&tx, snapshot)?.ok_or(Error::Missing(snapshot.0))?;
        let selected: super::Snapshot = serde_json::from_slice(root.data())?;
        let prepare = selected.roots.get(&super::RootKind::Preparation)
            .ok_or(Error::Invalid("selected snapshot contains no Prepare"))?;
        let root = load(&tx, *prepare)?;
        if root.kind() != NodeKind::Lowered { return Err(Error::Invalid("selected Prepare has wrong node kind")); }
        let contains: Vec<_> = root.edges().iter().filter(|edge| edge.kind == EdgeKind::Contains).copied().collect();
        let mut next = |slot: usize| {
            let edge = contains.get(slot).filter(|edge| edge.slot as usize == slot)
                .ok_or(Error::Invalid("retained Prepare is missing an AST input"))?;
            let node = load(&tx, edge.to)?;
            if node.kind() != NodeKind::Ast { return Err(Error::Invalid("Prepare input is not canonical AST")); }
            Ok(node)
        };
        read(&root, &mut next)
    }
}
