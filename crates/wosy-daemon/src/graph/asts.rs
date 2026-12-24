//! AST lookup is a typed storage index, not visibility of arbitrary content.
//! Every candidate is selected from a file header already reachable through a
//! source capability. A newly connected project can share its locked files.
use super::{load, EdgeKind, Error, GraphRead, Node, NodeId, NodeKind};
use serde::Deserialize;
use surrealkv::Transaction;
use wosy_protocol::Identity;
use wosy_syntax::SourceIdentity;

const AST: u8 = 13;
const AST_ITEM: u8 = 22;

#[derive(Deserialize)]
struct Header {
    producer: [u8; 32],
    source: SourceIdentity,
    fragments: u32,
}

fn key(file: NodeId, source: &SourceIdentity, producer: [u8; 32]) -> Result<Vec<u8>, Error> {
    let mut key = vec![AST];
    let mut hash = blake3::Hasher::new_derive_key("Wosy AST source identity v1");
    hash.update(&serde_json::to_vec(source)?);
    key.extend_from_slice(&file.0);
    key.extend_from_slice(&producer);
    key.extend_from_slice(hash.finalize().as_bytes());
    Ok(key)
}

fn item_index(stamp: &[u8; 32]) -> Vec<u8> {
    let mut key = vec![AST_ITEM];
    key.extend_from_slice(stamp);
    key
}

fn entry(node: &Node) -> Result<Option<Vec<u8>>, Error> {
    if node.kind() == NodeKind::AstFragment {
        #[derive(Deserialize)]
        struct FragmentHeader { item: Option<[u8; 32]> }
        let header: FragmentHeader = serde_json::from_slice(node.data())?;
        if !node.edges().is_empty() { return Err(Error::Invalid("AST fragment owns unexpected edges")); }
        return Ok(header.item.as_ref().map(item_index));
    }
    if node.kind() != NodeKind::Ast { return Ok(None); }
    let metadata: Header = serde_json::from_slice(node.data())?;
    let source_edges: Vec<_> = node.edges().iter().filter(|edge| edge.kind == EdgeKind::DerivedFrom).collect();
    let [source] = &source_edges[..] else { return Err(Error::Invalid("AST must depend on one file header")); };
    if source.slot != 0 || node.edges().len() != metadata.fragments as usize + 1
        || !node.edges().iter().filter(|edge| edge.kind != EdgeKind::DerivedFrom).enumerate()
            .all(|(slot, edge)| edge.kind == EdgeKind::Contains && edge.slot as usize == slot)
    {
        return Err(Error::Invalid("AST fragments are not partitioned canonically"));
    }
    Ok(Some(key(source.to, &metadata.source, metadata.producer)?))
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

fn fragment_nodes<'a>(tx: &'a Transaction, ast: &'a Node) -> Result<impl Iterator<Item = Result<Node, Error>> + 'a, Error> {
    if ast.kind() != NodeKind::Ast || entry(ast)?.is_none() { return Err(Error::Invalid("expected file AST")); }
    Ok(ast.edges().iter().filter(|edge| edge.kind == EdgeKind::Contains).map(|edge| {
        let node = load(tx, edge.to)?;
        if node.kind() != NodeKind::AstFragment || !node.edges().is_empty() {
            return Err(Error::Invalid("file AST points to an invalid fragment"));
        }
        Ok(node)
    }))
}

fn fragments(tx: &Transaction, ast: &Node) -> Result<Vec<Node>, Error> {
    fragment_nodes(tx, ast)?.collect()
}

impl GraphRead<'_> {
    #[cfg(feature = "compiler-kernel")]
    pub(crate) fn ast_fragments(&self, ast: &Node) -> Result<Vec<Node>, Error> { fragments(&self.tx, ast) }

    #[cfg(feature = "compiler-kernel")]
    pub(crate) fn ast_item(&self, stamp: &[u8; 32]) -> Result<Option<(NodeId, Node)>, Error> {
        // The caller computes the stamp from an already-selected CST
        // item plus its actual file, syntax shape and compiler producer.
        let index = item_index(stamp);
        let Some(bytes) = self.tx.get(&index)? else { return Ok(None); };
        let id = NodeId(bytes.try_into().map_err(|_| Error::Invalid("invalid AST item index"))?);
        let node = load(&self.tx, id)?;
        if node.kind() != NodeKind::AstFragment || entry(&node)?.as_ref() != Some(&index) {
            return Err(Error::Invalid("AST item index identifies another typed fragment"));
        }
        Ok(Some((id, node)))
    }

    pub(crate) fn selected_file_ast(
        &self,
        package: Identity,
        path: &str,
        project_name: String,
        package_name: String,
        producer: [u8; 32],
    ) -> Result<Option<(super::sources::SelectedExecutable<'_>, Option<Node>)>, Error> {
        let Some(file) = self.selected_executable(package, path, project_name, package_name)?
            else { return Ok(None); };
        let address = key(file.id, &file.source, producer)?;
        let Some(bytes) = self.tx.get(&address)? else { return Ok(Some((file, None))); };
        let node = load(&self.tx, NodeId(bytes.try_into().map_err(|_| Error::Invalid("invalid AST index"))?))?;
        if entry(&node)?.as_ref() != Some(&address) {
            return Err(Error::Invalid("AST index does not match the selected file and producer"));
        }
        Ok(Some((file, Some(node))))
    }
}


#[cfg(feature = "compiler-kernel")]
pub(crate) struct SelectedAsts<'a> {
    tx: &'a Transaction,
    root: &'a Node,
}

#[cfg(feature = "compiler-kernel")]
pub(crate) struct SelectedAst<'a> {
    tx: &'a Transaction,
    ast: Node,
}

#[cfg(feature = "compiler-kernel")]
impl SelectedAst<'_> {
    pub(crate) fn header(&self) -> &Node { &self.ast }

    pub(crate) fn fragments(&self) -> Result<impl Iterator<Item = Result<Node, Error>> + '_, Error> {
        fragment_nodes(self.tx, &self.ast)
    }
}

#[cfg(feature = "compiler-kernel")]
impl SelectedAsts<'_> {
    pub(crate) fn file(&self, slot: usize) -> Result<SelectedAst<'_>, Error> {
        let edge = self.root.edge(EdgeKind::Contains,
            u32::try_from(slot).map_err(|_| Error::Invalid("retained Prepare is missing an AST input"))?)
            .ok_or(Error::Invalid("retained Prepare is missing an AST input"))?;
        let node = load(self.tx, edge.to)?;
        if node.kind() != NodeKind::Ast { return Err(Error::Invalid("Prepare input is not canonical AST")); }
        Ok(SelectedAst { tx: self.tx, ast: node })
    }
}

#[cfg(feature = "compiler-kernel")]
impl super::GraphStore {
    /// A selected Prepare may lazily load compiler inputs, one fragment at
    /// a time. Never expose this lookup by arbitrary node id on the wire.
    pub(crate) fn with_selected_asts<T>(
        &self, snapshot: super::SnapshotId,
        read: impl FnOnce(&Node, &SelectedAsts<'_>) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let tx = self.tree.begin_with_mode(surrealkv::Mode::ReadOnly)?;
        let root = super::read_root(&tx, snapshot)?.ok_or(Error::Missing(snapshot.0))?;
        let selected: super::Snapshot = serde_json::from_slice(root.data())?;
        let prepare = selected.roots.get(&super::RootKind::Preparation)
            .ok_or(Error::Invalid("selected snapshot contains no Prepare"))?;
        let root = load(&tx, *prepare)?;
        if root.kind() != NodeKind::Lowered { return Err(Error::Invalid("selected Prepare has wrong node kind")); }
        read(&root, &SelectedAsts { tx: &tx, root: &root })
    }
}
