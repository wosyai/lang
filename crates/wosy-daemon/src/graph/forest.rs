//! Immutable directory index. A source edit only rewrites its path in the
//! executable or annotation forest; unchanged sibling nodes are reused.

use super::{load, Edge, EdgeKind, Error, GraphRead, Node, NodeId, NodeKind, RevisionEvent, RootKind, SourceDeltaPlan};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use wosy_protocol::{CstReference, Identity};

const EXECUTABLE_SLOT: u32 = 1;
const ANNOTATIONS_SLOT: u32 = 2;
const FILE: u32 = 16;
const LINEAGE_SLOT: u32 = 2;

#[derive(Clone, Copy)]
struct Lineage {
    epoch: RevisionEvent,
    event: RevisionEvent,
    sparse: Option<NodeId>,
}

#[derive(Serialize, Deserialize)]
struct Incarnation {
    package: Identity,
    path: String,
    executable: NodeId,
    birth: RevisionEvent,
}

pub struct SourceForest<'a, 'g> {
    base: Option<&'a GraphRead<'g>>,
    executable: Option<NodeId>,
    annotations: Option<NodeId>,
    pending: BTreeMap<NodeId, Node>,
    edited: BTreeSet<[u8; 32]>,
    lineage: Option<Lineage>,
}

pub struct SourceForestDelta {
    pub executable: NodeId,
    pub annotations: NodeId,
    pub lineage: Option<NodeId>,
    pub nodes: Vec<Node>,
}

impl GraphRead<'_> {
    /// Read only the executable header; a warm Prepare does not traverse
    /// any CST elements or annotation nodes for this file.
    pub fn selected_file_provenance(
        &self,
        package: Identity,
        path: &str,
        project_name: String,
        package_name: String,
    ) -> Result<Option<(NodeId, wosy_syntax::SourceIdentity)>, Error> {
        Ok(self.selected_executable(package, path, project_name, package_name)?
            .map(|header| (header.id, header.source)))
    }

    pub(crate) fn selected_executable(
        &self, package: Identity, path: &str, project_name: String, package_name: String,
    ) -> Result<Option<super::sources::SelectedExecutable<'_>>, Error> {
        let slots = file_slots(file_key(package, path));
        let chain = std::iter::once(EXECUTABLE_SLOT).chain(slots).chain([FILE])
            .map(|slot| (EdgeKind::Contains, slot)).collect::<Vec<_>>();
        self.source_header(&chain, package, path, project_name, package_name)
    }

    fn selected_lineage_index(&self) -> Result<Option<Node>, Error> {
        let Some(provenance) = self.component(RootKind::Provenance)? else { return Ok(None); };
        let Some(edge) = provenance.edge(EdgeKind::About, LINEAGE_SLOT)
            else { return Ok(None); };
        let node = load(&self.tx, edge.to)?;
        if node.kind() != NodeKind::FileLineageIndex {
            return Err(Error::Invalid("selected provenance has the wrong lineage index kind"));
        }
        Ok(Some(node))
    }

    /// Birth of the selected file occurrence, independent of unchanged bytes
    /// occurring in another package, after a deletion, or across an unseen edit.
    pub fn selected_file_birth(&self, package: Identity, path: &str) -> Result<Option<RevisionEvent>, Error> {
        let Some(epoch) = crate::source_revision::selected_file_epoch(self)? else { return Ok(None); };
        let slots = file_slots(file_key(package, path));
        let file_path = std::iter::once(EXECUTABLE_SLOT).chain(slots.iter().copied()).chain([FILE])
            .map(|slot| (EdgeKind::Contains, slot)).collect::<Vec<_>>();
        let Some(file) = self.follow(&file_path)? else { return Ok(None); };
        if file.kind() != NodeKind::File { return Err(Error::Invalid("lineage reference is not a selected file")); }
        let Some(mut birth) = self.selected_lineage_index()? else { return Ok(Some(epoch)); };
        for slot in slots.into_iter().chain([FILE]) {
            if birth.kind() != NodeKind::FileLineageIndex {
                return Err(Error::Invalid("lineage subindex has the wrong kind"));
            }
            let Some(edge) = birth.edge(EdgeKind::Contains, slot)
                else { return Ok(Some(epoch)); };
            birth = load(&self.tx, edge.to)?;
        }
        if birth.kind() != NodeKind::FileIncarnation {
            return Err(Error::Invalid("lineage records the wrong node kind"));
        }
        let record: Incarnation = serde_json::from_slice(birth.data())?;
        if record.package != package || record.path != path || record.executable != file.id()? {
            return Err(Error::Invalid("file lineage does not belong to the selected executable source"));
        }
        Ok(Some(record.birth))
    }

    /// Locate one file from this capability, without accepting arbitrary
    /// graph addresses or traversing sibling files.
    pub fn selected_file(&self, package: Identity, path: &str) -> Result<Option<super::KnownFile>, Error> {
        self.selected_file_members(package, path, None)
    }

    fn selected_file_members(
        &self, package: Identity, path: &str, references: Option<&[CstReference]>,
    ) -> Result<Option<super::KnownFile>, Error> {
        let slots = file_slots(file_key(package, path));
        let chain = |root_slot| std::iter::once(root_slot).chain(slots.iter().copied()).chain([FILE])
            .map(|slot| (EdgeKind::Contains, slot)).collect::<Vec<_>>();
        self.file_members(&chain(EXECUTABLE_SLOT), &chain(ANNOTATIONS_SLOT), references)
    }
}

impl<'a, 'g> SourceForest<'a, 'g> {
    pub fn rooted(base: Option<&'a GraphRead<'g>>) -> Result<Self, Error> {
        let (executable, annotations) = match base {
            Some(base) => (
                base.follow(&[(EdgeKind::Contains, EXECUTABLE_SLOT)])?.map(|node| node.id()).transpose()?,
                base.follow(&[(EdgeKind::Contains, ANNOTATIONS_SLOT)])?.map(|node| node.id()).transpose()?,
            ),
            None => (None, None),
        };
        Ok(Self { base, executable, annotations, pending: BTreeMap::new(), edited: BTreeSet::new(), lineage: None })
    }

    /// Reuse the sparse birth index only along an authenticated adjacent
    /// observation. Otherwise the current event is the default birth and
    /// no file records need to be copied or traversed.
    pub(crate) fn track_lineage(
        &mut self, event: RevisionEvent, adjacent: Option<RevisionEvent>,
    ) -> Result<(), Error> {
        let sparse = match (self.base, adjacent) {
            (Some(base), Some(_)) => base.selected_lineage_index()?
                .map(|node| node.id()).transpose()?,
            _ => None,
        };
        self.lineage = Some(Lineage { epoch: adjacent.unwrap_or(event), event, sparse });
        Ok(())
    }

    pub fn apply(&mut self, delta: &wosy_protocol::CstDelta) -> Result<(), Error> {
        let digest = file_key(delta.package, &delta.path);
        if !self.edited.insert(digest) { return Err(Error::Invalid("file delta repeated in one publication")); }
        let slots = file_slots(digest);

        let prior = if let Some(base) = self.base {
            base.selected_file_members(delta.package, &delta.path, Some(&delta.reused))?
        } else {
            None
        };

        let (executable, annotations) = match SourceDeltaPlan::from_lowered(delta, prior.as_ref())? {
            SourceDeltaPlan::Remove => (None, None),
            SourceDeltaPlan::Replace { executable, annotations, nodes } => {
                for node in nodes { self.pending.insert(node.id()?, node); }
                (Some(executable), Some(annotations))
            }
        };
        let executable_changed = executable != prior.as_ref().map(super::KnownFile::executable_file);
        if let Some(mut lineage) = self.lineage {
            if executable_changed {
                let changed = if let Some(executable) = executable.filter(|_| lineage.event != lineage.epoch) {
                    let data = serde_json::to_vec(&Incarnation { package: delta.package, path: delta.path.clone(),
                        executable, birth: lineage.event })?;
                    let node = Node::new(NodeKind::FileIncarnation, data, vec![])?;
                    let id = node.id()?;
                    self.pending.insert(id, node);
                    Some(id)
                } else { None };
                lineage.sparse = self.edit(lineage.sparse, &slots, changed, NodeKind::FileLineageIndex)?;
                self.lineage = Some(lineage);
            }
        }
        // The delta has been validated and each path appears at most once
        // in this batch. Sibling edits can change the current root but not
        // this leaf: keep the *current* root without walking an unchanged plane.
        if executable_changed {
            self.executable = self.edit(self.executable, &slots, executable, NodeKind::SourceTree)?;
        }
        if annotations != prior.as_ref().map(super::KnownFile::annotation_file) {
            self.annotations = self.edit(self.annotations, &slots, annotations, NodeKind::AnnotationTree)?;
        }
        Ok(())
    }

    fn edit(
        &mut self, old: Option<NodeId>, slots: &[u32], replacement: Option<NodeId>, plane: NodeKind,
    ) -> Result<Option<NodeId>, Error> {
        let mut path = Vec::with_capacity(slots.len() + 1);
        let mut node = old;
        for &slot in slots.iter().chain([&FILE]) {
            let original = node;
            let index = match original {
                Some(id) => self.find_index(id, plane)?,
                None => BTreeMap::new(),
            };
            node = index.get(&slot).copied();
            path.push((slot, index, original));
        }
        let mut current = replacement;
        while let Some((slot, mut index, original)) = path.pop() {
            if index.get(&slot).copied() == current {
                current = original;
                continue;
            }
            if let Some(node) = current { index.insert(slot, node); }
            else { index.remove(&slot); }
            current = if index.is_empty() {
                None
            } else {
                let node = index_node(plane, index)?;
                let id = node.id()?;
                self.pending.insert(id, node);
                Some(id)
            };
        }
        Ok(current)
    }

    fn find_index(&self, id: NodeId, plane: NodeKind) -> Result<BTreeMap<u32, NodeId>, Error> {
        let retained;
        let node = match self.pending.get(&id) {
            Some(node) => node,
            None => {
                let base = self.base.ok_or(Error::Missing(id))?;
                retained = load(&base.tx, id)?;
                &retained
            }
        };
        if node.kind() != plane || !node.data().is_empty() {
            return Err(Error::Invalid("source forest index type mismatch"));
        }
        node.edges().iter().map(|edge| {
            if edge.kind != EdgeKind::Contains || edge.slot > FILE {
                return Err(Error::Invalid("unexpected source forest edge"));
            }
            Ok((edge.slot, edge.to))
        }).collect()
    }

    pub fn finish(mut self) -> Result<SourceForestDelta, Error> {
        let roots = self.executable.into_iter().zip(self.annotations).next();
        let (executable, annotations) = if let Some(roots) = roots {
            roots
        } else if self.executable.is_none() && self.annotations.is_none() {
            let executable = index_node(NodeKind::SourceTree, BTreeMap::new())?;
            let annotations = index_node(NodeKind::AnnotationTree, BTreeMap::new())?;
            let ids = (executable.id()?, annotations.id()?);
            self.pending.insert(ids.0, executable);
            self.pending.insert(ids.1, annotations);
            ids
        } else {
            return Err(Error::Invalid("source and annotations forest disagree"));
        };
        let mut nodes = Vec::new();
        let lineage = self.lineage.and_then(|lineage| lineage.sparse);
        let mut roots = vec![executable, annotations];
        roots.extend(lineage);
        while let Some(id) = roots.pop() {
            // Only new, still reachable records. Older nodes are already
            // closed and do not require traversing the old source tree.
            if let Some(node) = self.pending.remove(&id) {
                roots.extend(node.edges().iter().map(|edge| edge.to));
                nodes.push(node);
            }
        }
        Ok(SourceForestDelta { executable, annotations, lineage, nodes })
    }
}

fn index_node(plane: NodeKind, index: BTreeMap<u32, NodeId>) -> Result<Node, Error> {
    Node::new(plane, Vec::new(), index.into_iter().map(|(slot, to)|
        Edge { kind: EdgeKind::Contains, slot, to }).collect())
}

fn file_key(package: Identity, path: &str) -> [u8; 32] {
    let mut hash = blake3::Hasher::new_derive_key("Wosy root-relative source address v1");
    hash.update(&package.0);
    hash.update(path.as_bytes());
    *hash.finalize().as_bytes()
}

fn file_slots(digest: [u8; 32]) -> Vec<u32> {
    digest.into_iter().flat_map(|byte| [u32::from(byte >> 4), u32::from(byte & 15)]).collect()
}
