//! Convert a validated, base-rooted CST delta into persistent graph nodes.
//! The compiler will derive semantic representations from the graph, not
//! from serialized client-produced AST, CFG, or typed facts.

use super::{load, Edge, EdgeKind, Error, GraphRead, Node, NodeId, NodeKind};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use wosy_protocol::{source::{identity, validated_additions}, CstDelta, CstReference, Identity, SourcePlane, StructuralElement};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
struct FileHeader {
    package: Identity,
    path: String,
    element: Identity,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
struct CstRecord {
    wire: Identity,
    element: StructuralElement,
}

/// Derived only from the previous accepted file and annotation nodes, not
/// from a global hash lookup or client-supplied graph node.
pub struct KnownFile {
    source: FileHeader,
    source_node: NodeId,
    annotations: FileHeader,
    annotation_file: NodeId,
    members: BTreeMap<Identity, (NodeId, StructuralElement)>,
}

pub enum SourceDeltaPlan {
    Remove,
    Replace {
        executable: NodeId,
        annotations: NodeId,
        nodes: Vec<Node>,
    },
}

impl GraphRead<'_> {
    pub(super) fn source_header(
        &self,
        source_path: &[(EdgeKind, u32)],
        expected_package: Identity,
        expected_path: &str,
        project_name: String,
        package_name: String,
    ) -> Result<Option<(NodeId, wosy_syntax::SourceIdentity)>, Error> {
        let Some(node) = self.follow(source_path)? else { return Ok(None); };
        let id = node.id()?;
        let (header, _) = typed_header(node, NodeKind::File)?;
        if header.package != expected_package || header.path != expected_path {
            return Err(Error::Invalid("source header differs from selected package and path"));
        }
        let digest = blake3::Hash::from_bytes(header.element.0).to_hex().to_string();
        Ok(Some((id, wosy_syntax::SourceIdentity::new(project_name, package_name, header.path, digest))))
    }

    pub fn known_file(
        &self, source_path: &[(EdgeKind, u32)], annotations_path: &[(EdgeKind, u32)],
    ) -> Result<Option<KnownFile>, Error> {
        self.file_members(source_path, annotations_path, None)
    }

    pub(super) fn file_members(
        &self, source_path: &[(EdgeKind, u32)], annotations_path: &[(EdgeKind, u32)],
        references: Option<&[CstReference]>,
    ) -> Result<Option<KnownFile>, Error> {
        match (self.follow(source_path)?, self.follow(annotations_path)?) {
            (None, None) => Ok(None),
            (Some(source), Some(annotations)) => {
                let source_file_id = source.id()?;
                let (source, source_node) = typed_header(source, NodeKind::File)?;
                let annotation_file = annotations.id()?;
                let (annotations, annotation_node) = typed_header(annotations, NodeKind::AnnotationTree)?;
                if source.package != annotations.package || source.path != annotations.path {
                    return Err(Error::Invalid("source and annotations belong to different files"));
                }
                if let Some(references) = references {
                    let members = self.selected_members(
                        (source.element, source_node), (annotations.element, annotation_node), references,
                    )?;
                    return Ok(Some(KnownFile { source, source_node: source_file_id, annotations, annotation_file, members }));
                }
                let mut members = BTreeMap::new();
                let mut visited = BTreeSet::new();
                let mut pending = vec![(source.element, source_node), (annotations.element, annotation_node)];
                while let Some((expected, id)) = pending.pop() {
                    if !visited.insert((expected, id)) { continue; }
                    let node = load(&self.tx, id)?;
                    let record: CstRecord = serde_json::from_slice(node.data())?;
                    if record.wire != expected || identity(&record.element)? != expected
                        || node.kind() != node_kind(&record.element)
                    {
                        return Err(Error::Invalid("stored CST identity mismatch"));
                    }
                    let children = children(&record.element);
                    if node.edges.len() != children.len() {
                        return Err(Error::Invalid("stored CST children mismatch"));
                    }
                    for (slot, (&wire, edge)) in children.iter().zip(&node.edges).enumerate() {
                        if edge.kind != EdgeKind::Contains || edge.slot as usize != slot {
                            return Err(Error::Invalid("stored CST edge order mismatch"));
                        }
                        pending.push((wire, edge.to));
                    }
                    if members.insert(record.wire, (id, record.element)).is_some_and(|old| old.0 != id) {
                        return Err(Error::Invalid("inconsistent stored CST mapping"));
                    }
                }
                Ok(Some(KnownFile { source, source_node: source_file_id, annotations, annotation_file, members }))
            }
            _ => Err(Error::Invalid("only one prior source plane exists")),
        }
    }

    /// Follow only the closure boundary supplied by the delta. A position
    /// is authenticated by child edges starting from the exact selected
    /// old source/annotation header, not arbitrary global node lookup.
    fn selected_members(
        &self,
        executable: (Identity, NodeId),
        annotation: (Identity, NodeId),
        references: &[CstReference],
    ) -> Result<BTreeMap<Identity, (NodeId, StructuralElement)>, Error> {
        let mut members = BTreeMap::new();
        let mut visited = BTreeMap::new();
        for reference in references {
            let (mut expected, mut current) = match reference.plane {
                SourcePlane::Executable => executable,
                SourcePlane::Annotation => annotation,
            };
            for slot in reference.path.iter().copied().map(Some).chain([None]) {
                if let std::collections::btree_map::Entry::Vacant(entry) = visited.entry(current) {
                    let node = load(&self.tx, current)?;
                    let record: CstRecord = serde_json::from_slice(node.data())?;
                    if identity(&record.element)? != record.wire || node.kind() != node_kind(&record.element)
                        || children(&record.element).len() != node.edges().len()
                    {
                        return Err(Error::Invalid("stored CST reference node is not canonical"));
                    }
                    entry.insert((record, node));
                }
                let (record, node) = &visited[&current];
                if record.wire != expected { return Err(Error::Invalid("stored CST reference disagrees with its parent")); }
                let Some(slot) = slot else {
                    if reference.id != expected || members.insert(expected, (current, record.element.clone())).is_some() {
                        return Err(Error::Invalid("old CST position does not identify the claimed element"));
                    }
                    break;
                };
                let child = node.edges().get(slot as usize)
                    .ok_or(Error::Invalid("old CST position has no such child"))?;
                if child.kind != EdgeKind::Contains || child.slot != slot {
                    return Err(Error::Invalid("old CST position is not a child"));
                }
                expected = children(&record.element)[slot as usize];
                current = child.to;
            }
        }
        Ok(members)
    }
}

impl KnownFile {
    pub fn executable_file(&self) -> NodeId { self.source_node }
    pub fn annotation_file(&self) -> NodeId { self.annotation_file }

    /// Select executable provenance, not annotation bytes or a revision
    /// event. True source positions are available from the separate tool CST.
    pub fn executable_provenance(&self, project: String, package: String) -> wosy_syntax::SourceIdentity {
        let digest = blake3::Hash::from_bytes(self.source.element.0).to_hex().to_string();
        wosy_syntax::SourceIdentity::new(project, package, self.source.path.clone(), digest)
    }

    pub fn canonical_cst(
        &self, source: wosy_syntax::SourceIdentity, include_annotations: bool,
    ) -> Result<wosy_syntax::CanonicalCstRoot, Error> {
        if self.source.path != source.path {
            return Err(Error::Invalid("provenance path does not match selected file"));
        }
        let root = wosy_protocol::source::restore_lowered(
            self.source.element,
            include_annotations.then_some(self.annotations.element),
            |id| self.members.get(&id).map(|(_, element)| element.clone()),
        )?;
        Ok(wosy_syntax::CanonicalCstRoot::from_snapshot(
            wosy_syntax::CanonicalCstSnapshot { source, root }))
    }
}

fn typed_header(node: Node, expected: NodeKind) -> Result<(FileHeader, NodeId), Error> {
    if node.kind() != expected {
        return Err(Error::Invalid("requested prior node is not the selected file"));
    }
    match node.edges() {
        [Edge { kind: EdgeKind::Contains, slot: 0, to }] => Ok((serde_json::from_slice(node.data())?, *to)),
        _ => Err(Error::Invalid("malformed prior file header")),
    }
}

impl SourceDeltaPlan {
    pub fn from_lowered(delta: &CstDelta, prior: Option<&KnownFile>) -> Result<Self, Error> {
        if let Some(base) = prior {
            if base.source.package != delta.package || base.source.path != delta.path
                || base.annotations.package != delta.package || base.annotations.path != delta.path
            {
                return Err(Error::Invalid("delta does not name the selected prior file"));
            }
        }
        let additions = validated_additions(delta, prior.map(|base| base.source.element), |wire|
            Ok(prior.and_then(|base| base.members.get(&wire)).map(|(_, element)| element.clone())))?;
        let (Some(executable), Some(annotations)) = (delta.file, delta.annotations) else {
            return Ok(Self::Remove);
        };
        let supplied: BTreeMap<_, _> = additions.into_iter().map(|row| (row.id, row.element)).collect();
        let mut nodes = Vec::new();
        let mut created = BTreeMap::new();
        // Process child content identities before parents without recursion.
        let mut pending = vec![(executable, false), (annotations, false)];
        let mut active = BTreeSet::new();
        while let Some((wire, exiting)) = pending.pop() {
            if lookup(wire, &created, prior).is_some() { continue; }
            let element = supplied.get(&wire).ok_or(Error::Invalid("delta edge is not in its authorized base"))?;
            if !exiting {
                if !active.insert(wire) { return Err(Error::Invalid("cycle in CST graph")); }
                pending.push((wire, true));
                pending.extend(children(element).iter().rev().map(|&wire| (wire, false)));
                continue;
            }
            active.remove(&wire);
            let edges = children(element).iter().enumerate().map(|(slot, &wire)| {
                Ok(Edge {
                    kind: EdgeKind::Contains,
                    slot: u32::try_from(slot).map_err(|_| Error::Invalid("CST edge index exceeds format"))?,
                    to: lookup(wire, &created, prior).ok_or(Error::Invalid("unresolved CST child"))?,
                })
            }).collect::<Result<Vec<_>, Error>>()?;
            let record = CstRecord { wire, element: element.clone() };
            let node = Node::new(node_kind(element), serde_json::to_vec(&record)?, edges)?;
            created.insert(wire, node.id()?);
            nodes.push(node);
        }
        let mut file = |wire, kind| -> Result<NodeId, Error> {
            let header = FileHeader { package: delta.package, path: delta.path.clone(), element: wire };
            let to = lookup(wire, &created, prior).ok_or(Error::Invalid("unresolved file root"))?;
            let node = Node::new(kind, serde_json::to_vec(&header)?, vec![
                Edge { kind: EdgeKind::Contains, slot: 0, to }
            ])?;
            let id = node.id()?;
            nodes.push(node);
            Ok(id)
        };
        let executable = file(executable, NodeKind::File)?;
        let annotations = file(annotations, NodeKind::AnnotationTree)?;
        Ok(Self::Replace { executable, annotations, nodes })
    }
}

fn lookup(
    id: Identity, new: &BTreeMap<Identity, NodeId>, prior: Option<&KnownFile>,
) -> Option<NodeId> {
    new.get(&id).copied().or_else(|| prior.and_then(|file| file.members.get(&id)).map(|entry| entry.0))
}

fn children(element: &StructuralElement) -> &[Identity] {
    match element {
        StructuralElement::Node { children, .. } => children,
        StructuralElement::AnnotationRoot { entries } => entries,
        StructuralElement::Token { .. } | StructuralElement::Annotation { .. } => &[],
    }
}

fn node_kind(element: &StructuralElement) -> NodeKind {
    match element {
        StructuralElement::Node { .. } => NodeKind::Cst,
        StructuralElement::Token { .. } => NodeKind::Token,
        StructuralElement::Annotation { .. } | StructuralElement::AnnotationRoot { .. } => NodeKind::AnnotationTree,
    }
}
