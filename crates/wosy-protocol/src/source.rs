//! Content-addressed lowered CST deltas. Parsing/lowering is the caller's
//! responsibility; here we preserve separate executable and annotation roots.

use crate::{CstAddition, CstDelta, Identity, StructuralElement};
use std::{collections::{BTreeMap, BTreeSet}, io};
use wosy_syntax::{CanonicalCstSnapshotElement, CanonicalCstSnapshotNode, SyntaxKind};

pub const LOWERED_CST_FORMAT: u32 = 1;

pub fn identity(element: &StructuralElement) -> Result<Identity, serde_json::Error> {
    let mut hash = blake3::Hasher::new_derive_key("Wosy lowered CST element");
    hash.update(&LOWERED_CST_FORMAT.to_be_bytes());
    hash.update(&serde_json::to_vec(element)?);
    Ok(Identity(*hash.finalize().as_bytes()))
}

#[derive(Debug)]
pub struct FileStructure {
    pub executable: Identity,
    pub annotations: Identity,
    elements: BTreeMap<Identity, StructuralElement>,
}

impl FileStructure {
    /// Source identity and absolute source locations belong to provenance;
    /// they must not prevent sharing equal executable structure.
    pub fn from_lowered(root: &CanonicalCstSnapshotNode) -> io::Result<Self> {
        if root.kind != SyntaxKind::Root { return Err(invalid("lowered source has no root")); }
        let mut elements = BTreeMap::new();
        let mut annotation_ids = Vec::new();
        let executable = collect(root, &mut elements, &mut annotation_ids)?;
        let annotations = insert(&mut elements, StructuralElement::AnnotationRoot { entries: annotation_ids })?;
        Ok(Self { executable, annotations, elements })
    }

    pub fn delta(
        &self,
        package: Identity,
        path: String,
        previous: Option<&Self>,
    ) -> io::Result<CstDelta> {
        portable_path(&path)?;
        let additions = self.elements.iter().filter(|(id, _)| {
            !previous.is_some_and(|old| old.elements.contains_key(id))
        }).map(|(&id, element)| CstAddition { id, element: element.clone() }).collect();
        Ok(CstDelta {
            package,
            path,
            previous_file: previous.map(|old| old.executable),
            file: Some(self.executable),
            annotations: Some(self.annotations),
            additions,
        })
    }
}

fn collect(
    node: &CanonicalCstSnapshotNode,
    elements: &mut BTreeMap<Identity, StructuralElement>,
    annotations: &mut Vec<Identity>,
) -> io::Result<Identity> {
    let mut children = Vec::new();
    for child in &node.children {
        match child {
            CanonicalCstSnapshotElement::Node(n) if n.kind == SyntaxKind::TypedComment =>
                annotation(elements, annotations, &n.text)?,
            CanonicalCstSnapshotElement::Token { kind: SyntaxKind::TypedComment, text } =>
                annotation(elements, annotations, text)?,
            CanonicalCstSnapshotElement::Node(n) =>
                children.push(collect(n, elements, annotations)?),
            CanonicalCstSnapshotElement::Token { kind, text } =>
                children.push(insert(elements, StructuralElement::Token { kind: *kind, text: text.clone() })?),
        }
    }
    insert(elements, StructuralElement::Node { kind: node.kind, children })
}

fn annotation(
    elements: &mut BTreeMap<Identity, StructuralElement>,
    annotations: &mut Vec<Identity>,
    text: &str,
) -> io::Result<()> {
    let ordinal = u32::try_from(annotations.len()).map_err(io::Error::other)?;
    let id = insert(elements, StructuralElement::Annotation { ordinal, payload: text.to_owned() })?;
    annotations.push(id);
    Ok(())
}

fn insert(store: &mut BTreeMap<Identity, StructuralElement>, element: StructuralElement) -> io::Result<Identity> {
    let id = identity(&element).map_err(io::Error::other)?;
    if let Some(prior) = store.insert(id, element.clone()) {
        if prior != element { return Err(invalid("CST element identity collision")); }
    }
    Ok(id)
}

fn invalid(message: &'static str) -> io::Error { io::Error::new(io::ErrorKind::InvalidData, message) }

fn portable_path(path: &str) -> io::Result<()> {
    if path.split('/').any(|p| p.is_empty() || p == "." || p == ".." || p.contains(['\\', '\0', ':'])) {
        return Err(invalid("source path is not project relative"));
    }
    Ok(())
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Role { FileRoot, SourceChild, AnnotationRoot, Annotation }

/// Validate structural delta closure against a capability-scoped base resolver.
/// The resolver must return only already-validated elements reachable from the
/// authorized base snapshot. Do not offer arbitrary global queries here.
pub fn validated_additions(
    delta: &CstDelta,
    exact_prior: Option<Identity>,
    mut base: impl FnMut(Identity) -> io::Result<Option<StructuralElement>>,
) -> io::Result<Vec<CstAddition>> {
    portable_path(&delta.path)?;
    if delta.previous_file != exact_prior { return Err(invalid("source delta prior root mismatch")); }
    let roots = match (delta.file, delta.annotations) {
        (Some(file), Some(annotations)) => vec![(file, Role::FileRoot), (annotations, Role::AnnotationRoot)],
        (None, None) if delta.additions.is_empty() && exact_prior.is_some() => return Ok(Vec::new()),
        _ => return Err(invalid("incomplete source delta")),
    };
    let mut additions = BTreeMap::new();
    for addition in &delta.additions {
        if identity(&addition.element).map_err(io::Error::other)? != addition.id {
            return Err(invalid("source element hash mismatch"));
        }
        if additions.insert(addition.id, &addition.element).is_some() {
            return Err(invalid("duplicate delta element"));
        }
    }
    let (mut seen, mut used) = (BTreeSet::new(), BTreeSet::new());
    let mut pending = roots;
    while let Some((id, role)) = pending.pop() {
        if !seen.insert((id, role)) { continue; }
        let external;
        let (element, is_new) = if let Some(&element) = additions.get(&id) {
            used.insert(id);
            (element, true)
        } else {
            external = base(id)?.ok_or_else(|| invalid("CST delta has an unavailable edge"))?;
            (&external, false)
        };
        match (role, element) {
            (Role::FileRoot, StructuralElement::Node { kind: SyntaxKind::Root, children }) |
            (Role::SourceChild, StructuralElement::Node { children, .. }) => {
                if is_new { pending.extend(children.iter().map(|&child| (child, Role::SourceChild))); }
            }
            (Role::SourceChild, StructuralElement::Token { kind, .. }) if *kind != SyntaxKind::TypedComment => {}
            (Role::AnnotationRoot, StructuralElement::AnnotationRoot { entries }) => {
                if is_new { pending.extend(entries.iter().map(|&entry| (entry, Role::Annotation))); }
            }
            (Role::Annotation, StructuralElement::Annotation { .. }) => {}
            _ => return Err(invalid("CST/annotation node crosses schema plane")),
        }
    }
    if used.len() != additions.len() { return Err(invalid("unreachable element in delta")); }
    Ok(delta.additions.clone())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn annotation_only_edit_keeps_executable_root_and_only_sends_annotation_nodes() {
        let make = |s: &str| CanonicalCstSnapshotNode {
            kind: SyntaxKind::Root,
            text: String::new(),
            children: vec![
                CanonicalCstSnapshotElement::Token { kind: SyntaxKind::Identifier, text: "answer".into() },
                CanonicalCstSnapshotElement::Token { kind: SyntaxKind::TypedComment, text: s.into() },
            ],
        };
        let before = FileStructure::from_lowered(&make("REPLAY before")).unwrap();
        let after = FileStructure::from_lowered(&make("REPLAY after")).unwrap();
        assert_eq!(before.executable, after.executable);
        assert_ne!(before.annotations, after.annotations);
        let delta = after.delta(Identity([0; 32]), "src/main.wosy".into(), Some(&before)).unwrap();
        assert_eq!(delta.additions.len(), 2);
        assert_eq!(validated_additions(&delta, Some(before.executable),
            |id| Ok(before.elements.get(&id).cloned())).unwrap().len(), 2);
    }
}
