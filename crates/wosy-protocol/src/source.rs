//! Content-addressed lowered CST deltas. Parsing/lowering is the caller's
//! responsibility; here we preserve separate executable and annotation roots.

use crate::{CstAddition, CstDelta, CstReference, Identity, SourcePlane, StructuralElement};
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
        let executable = collect(root, &mut elements, &mut annotation_ids, &mut Vec::new())?;
        let annotations = insert(&mut elements, StructuralElement::AnnotationRoot { entries: annotation_ids })?;
        Ok(Self { executable, annotations, elements })
    }

    pub fn from_cached_roots(
        executable: Identity,
        annotations: Identity,
        mut get: impl FnMut(Identity) -> io::Result<Option<StructuralElement>>,
    ) -> io::Result<Self> {
        let mut elements = BTreeMap::new();
        let mut pending = vec![executable, annotations];
        while let Some(id) = pending.pop() {
            if elements.contains_key(&id) { continue; }
            let node = get(id)?.ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "local CST base element unavailable"))?;
            if identity(&node).map_err(io::Error::other)? != id {
                return Err(invalid("local CST base element hash mismatch"));
            }
            match &node {
                StructuralElement::Node { children, .. } => pending.extend(children.iter().copied()),
                StructuralElement::AnnotationRoot { entries } => pending.extend(entries.iter().copied()),
                _ => {},
            }
            elements.insert(id, node);
        }
        Ok(Self { executable, annotations, elements })
    }

    pub fn delta(
        &self,
        package: Identity,
        path: String,
        previous: Option<&Self>,
    ) -> io::Result<CstDelta> {
        portable_path(&path)?;
        let additions: Vec<_> = self.elements.iter().filter(|(id, _)| {
            !previous.is_some_and(|old| old.elements.contains_key(id))
        }).map(|(&id, element)| CstAddition { id, element: element.clone() }).collect();
        let mut reused = Vec::new();
        if let Some(old) = previous {
            let added: BTreeSet<_> = additions.iter().map(|row| row.id).collect();
            let mut boundary: BTreeSet<_> = std::iter::once(self.executable).chain([self.annotations])
                .chain(additions.iter().flat_map(|row| children(&row.element).iter().copied()))
                .filter(|id| !added.contains(id)).collect();
            let mut seen = BTreeSet::new();
            // Keep the original annotation-first, left-to-right DFS: the
            // first occurrence is the wire witness when a subtree repeats.
            for (root, plane) in [(old.annotations, SourcePlane::Annotation), (old.executable, SourcePlane::Executable)] {
                if boundary.is_empty() { break; }
                let mut path = Vec::new();
                let mut pending = vec![(root, None)];
                while let Some((id, position)) = pending.pop() {
                    if let Some((depth, slot)) = position {
                        path.truncate(depth);
                        path.push(slot);
                    }
                    if !seen.insert(id) { continue; }
                    if boundary.remove(&id) {
                        reused.push(CstReference { id, plane, path: path.clone() });
                        if boundary.is_empty() { break; }
                    }
                    let element = old.elements.get(&id).ok_or_else(|| invalid("incomplete local CST base"))?;
                    for (slot, &child) in children(element).iter().enumerate().rev() {
                        pending.push((child, Some((path.len(), u32::try_from(slot).map_err(io::Error::other)?))));
                    }
                }
            }
            if !boundary.is_empty() { return Err(invalid("required base CST path not found")); }
            reused.sort_unstable_by_key(|entry| entry.id);
        }
        Ok(CstDelta {
            package,
            path,
            previous_file: previous.map(|old| old.executable),
            file: Some(self.executable),
            annotations: Some(self.annotations),
            additions,
            reused,
        })
    }
}

fn collect(
    node: &CanonicalCstSnapshotNode,
    elements: &mut BTreeMap<Identity, StructuralElement>,
    annotations: &mut Vec<Identity>,
    path: &mut Vec<u32>,
) -> io::Result<Identity> {
    if node.kind == SyntaxKind::Error {
        return Err(invalid("invalid CST cannot enter the executable graph"));
    }
    let mut children = Vec::new();
    for child in &node.children {
        path.push(u32::try_from(children.len()).map_err(io::Error::other)?);
        match child {
            CanonicalCstSnapshotElement::Node(n) if n.kind == SyntaxKind::TypedComment =>
                annotation(elements, annotations, path, &n.text)?,
            CanonicalCstSnapshotElement::Token { kind: SyntaxKind::TypedComment, text } =>
                annotation(elements, annotations, path, text)?,
            CanonicalCstSnapshotElement::Node(n) =>
                children.push(collect(n, elements, annotations, path)?),
            CanonicalCstSnapshotElement::Token { kind, text } =>
                children.push(insert(elements, StructuralElement::Token { kind: *kind, text: text.clone() })?),
        }
        path.pop();
    }
    insert(elements, StructuralElement::Node { kind: node.kind, children })
}

fn annotation(
    elements: &mut BTreeMap<Identity, StructuralElement>,
    annotations: &mut Vec<Identity>,
    path: &[u32],
    text: &str,
) -> io::Result<()> {
    let ordinal = u32::try_from(annotations.len()).map_err(io::Error::other)?;
    let id = insert(elements, StructuralElement::Annotation { ordinal, path: path.to_vec(), payload: text.to_owned() })?;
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

fn children(element: &StructuralElement) -> &[Identity] {
    match element {
        StructuralElement::Node { children, .. } => children,
        StructuralElement::AnnotationRoot { entries } => entries,
        _ => &[],
    }
}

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
        (None, None) if delta.additions.is_empty() && delta.reused.is_empty() && exact_prior.is_some() => return Ok(Vec::new()),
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
    let references: BTreeSet<_> = delta.reused.iter().map(|row| row.id).collect();
    if references.len() != delta.reused.len()
        || references.iter().any(|id| additions.contains_key(id))
        || (exact_prior.is_none() && !references.is_empty())
    {
        return Err(invalid("duplicate, conflicting, or unrooted base CST reference"));
    }
    let mut used_prior = BTreeSet::new();
    let (mut seen, mut used) = (BTreeSet::new(), BTreeSet::new());
    let mut pending = roots;
    while let Some((id, role)) = pending.pop() {
        if !seen.insert((id, role)) { continue; }
        let external;
        let (element, is_new) = if let Some(&element) = additions.get(&id) {
            used.insert(id);
            (element, true)
        } else {
            if !references.contains(&id) { return Err(invalid("CST edge lacks its old file position")); }
            used_prior.insert(id);
            external = base(id)?.ok_or_else(|| invalid("CST delta has an unavailable edge"))?;
            (&external, false)
        };
        match (role, element) {
            (Role::FileRoot, StructuralElement::Node { kind: SyntaxKind::Root, children }) => {
                if is_new { pending.extend(children.iter().map(|&child| (child, Role::SourceChild))); }
            }
            (Role::SourceChild, StructuralElement::Node { kind: _, children })
                if !matches!(element, StructuralElement::Node { kind: SyntaxKind::TypedComment | SyntaxKind::Error, .. }) => {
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
    if used_prior != references { return Err(invalid("unreachable old file position in CST delta")); }
    if used.len() != additions.len() { return Err(invalid("unreachable element in delta")); }
    Ok(delta.additions.clone())
}

/// Reconstitute the selected canonical CST without parsing source bytes.
pub fn restore_lowered(
    executable: Identity,
    annotations: Option<Identity>,
    mut resolve: impl FnMut(Identity) -> Option<StructuralElement>,
) -> io::Result<CanonicalCstSnapshotNode> {
    let mut placements: BTreeMap<Vec<u32>, Vec<String>> = BTreeMap::new();
    if let Some(root) = annotations {
        let Some(StructuralElement::AnnotationRoot { entries }) = resolve(root) else {
            return Err(invalid("annotation root unavailable"));
        };
        for (expect, entry) in entries.into_iter().enumerate() {
            let Some(StructuralElement::Annotation { ordinal, path, payload }) = resolve(entry) else {
                return Err(invalid("annotation unavailable"));
            };
            if ordinal as usize != expect || path.is_empty() {
                return Err(invalid("annotation ordinal or position is invalid"));
            }
            placements.entry(path).or_default().push(payload);
        }
    }
    let Some(StructuralElement::Node { kind, children }) = resolve(executable) else {
        return Err(invalid("structured CST node missing"));
    };
    let root = restore_node(kind, children, &mut Vec::new(), &mut placements, &mut resolve)?;
    if root.kind != SyntaxKind::Root || !placements.is_empty() {
        return Err(invalid("source or annotation root could not be reconstructed"));
    }
    Ok(root)
}

fn restore_node(
    kind: SyntaxKind,
    children: Vec<Identity>,
    path: &mut Vec<u32>,
    annotations: &mut BTreeMap<Vec<u32>, Vec<String>>,
    resolve: &mut impl FnMut(Identity) -> Option<StructuralElement>,
) -> io::Result<CanonicalCstSnapshotNode> {
    let count = children.len();
    let mut result = Vec::new();
    for (slot, child) in children.into_iter().map(Some).chain(std::iter::once(None)).enumerate() {
        path.push(u32::try_from(slot).map_err(io::Error::other)?);
        if let Some(comments) = annotations.remove(path) {
            result.extend(comments.into_iter().map(|text|
                CanonicalCstSnapshotElement::Token { kind: SyntaxKind::TypedComment, text }));
        }
        if let Some(child) = child {
            let row = match resolve(child) {
                Some(StructuralElement::Token { kind, text }) => CanonicalCstSnapshotElement::Token { kind, text },
                Some(StructuralElement::Node { kind, children }) =>
                    CanonicalCstSnapshotElement::Node(restore_node(kind, children, path, annotations, resolve)?),
                _ => return Err(invalid("CST child unavailable")),
            };
            result.push(row);
        } else {
            debug_assert_eq!(slot, count);
        }
        path.pop();
    }
    // Rowan reconstructs node text from token content.
    Ok(CanonicalCstSnapshotNode { kind, text: String::new(), children: result })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn restoring_nested_cst_resolves_each_executable_node_occurrence_once() {
        let text = "%%start\n#WHY: café\ni32() first = fn { 7 };\ni32() second = fn { 7 };\n%%end\n";
        let source = wosy_syntax::SourceIdentity::new("project".into(), "main".into(), "test.w".into(), String::new());
        let parsed = wosy_syntax::parse(source.clone(), text.to_owned(), &["WHY".into()]);
        assert!(parsed.errors.is_empty());
        let original = parsed.canonical_cst().snapshot();
        fn executable_nodes(node: &CanonicalCstSnapshotNode) -> usize {
            if node.kind == SyntaxKind::TypedComment { return 0; }
            1 + node.children.iter().map(|child| match child {
                CanonicalCstSnapshotElement::Node(node) => executable_nodes(node),
                CanonicalCstSnapshotElement::Token { .. } => 0,
            }).sum::<usize>()
        }
        let expected = executable_nodes(&original.root);
        assert!(expected > 1);
        let file = FileStructure::from_lowered(&original.root).unwrap();
        let mut node_reads = 0;
        let root = restore_lowered(file.executable, Some(file.annotations), |id| {
            let row = file.elements.get(&id)?;
            if matches!(row, StructuralElement::Node { .. }) { node_reads += 1; }
            Some(row.clone())
        }).unwrap();
        let restored = wosy_syntax::CanonicalCstRoot::from_snapshot(wosy_syntax::CanonicalCstSnapshot { source, root });
        assert_eq!(restored.root.text().to_string(), text);
        assert_eq!(node_reads, expected);
    }

    #[test]
    fn delta_witnesses_use_the_first_old_position_for_shared_syntax_after_sibling_edits() {
        let old_text = "%%start\n#WHY: old\ni32() first = fn { 7 };\n#WHY: stable\ni32() second = fn { 7 };\n%%end\n";
        let new_text = old_text.replace("first", "left").replace("second", "right").replace("WHY: old", "WHY: new");
        let parse = |text: &str| {
            let source = wosy_syntax::SourceIdentity::new("project".into(), "main".into(), "src/test.w".into(), String::new());
            let parsed = wosy_syntax::parse(source, text.to_owned(), &["WHY".into()]);
            assert!(parsed.errors.is_empty());
            FileStructure::from_lowered(&parsed.canonical_cst().snapshot().root).unwrap()
        };
        let old = parse(old_text);
        let new = parse(&new_text);
        let delta = new.delta(Identity([7; 32]), "src/test.w".into(), Some(&old)).unwrap();
        // Independent oracle for this small source: enumerate every old
        // occurrence, including repeated subtrees, in lexical child order.
        type Positions = BTreeMap<Identity, Vec<(SourcePlane, Vec<u32>)>>;
        fn collect_positions(old: &FileStructure, id: Identity, plane: SourcePlane,
            path: &mut Vec<u32>, index: &mut Positions) {
            index.entry(id).or_default().push((plane, path.clone()));
            for (slot, &child) in children(&old.elements[&id]).iter().enumerate() {
                path.push(slot.try_into().unwrap());
                collect_positions(old, child, plane, path, index);
                path.pop();
            }
        }
        let mut positions = Positions::new();
        collect_positions(&old, old.annotations, SourcePlane::Annotation, &mut Vec::new(), &mut positions);
        collect_positions(&old, old.executable, SourcePlane::Executable, &mut Vec::new(), &mut positions);
        assert!(delta.reused.iter().any(|r| r.plane == SourcePlane::Annotation && !r.path.is_empty()));
        assert!(delta.reused.iter().any(|r| r.plane == SourcePlane::Executable && positions[&r.id].len() > 1));
        assert!(delta.reused.windows(2).all(|pair| pair[0].id < pair[1].id));
        for reference in &delta.reused {
            let (plane, path) = &positions[&reference.id][0];
            assert_eq!((&reference.plane, &reference.path), (plane, path));
        }
        assert_eq!(validated_additions(&delta, Some(old.executable),
            |id| Ok(old.elements.get(&id).cloned())).unwrap(), delta.additions);
    }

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
        assert_eq!(delta.reused, vec![CstReference {
            id: before.executable, plane: SourcePlane::Executable, path: vec![],
        }]);
        assert_eq!(validated_additions(&delta, Some(before.executable),
            |id| Ok(before.elements.get(&id).cloned())).unwrap().len(), 2);
        let restored = restore_lowered(after.executable, Some(after.annotations),
            |id| after.elements.get(&id).cloned()).unwrap();
        assert_eq!(restored, make("REPLAY after"));
    }
}
