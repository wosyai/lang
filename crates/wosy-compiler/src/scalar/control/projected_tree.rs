// The ordered shape is compile-time evidence, not a shadow heap. Its
// slots accompany the observable moved root with exactly the previous
// real base and extent for each authored descendant.
use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::{IndexedOwnerRow, ScalarStructFieldId, ScalarType};
use super::super::{CfgPointId, ReferenceBindingId, ReferenceBindingKind};
use super::projected_extents::IndexedChildPresence;

type Children<'a> = BTreeMap<&'a ScalarStructFieldId, BTreeMap<&'a IndexedOwnerRow, IndexedChildPresence>>;
type Nested<'a> = BTreeMap<(&'a IndexedOwnerRow, &'a ScalarStructFieldId), &'a ReferenceBindingId>;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct IndexedTreeNode {
    pub(crate) parent: Option<usize>,
    pub(crate) row: IndexedOwnerRow,
    pub(crate) field: ScalarStructFieldId,
    pub(crate) element: ScalarType,
    pub(crate) presence: IndexedChildPresence,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct IndexedTreeShape {
    pub(crate) root_element: ScalarType,
    pub(crate) nodes: Vec<IndexedTreeNode>,
    pub(crate) formal_rows: BTreeMap<ReferenceBindingId, usize>,
}

impl IndexedTreeShape {
    pub(crate) fn join_handoff_presence(&mut self, alternative: &Self) -> Option<()> {
        if self.root_element != alternative.root_element || self.formal_rows != alternative.formal_rows
            || self.nodes.len() != alternative.nodes.len()
        { return None; }
        for (current, other) in self.nodes.iter_mut().zip(&alternative.nodes) {
            if current.parent != other.parent || current.row != other.row || current.field != other.field
                || current.element != other.element
            { return None; }
            if current.presence != other.presence { current.presence = IndexedChildPresence::Conditional; }
        }
        Some(())
    }

    pub(crate) fn has_conditional_children(&self) -> bool {
        self.nodes.iter().any(|node| node.presence == IndexedChildPresence::Conditional)
    }
}

#[derive(Clone, Debug)]
pub(crate) struct IndexedTreeAbiProjection {
    pub(crate) conditional: bool,
    // Canonical sidecar position to exact source position (root is zero).
    pub(crate) slots: Vec<Option<usize>>,
}

#[derive(Clone, Debug)]
pub(crate) struct IndexedTreeForwardAbi {
    pub(crate) input_width: usize,
    pub(crate) input_conditional: bool,
    pub(crate) output: IndexedTreeAbiProjection,
}

impl IndexedTreeForwardAbi {
    pub(crate) fn between(
        original: &IndexedTreeShape,
        input: Option<&IndexedTreeAbiProjection>,
        branch: Option<&IndexedTreeAbiProjection>,
        output: Option<&IndexedTreeAbiProjection>,
    ) -> Option<Option<Self>> {
        if input.is_none() && branch.is_none() && output.is_none() { return Some(None); }
        let width = original.nodes.len().checked_add(1)?;
        let mut source_slots = vec![None; width];
        if let Some(input) = input {
            for (slot, actual) in input.slots.iter().enumerate() {
                if let Some(actual) = actual {
                    if source_slots.get_mut(*actual)?.replace(slot).is_some() { return None; }
                }
            }
        } else {
            for (slot, actual) in source_slots.iter_mut().enumerate() { *actual = Some(slot); }
        }
        if source_slots.iter().any(Option::is_none) { return None; }
        let input_width = input.map_or(width, |abi| abi.slots.len());
        let input_conditional = input.map_or_else(|| original.has_conditional_children(), |abi| abi.conditional);
        let output_conditional = output.or(branch)
            .map_or_else(|| original.has_conditional_children(), |abi| abi.conditional);
        let output_width = output.or(branch).map_or(width, |abi| abi.slots.len());
        let lookup = |projection: Option<&IndexedTreeAbiProjection>, slot| match projection {
            Some(abi) => abi.slots.get(slot).copied(),
            None => Some(Some(slot)),
        };
        let slots = (0..output_width).map(|slot| {
            let original = match lookup(output, slot)? {
                Some(slot) => lookup(branch, slot)?,
                None => None,
            };
            match original {
                Some(slot) => source_slots.get(slot).copied(),
                None if output_conditional => Some(None),
                None => None,
            }
        }).collect::<Option<Vec<_>>>()?;
        if slots.first() != Some(&Some(0)) { return None; }
        if input_conditional == output_conditional && slots.len() == input_width
            && slots.iter().enumerate().all(|(slot, source)| *source == Some(slot))
        { return Some(None); }
        Some(Some(Self {
            input_width, input_conditional,
            output: IndexedTreeAbiProjection { conditional: output_conditional, slots },
        }))
    }
}

#[derive(Clone, Debug)]
pub(crate) struct IndexedTreeForward {
    pub(crate) result: usize,
    pub(crate) calls: BTreeSet<usize>,
    // Authored initializer -> (exact destination declaration, original call).
    pub(crate) bindings: BTreeMap<usize, (crate::ByteSpan, usize)>,
    pub(crate) branch_projections: BTreeMap<usize, IndexedTreeAbiProjection>,
    pub(crate) remaps: BTreeMap<usize, IndexedTreeForwardAbi>,
    pub(crate) shape: IndexedTreeShape,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum IndexedTreeInputOrigin {
    Call(CfgPointId),
    Formal(usize),
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum IndexedTreeInputKey {
    Call(usize),
    Formal(usize),
}

#[derive(Clone, Debug)]
pub(crate) struct IndexedTreeInput {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) origin: IndexedTreeInputOrigin,
    pub(crate) shape: IndexedTreeShape,
}

impl IndexedTreeInput {
    pub(crate) fn subtree_identity(&self, slot: usize) -> Option<ReferenceBindingId> {
        // Lane zero belongs to the authored root. Descendants remain
        // confined to the actual call result or typed incoming formal.
        let mut owner = self.owner.clone();
        let lane = slot.checked_add(1)?;
        owner.kind = match self.origin {
            IndexedTreeInputOrigin::Call(point) => ReferenceBindingKind::CallOutput { point, output: lane },
            IndexedTreeInputOrigin::Formal(formal) => ReferenceBindingKind::ProjectedTreeFormalLane { formal, lane },
        };
        Some(owner)
    }
}

pub(crate) fn unify_receipt_alternatives<'a, K: Ord>(
    shapes: impl IntoIterator<Item = (K, &'a IndexedTreeShape)>,
) -> Option<(
    IndexedTreeShape,
    BTreeMap<K, IndexedTreeAbiProjection>,
)> {
    let mut common = None::<IndexedTreeShape>;
    let mut lookup = BTreeMap::new();
    let mut members = Vec::new();
    let mut mappings = BTreeMap::new();
    for (owner, arm) in shapes {
        let result = common.get_or_insert_with(|| IndexedTreeShape {
            root_element: arm.root_element.clone(), nodes: Vec::new(), formal_rows: BTreeMap::new(),
        });
        if result.root_element != arm.root_element { return None; }
        for (identity, &formal) in &arm.formal_rows {
            if result.formal_rows.insert(identity.clone(), formal).is_some_and(|old| old != formal) {
                return None;
            }
        }
        let mut actual_to_shared = Vec::with_capacity(arm.nodes.len());
        let mut occupied = BTreeSet::new();
        for node in &arm.nodes {
            let parent = if let Some(index) = node.parent { Some(*actual_to_shared.get(index)?) } else { None };
            let index = match lookup.entry((parent, node.row.clone(), node.field.clone())) {
                std::collections::btree_map::Entry::Occupied(entry) => {
                    let index: usize = *entry.get();
                    let existing = result.nodes.get_mut(index)?;
                    if existing.element != node.element { return None; }
                    if existing.presence != node.presence { existing.presence = IndexedChildPresence::Conditional; }
                    index
                }
                std::collections::btree_map::Entry::Vacant(entry) => {
                    let index = result.nodes.len();
                    let mut indexed = node.clone();
                    indexed.parent = parent;
                    result.nodes.push(indexed);
                    members.push(0usize);
                    *entry.insert(index)
                }
            };
            if !occupied.insert(index) { return None; }
            members[index] += 1;
            actual_to_shared.push(index);
        }
        if mappings.insert(owner, actual_to_shared).is_some() { return None; }
    }
    let mut common = common?;
    for (node, count) in common.nodes.iter_mut().zip(members) {
        if count != mappings.len() { node.presence = IndexedChildPresence::Conditional; }
    }
    let conditional = common.has_conditional_children();
    let mappings = mappings.into_iter().map(|(owner, actual)| {
        let mut slots = vec![None; common.nodes.len().checked_add(1)?];
        slots[0] = Some(0);
        for (source, target) in actual.into_iter().enumerate() { slots[target + 1] = Some(source + 1); }
        Some((owner, IndexedTreeAbiProjection { conditional, slots }))
    }).collect::<Option<_>>()?;
    Some((common, mappings))
}

#[derive(Clone, Debug)]
pub(crate) struct IndexedTreeHandoffLane {
    pub(crate) receipt: IndexedTreeInputKey,
    pub(crate) owner: ReferenceBindingId,
    pub(crate) input: IndexedTreeInput,
    // A precise subset of source slots can be retired before this actual move.
    pub(crate) retired: BTreeSet<usize>,
    pub(crate) cohort_conditions: BTreeSet<usize>,
    // Canonical positions may include absent actual slots from other callers.
    pub(crate) cohort_projection: Option<IndexedTreeAbiProjection>,
}

impl IndexedTreeHandoffLane {
    pub(crate) fn forwarded_shape(&self) -> IndexedTreeShape {
        let mut shape = self.input.shape.clone();
        let mut conditioned = self.retired.union(&self.cohort_conditions).copied().collect::<BTreeSet<_>>();
        for (slot, node) in shape.nodes.iter_mut().enumerate() {
            if conditioned.contains(&slot) || node.parent.is_some_and(|parent| conditioned.contains(&parent)) {
                node.presence = IndexedChildPresence::Conditional;
                conditioned.insert(slot);
            }
        }
        shape
    }
}

#[derive(Clone, Debug)]
pub(crate) struct IndexedTreeHandoff {
    pub(crate) call: usize,
    pub(crate) point: CfgPointId,
    pub(crate) lanes: BTreeMap<usize, IndexedTreeHandoffLane>,
}

pub(super) fn exact_shape<'a>(
    root: &'a ReferenceBindingId,
    element: &ScalarType,
    children: &BTreeMap<&'a ReferenceBindingId, Children<'a>>,
    nested: &BTreeMap<&'a ReferenceBindingId, Nested<'a>>,
    formals: &HashMap<usize, ReferenceBindingId>,
    field_element: impl Fn(&ScalarStructFieldId) -> Option<ScalarType>,
) -> Option<IndexedTreeShape> {
    let mut seen = BTreeSet::new();
    let mut nodes = Vec::<IndexedTreeNode>::new();
    let mut pending = vec![(None, root)];
    while let Some((parent, owner)) = pending.pop() {
        if !seen.insert(owner) { return None; }
        let ScalarType::Struct(parent_element) = parent.map_or(element, |slot: usize| &nodes[slot].element)
            else { return None; };
        let parent_element = parent_element.clone();
        let fields = children.get(owner)?;
        if nested.get(owner).is_some_and(|descendants| descendants.keys().any(|(row, field)|
            !matches!(fields.get(field).and_then(|rows| rows.get(row)),
                Some(IndexedChildPresence::Live | IndexedChildPresence::Conditional))))
        { return None; }
        for (&field, rows) in fields {
            if parent_element != field.structure {
                return None;
            }
            let child_element = field_element(field)?;
            for (&row, &presence) in rows {
                let subtree = nested.get(owner).and_then(|edges| edges.get(&(row, field))).copied();
                if presence == IndexedChildPresence::Released {
                    if subtree.is_some() { return None; }
                    continue;
                }
                let slot = nodes.len();
                nodes.push(IndexedTreeNode {
                    parent,
                    row: row.clone(),
                    field: field.clone(),
                    element: child_element.clone(),
                    presence,
                });
                if let Some(subtree) = subtree {
                    pending.push((Some(slot), subtree));
                }
            }
        }
    }
    let stable: BTreeSet<_> = nodes.iter().filter_map(|value| match &value.row {
        IndexedOwnerRow::Stable(binding) => Some(binding),
        IndexedOwnerRow::Literal(_) => None,
    }).collect();
    let formal_rows = formals.iter().filter_map(|(&slot, binding)| stable.contains(binding)
        .then_some((binding.clone(), slot))).collect();
    Some(IndexedTreeShape { root_element: element.clone(), nodes, formal_rows })
}
