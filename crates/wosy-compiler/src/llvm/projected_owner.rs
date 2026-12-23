//! Private paired geometric storage for closed projected-owner lowering.
//! No lexical pointer/extent tables are consulted to mint a new pair.
use super::*;
use crate::scalar::control::{EmittableIndexedOwnerBorrow, IndexedChildKey, IndexedChildPresence, IndexedOwnerRow};
use inkwell::values::{BasicValue, IntValue, StructValue};

#[derive(Clone)]
pub(super) struct ProjectedArrayPair<'ctx> {
    backing: PointerValue<'ctx>,
    extent: IntValue<'ctx>,
    domain: memory::SignedRuntimeAddressDomain,
    element: ScalarType,
}

pub(super) struct IndexedTreeRecord<'ctx> {
    pub(super) pair: ProjectedArrayPair<'ctx>,
    pub(super) live: IntValue<'ctx>,
}

impl<'ctx> ProjectedArrayPair<'ctx> {
    // The backing and count come from the same successfully lowered
    // construction. The domain authenticates the existing target offset path.
    pub(super) fn from_construction(
        construction: &ownership::RuntimeArrayConstruction<'ctx>,
        layout: ScalarTargetLayout,
        element: &ScalarType,
    ) -> Result<Self, String> {
        let domain = construction.signed
            .filter(|domain| domain.matches_consumer(layout, element))
            .ok_or("projected array lacks its construction address domain")?;
        Ok(Self { backing: construction.backing, extent: construction.length, domain, element: element.clone() })
    }

    pub(super) fn from_closed_call(
        state: &EmitState<'ctx, '_>, element: &ScalarType, backing: PointerValue<'ctx>, extent: IntValue<'ctx>,
    ) -> Result<Self, String> {
        if let ScalarType::Struct(id) = element {
            let row = state.layouts.aggregate(id).ok_or("received indexed tree lost its registered row")?;
            if row.target != state.target_layout || row.layout.is_none() {
                return Err("received indexed tree changed its nominal row layout".into());
            }
        }
        let domain = memory::SignedRuntimeAddressDomain::for_construction(state.target_layout, element)?;
        if !domain.matches_consumer(state.target_layout, element) {
            return Err("received indexed tree lost its exact address domain".into());
        }
        Ok(Self { backing, extent, domain, element: element.clone() })
    }

    pub(super) fn backing(&self) -> PointerValue<'ctx> {
        self.backing
    }

    pub(super) fn extent(&self) -> IntValue<'ctx> {
        self.extent
    }

    pub(super) fn matches(&self, layout: ScalarTargetLayout, element: &ScalarType) -> bool {
        self.element == *element && self.domain.matches_consumer(layout, element)
    }
}

#[derive(Clone)]
pub(super) struct ProjectedPairSlot<'ctx> {
    pair: PointerValue<'ctx>,
    domain: memory::SignedRuntimeAddressDomain,
    target: ScalarTargetLayout,
    element: ScalarType,
}

impl<'ctx> ProjectedPairSlot<'ctx> {
    fn tuple_type(context: &'ctx Context) -> inkwell::types::StructType<'ctx> {
        context.struct_type(&[
            context.ptr_type(AddressSpace::default()).into(),
            context.i64_type().into(),
        ], false)
    }

    pub(super) fn reserve(
        context: &'ctx Context,
        state: &EmitState<'ctx, '_>,
        layout: ScalarTargetLayout,
        element: &ScalarType,
    ) -> Result<Self, String> {
        if let ScalarType::Struct(id) = element {
            memory::private_runtime_row_geometry(state, id)?;
        }
        let domain = memory::SignedRuntimeAddressDomain::for_construction(layout, element)?;
        if !domain.matches_consumer(layout, element) {
            return Err("unsupported projected runtime-array element domain".into());
        }
        let pair = entry_alloca(state, Self::tuple_type(context).into(), "projected_array_pair")?;
        Ok(Self { pair, domain, target: layout, element: element.clone() })
    }

    // A single descriptor write on each authenticated incoming predecessor;
    // never publish pointer and length in independently selected slots.
    pub(super) fn publish(
        &self,
        context: &'ctx Context,
        state: &EmitState<'ctx, '_>,
        pair: ProjectedArrayPair<'ctx>,
    ) -> Result<(), String> {
        if !pair.matches(self.target, &self.element) {
            return Err("projected array pair differs from its reserved domain".into());
        }
        let tuple = Self::tuple_type(context).get_undef();
        let tuple = state.builder.build_insert_value(tuple, pair.backing, 0, "projected_array_backing")
            .map_err(builder_error)?.into_struct_value();
        let tuple = state.builder.build_insert_value(tuple, pair.extent, 1, "projected_array_extent")
            .map_err(builder_error)?.into_struct_value();
        state.builder.build_store(self.pair, tuple).map_err(builder_error)?;
        Ok(())
    }

    // Call only after the closed owner route has established the slot is
    // initialized on every incoming path. This is not a bounds authorization.
    pub(super) fn current(
        &self,
        context: &'ctx Context,
        state: &EmitState<'ctx, '_>,
    ) -> Result<ProjectedArrayPair<'ctx>, String> {
        let tuple = state.builder.build_load(Self::tuple_type(context), self.pair, "projected_array_pair")
            .map_err(builder_error)?.into_struct_value();
        self.unpack(state, tuple)
    }

    fn unpack(
        &self, state: &EmitState<'ctx, '_>, tuple: StructValue<'ctx>,
    ) -> Result<ProjectedArrayPair<'ctx>, String> {
        let backing = state.builder.build_extract_value(tuple, 0, "projected_array_backing")
            .map_err(builder_error)?.into_pointer_value();
        let extent = state.builder.build_extract_value(tuple, 1, "projected_array_extent")
            .map_err(builder_error)?.into_int_value();
        Ok(ProjectedArrayPair { backing, extent, domain: self.domain, element: self.element.clone() })
    }
}

use crate::scalar::control::{ClosedProjectedOwner, EmittableProjectedBinding, EmittableProjectedBindingEvent};
use crate::scalar::{ReferenceBindingId, ScalarStructFieldId};
use crate::scalar::control::projected_tree::IndexedTreeInputKey;

#[derive(Clone)]
struct NamedPair<'ctx> {
    name: String,
    pair: ProjectedArrayPair<'ctx>,
}

// Runtime-array fields are erased in the ordinary nominal layout. For
// an exact nonescaping indexed owner, keep the child pair separately,
// keyed by containing allocation identity rather than by nominal type.
#[derive(Clone)]
enum IndexedChildStorage<'ctx> {
    Dominating(ProjectedArrayPair<'ctx>),
    Selected(ProjectedPairSlot<'ctx>),
}

#[derive(Clone)]
struct IndexedChild<'ctx> {
    subtree: Option<ReferenceBindingId>,
    storage: IndexedChildStorage<'ctx>,
    flag: Option<PointerValue<'ctx>>,
}

impl<'ctx> IndexedChild<'ctx> {
    fn current(&self, context: &'ctx Context, state: &EmitState<'ctx, '_>) -> Result<ProjectedArrayPair<'ctx>, String> {
        match &self.storage {
            IndexedChildStorage::Dominating(pair) => Ok(pair.clone()),
            IndexedChildStorage::Selected(slot) => slot.current(context, state),
        }
    }

    fn matches(&self, layout: ScalarTargetLayout, element: &ScalarType) -> bool {
        match &self.storage {
            IndexedChildStorage::Dominating(pair) => pair.matches(layout, element),
            IndexedChildStorage::Selected(slot) => slot.target == layout && &slot.element == element
                && slot.domain.matches_consumer(layout, element),
        }
    }

    fn same_receipt(&self, other: &Self) -> bool {
        self.subtree == other.subtree && self.same_pair(other)
    }

    fn same_pair(&self, other: &Self) -> bool {
        self.flag == other.flag && match (&self.storage, &other.storage) {
            (IndexedChildStorage::Dominating(left), IndexedChildStorage::Dominating(right)) =>
                left.backing == right.backing && left.extent == right.extent,
            (IndexedChildStorage::Selected(left), IndexedChildStorage::Selected(right)) => left.pair == right.pair,
            _ => false,
        }
    }
}
// Storage identity is per emitted function. A reservation does not grant
// ownership and is not rolled back when compiling an alternate predecessor.
#[derive(Clone)]
struct BranchChildSlot<'ctx> {
    slot: ProjectedPairSlot<'ctx>,
    flag: Option<PointerValue<'ctx>>,
}

impl<'ctx> BranchChildSlot<'ctx> {
    // An opt-in representation for a key with a proven uninitialized
    // predecessor. Canonical empty stores dominate both branches, so even
    // probing the descriptor for cleanup never loads undefined LLVM data.
    fn initialize_empty(
        &self, context: &'ctx Context, state: &EmitState<'ctx, '_>,
    ) -> Result<(), String> {
        let flag = self.flag.ok_or("possibly live indexed child lacks a flag")?;
        let allocation = self.slot.pair.as_instruction_value()
            .ok_or("indexed child slot lacks its entry allocation")?;
        let builder = context.create_builder();
        if let Some(next) = allocation.get_next_instruction() {
            builder.position_before(&next);
        } else {
            let entry = state.builder.get_insert_block().and_then(|block| block.get_parent())
                .and_then(|function| function.get_first_basic_block()).ok_or("missing indexed child entry")?;
            builder.position_at_end(entry);
        }
        builder.build_store(self.slot.pair, ProjectedPairSlot::tuple_type(context).const_zero()).map_err(builder_error)?;
        builder.build_store(flag, context.bool_type().const_zero()).map_err(builder_error)?;
        Ok(())
    }
}

type IndexedChildOwners<'ctx> =
    BTreeMap<ReferenceBindingId, BTreeMap<(IndexedOwnerRow, ScalarStructFieldId), IndexedChild<'ctx>>>;

fn indexed_root<'a>(plan: &'a ClosedProjectedOwner, owner: &'a ReferenceBindingId) -> &'a ReferenceBindingId {
    plan.indexed_move_roots.get(owner).unwrap_or(owner)
}

fn indexed_inventory_root<'a>(plan: &'a ClosedProjectedOwner, owner: &'a ReferenceBindingId) -> &'a ReferenceBindingId {
    let actual = indexed_root(plan, owner);
    plan.subtree_choices.get(actual).unwrap_or(actual)
}

#[derive(Clone)]
struct SelectedRecordField {
    from: ReferenceBindingId,
    complement: Option<ReferenceBindingId>,
    conditional_cleanup: bool,
    cleanup_block: Option<usize>,
    destination: ReferenceBindingId,
    field: ScalarStructFieldId,
    element: ScalarType,
}

pub(super) struct ProjectedOwnerEmitter<'ctx> {
    plan: ClosedProjectedOwner,
    branch_child_slots: BTreeMap<IndexedChildKey, BranchChildSlot<'ctx>>,
    live_roots: BTreeMap<ReferenceBindingId, PointerValue<'ctx>>,
    literal_members: BTreeMap<usize, (ScalarStructFieldId, ReferenceBindingId)>,
    generated: BTreeMap<ReferenceBindingId, NamedPair<'ctx>>,
    fixed_arrays: BTreeMap<ReferenceBindingId, Vec<ProjectedArrayPair<'ctx>>>,
    children: IndexedChildOwners<'ctx>,
    vacant: BTreeSet<(ReferenceBindingId, ScalarStructFieldId)>,
    fields: BTreeMap<(ReferenceBindingId, ScalarStructFieldId), ProjectedPairSlot<'ctx>>,
    bindings: BTreeSet<(usize, usize, usize)>,
    indexed_releases: BTreeSet<usize>,
    indexed_root_releases: BTreeSet<usize>,
    indexed_accesses: BTreeSet<usize>,
    indexed_borrows: BTreeSet<usize>,
    indexed_installs: BTreeSet<usize>,
    replacements: BTreeSet<usize>,
    root_replacements: BTreeSet<usize>,
    accesses: BTreeSet<usize>,
    borrows: BTreeSet<usize>,
    indexed_return_base: Option<PointerValue<'ctx>>,
    indexed_return_arms: BTreeSet<usize>,
    indexed_null_arms: BTreeSet<usize>,
    pending_trees: BTreeMap<usize, Vec<IndexedTreeRecord<'ctx>>>,
    received_trees: BTreeSet<usize>,
    record_calls: BTreeMap<usize, BTreeSet<ScalarStructFieldId>>,
    pending_records: BTreeMap<usize, (PointerValue<'ctx>, PointerValue<'ctx>)>,
    received_records: BTreeSet<usize>,
    record_return_arms: BTreeSet<usize>,
    selected_record_arms: BTreeMap<usize, Vec<SelectedRecordField>>,
    used_selected_record_arms: BTreeSet<usize>,
    selected_record_slots: BTreeMap<(ReferenceBindingId, ScalarStructFieldId), ProjectedPairSlot<'ctx>>,
    selected_cleanup_slots: BTreeMap<(Option<usize>, Option<ReferenceBindingId>, ScalarStructFieldId), (ProjectedPairSlot<'ctx>, Option<PointerValue<'ctx>>)>,
    tree_formals: BTreeSet<usize>,
    handoff_sidecars: BTreeMap<IndexedTreeInputKey, PointerValue<'ctx>>,
    handed_off_trees: BTreeSet<usize>,
    released: bool,
    returned: bool,
}

impl<'ctx> ProjectedOwnerEmitter<'ctx> {
    pub(super) fn new(plan: ClosedProjectedOwner) -> Self {
        let mut literal_members = BTreeMap::new();
        for event in plan.bindings.values().flatten() {
            match &event.kind {
                EmittableProjectedBinding::Literal { field, source, rhs } => {
                    literal_members.insert(*rhs, (field.clone(), source.clone()));
                }
                EmittableProjectedBinding::FixedArray { members } => {
                    literal_members.extend(members.iter().map(|member|
                        (member.rhs, (member.field.clone(), member.source.clone()))));
                }
                _ => {}
            }
        }
        let mut record_calls: BTreeMap<_, BTreeSet<_>> = plan.received_record_fields.values()
            .map(|(_, call, fields)| (*call, fields.keys().cloned().collect())).collect();
        record_calls.extend(plan.formal_record_calls.iter().filter(|(_, formal)| formal.tail)
            .map(|(&call, formal)| (call, formal.stamp.lanes.keys().cloned().collect())));
        let mut selected_record_arms: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for event in plan.bindings.values().flatten() {
            if let EmittableProjectedBinding::SelectRecord { field, arms, cleanup_block } = &event.kind {
                let conditional_cleanup = arms[0].2 != arms[1].2;
                for (i, (source, ordinal, _)) in arms.iter().enumerate() {
                    selected_record_arms.entry(*ordinal).or_default().push(SelectedRecordField {
                        from: source.clone(), complement: (!arms[1 - i].2).then(|| arms[1 - i].0.clone()),
                        conditional_cleanup, cleanup_block: *cleanup_block,
                        destination: event.owner.clone(), field: field.clone(), element: event.element.clone(),
                    });
                }
            }
        }
        Self { plan, branch_child_slots: BTreeMap::new(), live_roots: BTreeMap::new(), literal_members, generated: BTreeMap::new(), children: BTreeMap::new(), vacant: BTreeSet::new(), fields: BTreeMap::new(), bindings: BTreeSet::new(),
            fixed_arrays: BTreeMap::new(),
            indexed_releases: BTreeSet::new(), indexed_root_releases: BTreeSet::new(), indexed_accesses: BTreeSet::new(), indexed_borrows: BTreeSet::new(), indexed_installs: BTreeSet::new(), replacements: BTreeSet::new(), accesses: BTreeSet::new(), borrows: BTreeSet::new(), indexed_return_base: None, indexed_return_arms: BTreeSet::new(), indexed_null_arms: BTreeSet::new(),
            root_replacements: BTreeSet::new(), pending_trees: BTreeMap::new(), received_trees: BTreeSet::new(), tree_formals: BTreeSet::new(),
            record_calls, pending_records: BTreeMap::new(), received_records: BTreeSet::new(), record_return_arms: BTreeSet::new(),
            selected_record_arms, used_selected_record_arms: BTreeSet::new(), selected_record_slots: BTreeMap::new(), selected_cleanup_slots: BTreeMap::new(),
            handoff_sidecars: BTreeMap::new(), handed_off_trees: BTreeSet::new(), released: false, returned: false }
    }

    pub(super) fn indexed_result(&self, at: usize) -> Option<&crate::scalar::control::EmittableIndexedCheckedResult> {
        self.plan.checked_indexed_alternatives.as_ref().and_then(|choice| choice.at_place(at))
            .or_else(|| self.plan.returning.as_ref()?.indexed.as_ref().filter(|result| result.element_place == at))
    }

    pub(super) fn finish(self) -> Result<(), String> {
        if !self.released || self.returned != (self.plan.returning.is_some() || self.plan.returning_record.is_some() || self.plan.returning_tree.is_some() || self.plan.checked_indexed_alternatives.is_some())
            || !self.pending_records.is_empty() || self.received_records.len() != self.record_calls.len()
            || !self.selected_record_slots.is_empty() || !self.selected_cleanup_slots.is_empty()
            || self.used_selected_record_arms.len() != self.selected_record_arms.len()
            || !self.pending_trees.is_empty() || self.received_trees.len() != self.plan.received_trees.len() || !self.generated.is_empty() || !self.fixed_arrays.is_empty() || !self.fields.is_empty() || !self.vacant.is_empty()
            || self.tree_formals.len() != self.plan.formal_trees.len()
            || !self.handed_off_trees.iter().eq(self.plan.tree_handoffs.keys()) || !self.handoff_sidecars.is_empty()
            || self.bindings.len() != self.plan.bindings.len()
            || !self.children.is_empty() || !self.live_roots.is_empty() || self.indexed_return_base.is_some()
            || self.branch_child_slots.len() != self.plan.branch_children.len()
            || self.indexed_installs.len() != self.plan.indexed_installs.len()
            || self.indexed_releases.len() != self.plan.indexed_releases.len()
            || self.indexed_root_releases.len() != self.plan.indexed_root_releases.len()
            || self.indexed_accesses.len() != self.plan.indexed_accesses.len()
            || self.indexed_borrows.len() != self.plan.indexed_borrows.len()
            || self.replacements.len() != self.plan.replacements.len()
            || self.root_replacements.len() != self.plan.root_replacements.len()
            || self.accesses.len() != self.plan.accesses.len() || self.borrows.len() != self.plan.borrows.len()
        {
            return Err("incomplete closed projected owner lowering".into());
        }
        Ok(())
    }
}

// This state represents one emitted predecessor, not the whole compile
// traversal. Authored occurrence census intentionally stays outside it.
pub(super) struct BranchOwners<'ctx> {
    handoff_sidecars: BTreeMap<IndexedTreeInputKey, PointerValue<'ctx>>,
    generated: BTreeMap<ReferenceBindingId, NamedPair<'ctx>>,
    children: IndexedChildOwners<'ctx>,
    vacant: BTreeSet<(ReferenceBindingId, ScalarStructFieldId)>,
    fields: BTreeMap<(ReferenceBindingId, ScalarStructFieldId), ProjectedPairSlot<'ctx>>,
}

pub(super) fn branch_owners<'ctx>(state: &EmitState<'ctx, '_>) -> Option<BranchOwners<'ctx>> {
    let frame = state.projected_owner.as_ref()?;
    Some(BranchOwners { handoff_sidecars: frame.handoff_sidecars.clone(),
        generated: frame.generated.clone(), vacant: frame.vacant.clone(),
        fields: frame.fields.clone(), children: frame.children.clone() })
}

pub(super) fn enter_other_arm<'ctx>(
    state: &mut EmitState<'ctx, '_>, incoming: Option<BranchOwners<'ctx>>,
) {
    if let (Some(frame), Some(incoming)) = (&mut state.projected_owner, incoming) {
        for entry in incoming.generated.values() {
            state.runtime_array_owners.insert(entry.name.clone(), true);
        }
        frame.handoff_sidecars = incoming.handoff_sidecars;
        frame.generated = incoming.generated;
        frame.vacant = incoming.vacant;
        frame.fields = incoming.fields;
        frame.children = incoming.children;
    }
}

pub(super) fn join_arms<'ctx>(
    state: &mut EmitState<'ctx, '_>, expression: &ScalarExpression, other: Option<BranchOwners<'ctx>>,
) -> Result<(), String> {
    if let (Some(frame), Some(other)) = (&mut state.projected_owner, other) {
        let mismatch = "projected ownership disagrees across conditional predecessors";
        if frame.handoff_sidecars != other.handoff_sidecars || frame.vacant != other.vacant
            || !frame.fields.iter().map(|(key, slot)| (key, slot.pair))
                .eq(other.fields.iter().map(|(key, slot)| (key, slot.pair)))
            || !frame.generated.iter().map(|(key, entry)| (key, &entry.name, entry.pair.backing, entry.pair.extent))
                .eq(other.generated.iter().map(|(key, entry)| (key, &entry.name, entry.pair.backing, entry.pair.extent)))
        { return Err(mismatch.into()); }

        let occurrence = state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(expression));
        let absent = occurrence.and_then(|expression| frame.plan.absent_child_joins.get(&expression));
        let optional_subtrees = occurrence.and_then(|expression| frame.plan.optional_subtrees.get(&expression));
        let authorized_absence = |owner: &ReferenceBindingId, row: &IndexedOwnerRow,
                                  field: &ScalarStructFieldId, receipt: &IndexedChild<'ctx>| {
            let key = (owner.clone(), row.clone(), field.clone());
            absent.is_some_and(|absent| absent.contains(&key))
                && frame.branch_child_slots.get(&key).is_some_and(|reserved|
                    receipt.flag == reserved.flag && matches!(&receipt.storage, IndexedChildStorage::Selected(slot) if slot.pair == reserved.slot.pair))
        };
        for (owner, children) in &frame.children {
            for ((row, field), receipt) in children {
                if other.children.get(owner).is_none_or(|other| !other.contains_key(&(row.clone(), field.clone())))
                    && !authorized_absence(owner, row, field, receipt)
                { return Err(mismatch.into()); }
            }
        }
        for (owner, children) in other.children {
            let current = frame.children.entry(owner.clone()).or_default();
            for ((row, field), other) in children {
                match current.entry((row.clone(), field.clone())) {
                    std::collections::btree_map::Entry::Occupied(entry) if entry.get().same_receipt(&other) => {},
                    std::collections::btree_map::Entry::Occupied(mut entry) if entry.get().same_pair(&other) => {
                        let key = (owner.clone(), row.clone(), field.clone());
                        let expected = optional_subtrees.and_then(|subtrees| subtrees.get(&key)).ok_or(mismatch)?;
                        if entry.get().subtree.as_ref().is_some_and(|actual| actual != expected)
                            || other.subtree.as_ref().is_some_and(|actual| actual != expected)
                        { return Err(mismatch.into()); }
                        entry.get_mut().subtree = Some(expected.clone());
                    },
                    std::collections::btree_map::Entry::Vacant(entry) if authorized_absence(&owner, &row, &field, &other) => {
                        entry.insert(other);
                    }
                    _ => return Err(mismatch.into()),
                }
            }
        }
    }
    Ok(())
}

// Two ownership emitters must never claim the same scope. A body with
// pre-existing specialized transfer or retirement keeps its original route.
pub(super) fn uses_ordinary_cleanup(plan: Option<&crate::scalar::ClosedBody>) -> bool {
    (!aggregate_transfer::requires_scoped_function_emission(plan)
        || plan.is_some_and(aggregate_transfer::scope_composes_with_projected_record))
        && plan.is_none_or(|plan| plan.literal_array.is_none() && plan.local_array_failure.is_none()
            && plan.releases.is_empty() && plan.input_releases.is_empty()
            && plan.checked_backing_producer.is_none()
            && plan.checked_backing_wrapper.is_none_or(|call| plan.projected_tree.as_ref().is_some_and(|tree| {
                if tree.forwarded_checked.is_empty()
                    || !tree.forwarded_checked.iter().all(|call| tree.tree_handoffs.contains_key(call))
                { return false; }
                if !tree.formal_trees.is_empty() && tree.forwarded_checked.contains(&call) {
                    return true;
                }
                // The mixed wrapper is authenticated by its full output
                // plan. Only the named, selected branch can hand off a
                // locally received tree; callable-table arms are disjoint.
                !tree.received_trees.is_empty() && !plan.inline_checked_uses.is_empty()
                    && plan.checked_backing_return_leaves.contains(&call)
                    && tree.forwarded_checked.is_disjoint(&tree.forwarded_other_checked)
                    && tree.forwarded_checked.union(&tree.forwarded_other_checked).eq(plan.checked_backing_return_leaves.iter())
                    && plan.inline_checked_uses.iter().any(|call| tree.forwarded_other_checked.contains(call))
            }))
            && plan.checked_backing_consumer.is_none() && !plan.guarded_array_descriptor_leaf
            && !plan.array_descriptor_identity
            && (!plan.array_descriptor_return || plan.projected_array_return.is_some())
            && plan.identity_relay.is_none()
            && plan.array_descriptor_forward.is_none() && plan.guarded_array_descriptor_forward.is_none()
            && plan.private_runtime_read_forward.is_none() && plan.borrowed_extent_forward.is_none())
}

fn selected_binding(
    state: &EmitState<'_, '_>, binding: &crate::ScalarBinding,
) -> Option<(usize, usize, usize)> {
    let frame = state.projected_owner.as_ref()?;
    let (block, item) = state.body_call_nodes?.binding_position(binding)?;
    let key = (block, item, 0);
    frame.plan.bindings.contains_key(&key).then_some(key)
}

pub(super) fn standard_construction(
    state: &EmitState<'_, '_>, binding: &crate::ScalarBinding,
) -> Result<Option<bool>, String> {
    let Some(key) = selected_binding(state, binding) else { return Ok(None); };
    let frame = state.projected_owner.as_ref().expect("selected projected owner");
    let [event] = frame.plan.bindings[&key].as_slice() else { return Ok(None); };
    let EmittableProjectedBinding::Standard { recover, .. } = event.kind else { return Ok(None); };
    if !authentic_standard_construction(state, binding, event) {
        return Err("ordinary projected allocation differs from its prepared count".into());
    }
    Ok(Some(recover))
}

pub(super) fn replacement_tracks_root(state: &EmitState<'_, '_>, declaration: wosy_syntax::ByteSpan) -> bool {
    state.projected_owner.as_ref().is_some_and(|frame| {
        frame.plan.root_replacements.values().any(|replacement| replacement.owner.declaration_span == declaration)
    })
}

fn authentic_standard_construction(
    state: &EmitState<'_, '_>, binding: &crate::ScalarBinding, event: &EmittableProjectedBindingEvent,
) -> bool {
    let EmittableProjectedBinding::Standard { count, .. } = event.kind else { return false; };
    let [receiver] = binding.receivers.as_slice() else { return false; };
    binding.is_allocation && binding.fallible_assignment.is_none() && receiver.name_span == event.owner.declaration_span
        && receiver.allocation_length.as_ref().and_then(|value|
            state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(value))) == Some(count)
}

pub(super) fn record_construction<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, binding: &crate::ScalarBinding,
    element: &ScalarType, construction: &ownership::RuntimeArrayConstruction<'ctx>,
) -> Result<(), String> {
    let Some(key) = selected_binding(state, binding) else { return Ok(()); };
    let frame = state.projected_owner.as_ref().expect("selected projected owner");
    let [event] = frame.plan.bindings[&key].as_slice() else {
        return Err("duplicate projected allocation binding".into());
    };
    let event = event.clone();
    let exact = match event.kind {
        EmittableProjectedBinding::Generated { construction } =>
            state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(&binding.value)) == Some(construction),
        EmittableProjectedBinding::Standard { .. } => authentic_standard_construction(state, binding, &event),
        _ => return Err("projected construction has a different prepared binding".into()),
    };
    let mut frame = state.projected_owner.take().expect("selected projected owner");
    let [receiver] = binding.receivers.as_slice() else {
        return Err("projected construction lacks its single ordinary receiver".into());
    };
    if !exact || !frame.bindings.insert(key) || element != &event.element
        || receiver.name_span != event.owner.declaration_span
    {
        return Err("projected construction differs from its prepared occurrence".into());
    }
    let pair = ProjectedArrayPair::from_construction(construction, state.target_layout, element)?;
    if frame.plan.conditional_root_releases.contains(&event.owner) {
        let flag = entry_alloca(state, context.bool_type().into(), "indexed_root_present")?;
        set_indexed_live(context, state, flag, true)?;
        if frame.live_roots.insert(event.owner.clone(), flag).is_some() {
            return Err("duplicate conditional indexed root".into());
        }
    }
    if frame.generated.insert(event.owner.clone(), NamedPair { name: receiver.name.clone(), pair }).is_some() {
        return Err("duplicate projected allocation construction".into());
    }
    state.projected_owner = Some(frame);
    Ok(())
}

fn take_generated<'ctx>(
    state: &mut EmitState<'ctx, '_>, frame: &mut ProjectedOwnerEmitter<'ctx>,
    source: &ReferenceBindingId, element: &ScalarType,
) -> Result<ProjectedArrayPair<'ctx>, String> {
    let NamedPair { name, pair } = frame.generated.remove(source)
        .ok_or("missing exclusive projected allocation source")?;
    verify_generated_pair(state, &name, &pair, element)?;
    state.runtime_array_owners.insert(name, false);
    Ok(pair)
}

fn verify_generated_pair(
    state: &EmitState<'_, '_>, name: &str, pair: &ProjectedArrayPair<'_>, element: &ScalarType,
) -> Result<(), String> {
    let Some((backing, ScalarType::RuntimeArray { element: actual, .. })) = state.storage.get(name) else {
        return Err("projected move lost its ordinary lexical allocation".into());
    };
    if *backing != pair.backing || actual.as_ref() != element
        || state.runtime_array_allocations.get(name) != Some(&true)
        || state.runtime_array_owners.get(name) != Some(&true)
    { return Err("projected move source differs from its canonical backing".into()); }
    Ok(())
}

pub(super) fn named_array_extent<'ctx>(
    state: &EmitState<'ctx, '_>, place: &crate::ScalarPlace,
) -> Result<Option<IntValue<'ctx>>, String> {
    let Some(crate::scalar::control::NamedPlaceRootIdentity::Lexical(owner)) =
        state.body_call_nodes.and_then(|nodes| nodes.named_place_root(place)) else { return Ok(None); };
    let Some(entry) = state.projected_owner.as_ref().and_then(|frame| frame.generated.get(owner))
        else { return Ok(None); };
    let Some((_, ScalarType::RuntimeArray { element, .. })) = state.storage.get(&entry.name)
        else { return Err("projected array extent lost its live binding".into()); };
    verify_generated_pair(state, &entry.name, &entry.pair, element)?;
    Ok(Some(entry.pair.extent()))
}

pub(super) fn finish_binding<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, binding: &crate::ScalarBinding,
) -> Result<(), String> {
    let Some(key) = selected_binding(state, binding) else { return Ok(()); };
    let mut frame = state.projected_owner.take().expect("selected projected owner");
    let events = frame.plan.bindings[&key].clone();
    let [receiver] = binding.receivers.as_slice() else { return Err("projected field binding lost its receiver".into()); };
    if !frame.bindings.insert(key) || events.iter().any(|event| receiver.name_span != event.owner.declaration_span) {
        return Err("projected field binding differs from its prepared occurrence".into());
    }
    let nodes = state.body_call_nodes.ok_or("projected field binding lacks canonical nodes")?;
    for event in events {
        let (field, slot) = match event.kind {
            EmittableProjectedBinding::FixedArray { members } => {
                let ScalarExpression::ArrayLiteral { elements, .. } = &binding.value
                    else { return Err("fixed owning array lost its literal".into()); };
                let mut inventory = Vec::with_capacity(members.len());
                for member in members {
                    if !elements.iter().any(|row| matches!(row, ScalarExpression::StructLiteral { fields, .. }
                        if fields.iter().any(|field| nodes.expression_ordinal(&field.value) == Some(member.rhs)
                            && nodes.lexical_expression_binding(&field.value) == Some(&member.source))))
                    { return Err("fixed owning array lost its prepared member".into()); }
                    inventory.push(take_generated(state, &mut frame, &member.source, &member.element)?);
                }
                if frame.fixed_arrays.insert(event.owner, inventory).is_some() {
                    return Err("duplicate fixed owning array".into());
                }
                continue;
            }
            EmittableProjectedBinding::Literal { field, source, rhs } => {
                let ScalarExpression::StructLiteral { fields, .. } = &binding.value else {
                    return Err("projected field binding no longer has its prepared literal".into());
                };
                let nominal = state.structs.iter().find(|structure| structure.id == field.structure)
                    .and_then(|structure| structure.fields.get(field.index))
                    .filter(|member| member.id == field)
                    .ok_or("projected literal lost its declared field")?;
                if !matches!(receiver.ty, ScalarType::Struct(ref id) if id == &field.structure)
                    || !matches!(&nominal.ty, ScalarType::RuntimeArray { element, .. }
                        if element.as_ref() == &event.element)
                    || !fields.iter().any(|member| member.name == nominal.name
                        && nodes.expression_ordinal(&member.value) == Some(rhs)
                        && nodes.lexical_expression_binding(&member.value) == Some(&source))
                { return Err("projected literal lost its exact field input".into()); }
                let pair = take_generated(state, &mut frame, &source, &event.element)?;
                let slot = ProjectedPairSlot::reserve(context, state, state.target_layout, &event.element)?;
                slot.publish(context, state, pair)?;
                (field, slot)
            }
            EmittableProjectedBinding::Move { field, source, choice } => {
                let exact = if let Some([left, right]) = choice {
                    let ScalarExpression::If { then_branch, else_branch, .. } = &binding.value
                    else { return Err("projected conditional move lost its authored arms".into()); };
                    [(then_branch, left), (else_branch, right)].into_iter().all(|(arm, ordinal)| {
                        let mut values = arm.final_expressions();
                        values.next().is_some_and(|(expression, _)| nodes.expression_ordinal(expression) == Some(ordinal)
                            && nodes.lexical_expression_binding(expression) == Some(&source))
                            && values.next().is_none()
                    })
                } else {
                    nodes.lexical_expression_binding(&binding.value) == Some(&source)
                };
                if !matches!(receiver.ty, ScalarType::Struct(ref id) if id == &field.structure) || !exact {
                    return Err("projected whole move lost its exact source".into());
                }
                let slot = frame.fields.remove(&(source, field.clone()))
                    .ok_or("projected whole move lacks an exclusive field slot")?;
                (field, slot)
            }
            EmittableProjectedBinding::SelectRecord { field, arms, .. } => {
                let ScalarExpression::If { then_branch, else_branch, .. } = &binding.value
                else { return Err("selected record lost its exact authored conditional".into()); };
                if !matches!(receiver.ty, ScalarType::Struct(ref structure) if structure == &field.structure)
                    || ![then_branch, else_branch].into_iter().zip(&arms).all(|(branch, (source, ordinal, _))| {
                        let mut values = branch.final_expressions();
                        values.next().is_some_and(|(expression, _)| nodes.expression_ordinal(expression) == Some(*ordinal)
                            && nodes.lexical_expression_binding(expression) == Some(source))
                            && values.next().is_none() && frame.used_selected_record_arms.contains(ordinal)
                    })
                { return Err("selected record binding did not receive both closed predecessors".into()); }
                let slot = frame.selected_record_slots.remove(&(event.owner.clone(), field.clone()))
                    .ok_or("selected record has no paired predecessor slot")?;
                (field, slot)
            }
            EmittableProjectedBinding::Generated { .. } | EmittableProjectedBinding::Standard { .. }
            | EmittableProjectedBinding::Detach { .. } | EmittableProjectedBinding::IndexedMove { .. }
            | EmittableProjectedBinding::FixedArrayMove { .. } =>
                return Err("specialized projected owner reached ordinary field installation".into()),
        };
        if frame.fields.insert((event.owner, field), slot).is_some() {
            return Err("duplicate projected field binding".into());
        }
    }
    state.projected_owner = Some(frame);
    Ok(())
}

pub(super) fn detach_binding<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, binding: &crate::ScalarBinding,
) -> Result<bool, String> {
    let Some(key) = selected_binding(state, binding) else { return Ok(false); };
    let Some([event]) = state.projected_owner.as_ref().and_then(|frame| frame.plan.bindings.get(&key))
        .map(Vec::as_slice) else { return Ok(false); };
    if let EmittableProjectedBinding::FixedArrayMove { source, rhs } = &event.kind {
        let [receiver] = binding.receivers.as_slice() else { return Err("fixed owning move lost its receiver".into()); };
        let nodes = state.body_call_nodes.ok_or("fixed owning move lacks its prepared nodes")?;
        let ScalarExpression::Name { name, .. } = &binding.value
            else { return Err("fixed owning move lost its source".into()); };
        if receiver.name_span != event.owner.declaration_span || nodes.expression_ordinal(&binding.value) != Some(*rhs)
            || nodes.lexical_expression_binding(&binding.value) != Some(source)
        { return Err("fixed owning move changed its prepared owner".into()); }
        let (backing, ScalarType::Array { element, length, .. }) = state.storage.get(name).cloned()
            .ok_or("fixed owning move lost its storage")?
        else { return Err("fixed owning move lost its array type".into()); };
        if !matches!(&receiver.ty, ScalarType::Array { element: actual, length: count, .. }
            if actual == &element && *count == length && element.as_ref() == &event.element)
        { return Err("fixed owning move changed its storage type".into()); }
        let owner = event.owner.clone();
        let source = source.clone();
        let mut frame = state.projected_owner.take().expect("prepared fixed owning move");
        if !frame.bindings.insert(key) { return Err("duplicate fixed owning move".into()); }
        let inventory = frame.fixed_arrays.remove(&source).ok_or("fixed owning move lost its child inventory")?;
        if frame.fixed_arrays.insert(owner, inventory).is_some() {
            return Err("fixed owning move would overwrite a live inventory".into());
        }
        state.storage.insert(receiver.name.clone(), (backing, receiver.ty.clone()));
        state.projected_owner = Some(frame);
        return Ok(true);
    }
    if let EmittableProjectedBinding::IndexedMove { source, rhs } = &event.kind {
        let [receiver] = binding.receivers.as_slice() else { return Err("indexed owner move lost its receiver".into()); };
        let nodes = state.body_call_nodes.ok_or("indexed owner move lacks its source occurrence")?;
        if receiver.name_span != event.owner.declaration_span
            || nodes.expression_ordinal(&binding.value) != Some(*rhs)
            || nodes.lexical_expression_binding(&binding.value) != Some(source)
            || !matches!(&receiver.ty, ScalarType::RuntimeArray { element, .. } if element.as_ref() == &event.element)
        { return Err("indexed owner move changed its source or receiver".into()); }
        let event = event.clone();
        let source = source.clone();
        let mut frame = state.projected_owner.take().expect("closed indexed array move");
        if !frame.bindings.insert(key) || indexed_root(&frame.plan, &event.owner) != indexed_root(&frame.plan, &source) {
            return Err("indexed owner move changed its allocation identity".into());
        }
        let pair = take_generated(state, &mut frame, &source, &event.element)?;
        state.storage.insert(receiver.name.clone(), (pair.backing, receiver.ty.clone()));
        install_runtime_array_binding_owner(state, &receiver.name, true, true, None);
        if frame.generated.insert(event.owner, NamedPair { name: receiver.name.clone(), pair }).is_some() {
            return Err("duplicate indexed owner move".into());
        }
        state.projected_owner = Some(frame);
        return Ok(true);
    }
    let EmittableProjectedBinding::Detach { source, field, rhs } = &event.kind
        else { return Ok(false); };
    let [receiver] = binding.receivers.as_slice() else { return Err("projected partial move lost its receiver".into()); };
    let nodes = state.body_call_nodes.ok_or("projected partial move lacks its occurrence")?;
    if receiver.name_span != event.owner.declaration_span
        || nodes.expression_ordinal(&binding.value) != Some(*rhs)
        || nodes.lexical_member(&binding.value) != Some((source, field))
        || !matches!(&receiver.ty, ScalarType::RuntimeArray { element, .. } if element.as_ref() == &event.element)
    { return Err("projected partial move changed its source or receiver".into()); }
    let event = event.clone();
    let lane = (source.clone(), field.clone());
    let mut frame = state.projected_owner.take().expect("closed projected partial move");
    if !frame.bindings.insert(key) || !frame.vacant.insert(lane.clone()) {
        return Err("duplicate projected partial move".into());
    }
    let slot = frame.fields.get(&lane).ok_or("projected partial move lost its live field")?;
    let pair = slot.current(context, state)?;
    state.storage.insert(receiver.name.clone(), (pair.backing, receiver.ty.clone()));
    install_runtime_array_binding_owner(state, &receiver.name, true, true, None);
    if frame.generated.insert(event.owner, NamedPair { name: receiver.name.clone(), pair }).is_some() {
        return Err("duplicate projected detached backing".into());
    }
    state.projected_owner = Some(frame);
    Ok(true)
}

fn release_pair<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, pair: ProjectedArrayPair<'ctx>,
) -> Result<(), String> {
    declare_core_runtime(context, state.module);
    ownership::consume_runtime_array_release(context, state, ownership::RuntimeArrayRelease {
        pointer: pair.backing.into(), live: None,
    })
}

// An all-path fact does not incur a load or runtime conditional.
fn retire_indexed_child<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
    child: IndexedChild<'ctx>, presence: IndexedChildPresence,
) -> Result<(), String> {
    match presence {
        IndexedChildPresence::Live => {
            let pair = child.current(context, state)?;
            release_pair(context, state, pair)
        },
        IndexedChildPresence::Released => Ok(()),
        IndexedChildPresence::Conditional => {
            let flag = child.flag.ok_or("conditional indexed owner lacks its live flag")?;
            let live = state.builder.build_load(context.bool_type(), flag, "indexed_child_live")
                .map_err(|error| error.to_string())?.into_int_value();
            declare_core_runtime(context, state.module);
            let pair = child.current(context, state)?;
            ownership::consume_runtime_array_release(context, state, ownership::RuntimeArrayRelease {
                pointer: pair.backing.into(), live: Some(live),
            })
        }
    }
}

// Render postorder with an explicit work list; no host recursion tied to
// the depth of the authored ownership tree.
fn retire_indexed_child_tree<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
    owners: &mut IndexedChildOwners<'ctx>, plan: &ClosedProjectedOwner,
    child: IndexedChild<'ctx>, presence: IndexedChildPresence, retain_descendants: bool,
    mut event: Option<&mut BTreeMap<IndexedChildKey, IndexedChildPresence>>,
) -> Result<(), String> {
    enum Task<'ctx> {
        Retire(IndexedChild<'ctx>, IndexedChildPresence),
        Resume(inkwell::basic_block::BasicBlock<'ctx>),
    }
    let mut pending = vec![Task::Retire(child, presence)];
    while let Some(task) = pending.pop() {
        let (mut child, mut presence) = match task {
            Task::Retire(child, presence) => (child, presence),
            Task::Resume(block) => {
                state.builder.build_unconditional_branch(block).map_err(builder_error)?;
                state.builder.position_at_end(block);
                continue;
            }
        };
        if let Some(root) = child.subtree.take() {
            if presence == IndexedChildPresence::Conditional {
                let flag = child.flag.ok_or("conditional indexed subtree lacks its live flag")?;
                let live = state.builder.build_load(context.bool_type(), flag, "indexed_subtree_live")
                    .map_err(builder_error)?.into_int_value();
                let parent = state.builder.get_insert_block().and_then(|block| block.get_parent())
                    .ok_or("conditional indexed subtree lacks its containing function")?;
                let releasing = context.append_basic_block(parent, "indexed_subtree_release");
                let resume = context.append_basic_block(parent, "indexed_subtree_resume");
                state.builder.build_conditional_branch(live, releasing, resume).map_err(builder_error)?;
                state.builder.position_at_end(releasing);
                pending.push(Task::Resume(resume));
                presence = IndexedChildPresence::Live;
            }
            let descendants = if retain_descendants { owners.get(&root).cloned() }
                else { owners.remove(&root) }.ok_or("indexed subtree lost its actual child inventory")?;
            pending.push(Task::Retire(child, presence));
            for ((row, field), descendant) in descendants.into_iter().rev() {
                let key = (root.clone(), row, field);
                let proven = if let Some(event) = event.as_deref_mut() {
                    event.remove(&key).ok_or("explicit indexed release did not certify this descendant")?
                } else {
                    plan.conditional_children.get(&key).or_else(|| plan.branch_children.get(&key))
                        .copied().unwrap_or(IndexedChildPresence::Live)
                };
                let status = if presence == IndexedChildPresence::Released { presence } else { proven };
                pending.push(Task::Retire(descendant, status));
            }
        } else {
            retire_indexed_child(context, state, child, presence)?;
        }
    }
    Ok(())
}

fn set_indexed_live<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>,
    flag: PointerValue<'ctx>, live: bool,
) -> Result<(), String> {
    state.builder.build_store(flag, context.bool_type().const_int(u64::from(live), false))
        .map_err(|error| error.to_string())?;
    Ok(())
}

pub(super) fn literal_member(
    state: &EmitState<'_, '_>, field: &ScalarStructFieldId, expression: &ScalarExpression,
) -> Result<bool, String> {
    let Some(frame) = &state.projected_owner else { return Ok(false); };
    let Some(nodes) = state.body_call_nodes else { return Ok(false); };
    let Some((prepared_field, source)) = nodes.expression_ordinal(expression)
        .and_then(|rhs| frame.literal_members.get(&rhs)) else { return Ok(false); };
    if prepared_field != field || nodes.lexical_expression_binding(expression) != Some(source) {
        return Err("projected literal member differs from its exact owning expression".into());
    }
    Ok(true)
}

pub(super) fn replacement_element<'a>(
    state: &'a EmitState<'_, '_>, assignment: &ScalarAssignment,
) -> Result<Option<(&'a ScalarType, bool)>, String> {
    let Some(frame) = &state.projected_owner else { return Ok(None); };
    let Some(nodes) = state.body_call_nodes else { return Ok(None); };
    let mut selected = assignment.targets.iter().filter_map(|target|
        nodes.place_ordinal(&target.place).and_then(|ordinal| frame.plan.replacements.get(&ordinal)));
    let Some(replacement) = selected.next() else { return Ok(None); };
    if assignment.targets.len() != 1 || assignment.values.len() != 1 || selected.next().is_some() {
        return Err("selected projected replacement must have one exact target and value".into());
    }
    frame.plan.elements.get(&replacement.field)
        .map(|element| Some((element, replacement.source_field.is_some())))
        .ok_or("projected replacement lacks exact element type".into())
}

pub(super) fn replace<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, target: &crate::ScalarPlace,
    rhs: &ScalarExpression, ty: &ScalarType, value: Option<&EmitValue<'ctx>>,
) -> Result<bool, String> {
    if state.projected_owner.is_none() { return Ok(false); }
    let Some(ordinal) = state.body_call_nodes.and_then(|nodes| nodes.place_ordinal(target)) else { return Ok(false); };
    let Some(replacement) = state.projected_owner.as_ref().and_then(|frame| frame.plan.replacements.get(&ordinal)).cloned()
        else { return Ok(false); };
    let nodes = state.body_call_nodes.ok_or("projected replacement lacks canonical occurrences")?;
    let crate::ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(field), .. } = target
        else { return Err("projected replacement no longer targets its checked field".into()); };
    if field != &replacement.field
        || !matches!(nodes.named_place_root(base), Some(crate::scalar::control::NamedPlaceRootIdentity::Lexical(owner)) if owner == &replacement.owner)
        || replacement.source_occurrence.is_some_and(|id| nodes.expression_ordinal(rhs) != Some(id))
        || !matches!(ty, ScalarType::RuntimeArray { element, .. } if
            state.projected_owner.as_ref().and_then(|frame| frame.plan.elements.get(field)) == Some(element.as_ref()))
    {
        return Err("projected replacement differs from its checked owner and value".into());
    }
    let mut frame = state.projected_owner.take().expect("selected projected replacement");
    if !frame.replacements.insert(ordinal) { return Err("duplicate projected replacement".into()); }
    let element = frame.plan.elements.get(&replacement.field)
        .ok_or("projected replacement lacks exact element type")?.clone();
    let next = match replacement.source_field {
        None => {
            if nodes.lexical_expression_binding(rhs) != Some(&replacement.source) {
                return Err("projected replacement lost its exact local binding".into());
            }
            let pair = take_generated(state, &mut frame, &replacement.source, &element)?;
            if !matches!(value, Some(EmitValue::Basic(BasicValueEnum::PointerValue(backing))) if *backing == pair.backing) {
                return Err("projected replacement value lost its generated backing".into());
            }
            pair
        }
        Some(field) => {
            if value.is_some() || nodes.lexical_member(rhs) != Some((&replacement.source, &field))
                || frame.plan.elements.get(&field) != Some(&element)
            { return Err("projected replacement lost its exact RHS field".into()); }
            let from = (replacement.source, field);
            if !frame.vacant.insert(from.clone()) { return Err("projected RHS field has no live backing".into()); }
            frame.fields.get(&from).ok_or("projected RHS field lacks its exclusive slot")?
                .current(context, state)?
        }
    };
    let lane = (replacement.owner, replacement.field);
    if frame.vacant.remove(&lane) == replacement.retire_previous {
        return Err("projected replacement disagrees with the checked prior ownership".into());
    }
    let slot = frame.fields.get(&lane)
        .ok_or("projected replacement lacks its exclusive field slot")?;
    // Never read or release a tombstoned descriptor left by a typed field move.
    if let Some((root, inventory)) = replacement.indexed_retirement {
        if !replacement.retire_previous {
            return Err("projected carrier cannot retire contents from a vacant slot".into());
        }
        let children = frame.children.remove(&root).ok_or("replacement lost its previous indexed carrier")?;
        if inventory.iter().any(|(key, presence)| *presence != IndexedChildPresence::Released
            && !children.contains_key(key))
        { return Err("replacement lost a live previous child".into()); }
        for (key, child) in children {
            let presence = inventory.get(&key).ok_or("replacement found an unplanned previous child")?;
            retire_indexed_child_tree(context, state, &mut frame.children, &frame.plan, child, *presence, false, None)?;
        }
    }
    if replacement.retire_previous {
        let old = slot.current(context, state)?;
        release_pair(context, state, old)?;
    }
    slot.publish(context, state, next)?;
    state.projected_owner = Some(frame);
    Ok(true)
}

pub(super) fn replace_indexed_root<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, assignment: &crate::scalar::ScalarAssignment,
) -> Result<bool, String> {
    let (Some(nodes), Some(frame)) = (state.body_call_nodes, state.projected_owner.as_ref())
        else { return Ok(false); };
    let ([target], [rhs]) = (assignment.targets.as_slice(), assignment.values.as_slice())
        else { return Ok(false); };
    let Some(ordinal) = nodes.place_ordinal(&target.place) else { return Ok(false); };
    let Some(replacement) = frame.plan.root_replacements.get(&ordinal).cloned() else { return Ok(false); };
    if nodes.expression_ordinal(rhs) != Some(replacement.rhs)
        || nodes.lexical_expression_binding(rhs) != Some(&replacement.source)
        || !matches!(nodes.direct_destination(&target.place),
            Some(crate::scalar::control::DirectDestinationIdentity::Existing(owner)) if owner == &replacement.owner)
    { return Err("indexed root replacement differs from its prepared assignment".into()); }
    let crate::ScalarPlace::Name { name, .. } = &target.place
        else { return Err("indexed root replacement lost its lexical destination".into()); };
    let (_, ty) = state.storage.get(name).cloned()
        .ok_or("indexed root replacement lost its typed storage")?;
    let mut frame = state.projected_owner.take().expect("prepared indexed root replacement");
    if !frame.root_replacements.insert(ordinal)
        || frame.live_roots.contains_key(&replacement.owner) || frame.live_roots.contains_key(&replacement.source)
    { return Err("indexed root replacement lost its exclusive root transition".into()); }
    let next = take_generated(state, &mut frame, &replacement.source, &replacement.element)?;
    let old = take_generated(state, &mut frame, &replacement.owner, &replacement.element)?;
    let children = frame.children.remove(&replacement.owner).unwrap_or_default();
    if replacement.retired.iter().any(|(key, presence)| *presence != IndexedChildPresence::Released
        && !children.contains_key(key))
    { return Err("indexed root replacement lost a live child".into()); }
    for (key, child) in children {
        let presence = replacement.retired.get(&key).ok_or("indexed root replacement found an unplanned child")?;
        retire_indexed_child_tree(context, state, &mut frame.children, &frame.plan, child, *presence, false, None)?;
    }
    release_pair(context, state, old)?;
    let incoming = frame.children.remove(&replacement.source).ok_or("indexed root replacement lost its incoming children")?;
    if frame.children.insert(replacement.owner.clone(), incoming).is_some() {
        return Err("indexed root replacement would overwrite a live child inventory".into());
    }
    state.storage.insert(name.clone(), (next.backing, ty));
    install_runtime_array_binding_owner(state, name, true, true, None);
    frame.generated.insert(replacement.owner, NamedPair { name: name.clone(), pair: next });
    state.projected_owner = Some(frame);
    Ok(true)
}

fn matches_indexed_row(
    nodes: &crate::scalar::control::CallableBodyCallNodes<'_>, expression: &ScalarExpression, row: &IndexedOwnerRow,
) -> bool {
    match (expression, row) {
        (ScalarExpression::Integer { value, .. }, IndexedOwnerRow::Literal(index)) =>
            u64::try_from(value).ok() == Some(*index),
        (ScalarExpression::Name { .. } | ScalarExpression::Binary { .. }, IndexedOwnerRow::Literal(index)) =>
            nodes.proven_u64_index(expression) == Some(*index),
        (ScalarExpression::Name { .. }, IndexedOwnerRow::Stable(binding)) =>
            nodes.lexical_expression_binding(expression) == Some(binding),
        _ => false,
    }
}

pub(super) fn install_indexed_owner<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, assignment: &ScalarAssignment,
    project: ProjectCallScope<'_>,
) -> Result<bool, String> {
    let Some(frame) = state.projected_owner.as_ref() else { return Ok(false); };
    let Some(nodes) = state.body_call_nodes else { return Ok(false); };
    let [target] = assignment.targets.as_slice() else { return Ok(false); };
    let Some(ordinal) = nodes.place_ordinal(&target.place) else { return Ok(false); };
    let Some(install) = frame.plan.indexed_installs.get(&ordinal).cloned() else { return Ok(false); };
    let [rhs] = assignment.values.as_slice() else { return Err("indexed owner lost its exact value".into()); };
    let crate::ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(field), .. } = &target.place
        else { return Err("indexed owner lost its exact field".into()); };
    let crate::ScalarPlace::Index { base, index, .. } = base.as_ref()
        else { return Err("indexed owner lost its exact row".into()); };
    if *field != install.field || nodes.expression_ordinal(rhs) != Some(install.rhs)
        || nodes.lexical_expression_binding(rhs) != Some(&install.child)
        || nodes.expression_ordinal(index) != Some(install.selector)
        || !matches_indexed_row(nodes, index, &install.index)
        || !matches!(nodes.named_place_root(base), Some(crate::scalar::control::NamedPlaceRootIdentity::Lexical(owner))
            if owner == &install.owner)
        || !matches!(nodes.checked_place_type(&target.place), Some(ScalarType::RuntimeArray { element, .. })
            if element.as_ref() == &install.element)
    { return Err("indexed owner differs from its exact checked row, field or value".into()); }
    let mut frame = state.projected_owner.take().expect("selected indexed owner emission");
    if !frame.indexed_installs.insert(ordinal) { return Err("duplicate indexed owner occurrence".into()); }
    let outer = frame.generated.get(&install.owner).ok_or("indexed owner lost its containing array")?;
    if !outer.pair.matches(state.target_layout, &ScalarType::Struct(install.field.structure.clone()))
        || state.runtime_array_owners.get(&outer.name) != Some(&true)
        || state.storage.get(&outer.name).is_none_or(|(backing, _)| backing != &outer.pair.backing)
    { return Err("indexed owner does not belong to its containing array".into()); }
    let selected = memory::emit_place_index(context, state, index, Some(project))?;
    memory::check_release_index(state, selected, outer.pair.extent)?;
    let child = take_generated(state, &mut frame, &install.child, &install.element)?;
    let key = (install.index, install.field);
    let root = indexed_inventory_root(&frame.plan, &install.owner).clone();
    let planned_key = (root.clone(), key.0.clone(), key.1.clone());
    let tracked = frame.plan.conditional_children.contains_key(&planned_key);
    let selected = frame.plan.branch_children.contains_key(&planned_key);
    let previous = frame.children.get_mut(&root).and_then(|children| children.remove(&key));
    let (flag, slot) = if let Some(previous) = previous {
        let flag = previous.flag;
        let slot = match &previous.storage {
            IndexedChildStorage::Selected(slot) => Some(slot.clone()),
            IndexedChildStorage::Dominating(_) => None,
        };
        if tracked != flag.is_some() || selected != slot.is_some()
            || (!tracked && !selected && install.previous == IndexedChildPresence::Released)
        {
            return Err("indexed replacement disagrees with the checked predecessor".into());
        }
        retire_indexed_child_tree(context, state, &mut frame.children, &frame.plan, previous, install.previous, false, None)?;
        (flag, slot)
    } else {
        if install.previous != IndexedChildPresence::Released {
            return Err("indexed replacement lost its checked predecessor".into());
        }
        if selected {
            let initially_absent = frame.plan.initially_absent_children.contains(&planned_key);
            let reservation = match frame.branch_child_slots.entry(planned_key) {
                std::collections::btree_map::Entry::Vacant(entry) => {
                    let slot = ProjectedPairSlot::reserve(context, state, state.target_layout, &install.element)?;
                    let flag = if tracked {
                        Some(entry_alloca(state, context.bool_type().into(), "indexed_child_present")?)
                    } else { None };
                    let reserved = BranchChildSlot { slot, flag };
                    if initially_absent && flag.is_some() { reserved.initialize_empty(context, state)?; }
                    entry.insert(reserved)
                }
                std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            };
            (reservation.flag, Some(reservation.slot.clone()))
        } else {
            let flag = if tracked {
                Some(entry_alloca(state, context.bool_type().into(), "indexed_child_present")?)
            } else { None };
            (flag, None)
        }
    };
    let storage = if let Some(slot) = slot {
        slot.publish(context, state, child)?;
        IndexedChildStorage::Selected(slot)
    } else {
        IndexedChildStorage::Dominating(child)
    };
    if let Some(flag) = flag { set_indexed_live(context, state, flag, true)?; }
    let subtree = install.subtree.map(|actual| frame.plan.subtree_choices.get(&actual).cloned().unwrap_or(actual));
    if subtree.as_ref().is_some_and(|root| !frame.children.contains_key(root)) {
        return Err("indexed installed child lacks its verified descendants".into());
    }
    frame.children.entry(root).or_default().insert(key, IndexedChild { subtree, storage, flag });
    state.projected_owner = Some(frame);
    Ok(true)
}

pub(super) fn release_indexed_root<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, expression: &ScalarExpression,
) -> Result<bool, String> {
    let Some(frame) = state.projected_owner.as_ref() else { return Ok(false); };
    let Some(nodes) = state.body_call_nodes else { return Ok(false); };
    let Some(ordinal) = nodes.expression_ordinal(expression) else { return Ok(false); };
    let Some(mut release) = frame.plan.indexed_root_releases.get(&ordinal).cloned() else { return Ok(false); };
    let ScalarExpression::Call { arguments, span, .. } = expression else {
        return Err("indexed array release lost its exact core invocation".into());
    };
    let [address @ ScalarExpression::CheckedAddress { place: place @ crate::ScalarPlace::Name { .. },
        mutability, .. }] = arguments.as_slice()
        else { return Err("indexed array release lost its exact owner".into()); };
    if !matches!(nodes.target(expression)?, crate::scalar::ResolvedCallTarget::Core(CoreOperationId::Free))
        || !matches!(state.checked_effect(expression, *span),
            Some((CoreOperationId::Free, candidates, crate::scalar::InvalidationInputs::Free)) if candidates.len() == 1)
        || nodes.expression_ordinal(address) != Some(release.address)
        || nodes.place_ordinal(place) != Some(release.place) || *mutability != release.mode
        || !matches!(nodes.named_place_root(place), Some(crate::scalar::control::NamedPlaceRootIdentity::Lexical(owner))
            if owner == &release.owner)
        || !matches!(nodes.checked_place_type(place), Some(ScalarType::RuntimeArray { element, .. })
            if element.as_ref() == &release.element)
    { return Err("indexed array release does not match its checked occurrence".into()); }
    let mut frame = state.projected_owner.take().expect("prepared indexed array release");
    if !frame.indexed_root_releases.insert(ordinal) { return Err("duplicate indexed array release".into()); }
    let root = indexed_root(&frame.plan, &release.owner);
    let flag = frame.live_roots.get(root).copied();
    let children = if flag.is_some() {
        frame.children.get(root).cloned()
    } else {
        frame.children.remove(root)
    }.ok_or("indexed array release lacks its owned child inventory")?;
    for ((row, field), child) in children {
        let key = (root.clone(), row, field);
        let presence = release.children.remove(&key).ok_or("unexpected child during indexed array release")?;
        retire_indexed_child_tree(context, state, &mut frame.children, &frame.plan, child, presence,
            flag.is_some(), Some(&mut release.children))?;
    }
    if release.children.values().any(|presence| *presence != IndexedChildPresence::Released) {
        return Err("indexed array release lost a child that was still live".into());
    }
    let parent = if let Some(flag) = flag {
        let parent = frame.generated.get(&release.owner).ok_or("conditional release lost the exact parent pair")?;
        if !parent.pair.matches(state.target_layout, &release.element)
            || state.runtime_array_owners.get(&parent.name) != Some(&true)
            || state.storage.get(&parent.name).is_none_or(|(value, _)| *value != parent.pair.backing)
        { return Err("conditional indexed release lost its live parent".into()); }
        set_indexed_live(context, state, flag, false)?;
        parent.pair.clone()
    } else {
        take_generated(state, &mut frame, &release.owner, &release.element)?
    };
    release_pair(context, state, parent)?;
    state.projected_owner = Some(frame);
    Ok(true)
}

pub(super) fn release_indexed_child<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, expression: &ScalarExpression,
) -> Result<bool, String> {
    let Some(frame) = state.projected_owner.as_ref() else { return Ok(false); };
    let Some(nodes) = state.body_call_nodes else { return Ok(false); };
    let Some(ordinal) = nodes.expression_ordinal(expression) else { return Ok(false); };
    let Some(mut release) = frame.plan.indexed_releases.get(&ordinal).cloned() else { return Ok(false); };
    let ScalarExpression::Call { arguments, span, .. } = expression else {
        return Err("indexed child release lost its exact core invocation".into());
    };
    let [address @ ScalarExpression::CheckedAddress { place, mutability, .. }] = arguments.as_slice()
        else { return Err("indexed child release lost its exact checked field".into()); };
    let projection = release.projection();
    if !matches!(nodes.target(expression)?, crate::scalar::ResolvedCallTarget::Core(CoreOperationId::Free))
        || !matches!(state.checked_effect(expression, *span),
            Some((CoreOperationId::Free, candidates, crate::scalar::InvalidationInputs::Free)) if candidates.len() == 1)
        || nodes.expression_ordinal(address) != Some(release.address)
        || *mutability != release.mode || !matches_borrow_path(nodes, place, &projection)
    { return Err("indexed child release does not match its checked occurrence".into()); }
    let mut frame = state.projected_owner.take().expect("prepared indexed child release");
    if !frame.indexed_releases.insert(ordinal) { return Err("duplicate indexed child release".into()); }
    let root = borrow_parent(&frame, state.target_layout, &projection)?.clone();
    let key = (release.row, release.field);
    let children = frame.children.get_mut(&root).ok_or("indexed child lacks its owning array")?;
    let child = children.get(&key).ok_or("indexed child release lacks an active backing")?.clone();
    if !child.matches(state.target_layout, &release.element) {
        return Err("indexed child release lost its allocation domain".into());
    }
    if let Some(flag) = child.flag {
        set_indexed_live(context, state, flag, false)?;
    }
    if child.flag.is_none() && matches!(child.storage, IndexedChildStorage::Dominating(_)) {
        children.remove(&key);
    } else if child.flag.is_none() && child.subtree.is_some() {
        // The projected lane's slot can still be needed for a later
        // checked install. It no longer owns the retired descendants.
        children.get_mut(&key).ok_or("indexed release changed its child slot")?.subtree = None;
    }
    let retain = child.flag.is_some();
    retire_indexed_child_tree(context, state, &mut frame.children, &frame.plan, child,
        IndexedChildPresence::Live, retain, Some(&mut release.descendants))?;
    if release.descendants.values().any(|presence| *presence != IndexedChildPresence::Released) {
        return Err("explicit indexed subtree release omitted a live descendant".into());
    }
    state.projected_owner = Some(frame);
    Ok(true)
}

fn matches_borrow_path(
    nodes: &crate::scalar::control::CallableBodyCallNodes<'_>, mut place: &crate::ScalarPlace,
    borrow: &EmittableIndexedOwnerBorrow,
) -> bool {
    use crate::ScalarPlace as P;
    if nodes.place_ordinal(place) != Some(borrow.place) { return false; }
    let steps = std::iter::once((&borrow.field, &borrow.element, &borrow.row, borrow.selector))
        .chain(borrow.prefix.iter().rev().map(|step| (&step.field, &step.element, &step.row, step.selector)));
    for (expected, element, row, selector) in steps {
        let P::Field { base, field: ScalarFieldReference::Resolved(field), .. } = place else { return false; };
        let P::Index { base, index, .. } = base.as_ref() else { return false; };
        if field != expected || nodes.expression_ordinal(index) != Some(selector)
            || !matches_indexed_row(nodes, index, row)
            || !matches!(nodes.checked_place_type(place), Some(ScalarType::RuntimeArray { element: actual, .. })
                if actual.as_ref() == element)
        { return false; }
        place = base.as_ref();
    }
    matches!(nodes.named_place_root(place), Some(crate::scalar::control::NamedPlaceRootIdentity::Lexical(owner))
        if owner == &borrow.owner)
}

fn borrow_parent<'a, 'ctx>(
    frame: &'a ProjectedOwnerEmitter<'ctx>, layout: ScalarTargetLayout, borrow: &'a EmittableIndexedOwnerBorrow,
) -> Result<&'a ReferenceBindingId, String> {
    let mut root = indexed_inventory_root(&frame.plan, &borrow.owner);
    for step in &borrow.prefix {
        let child = frame.children.get(root).and_then(|children| children.get(&(step.row.clone(), step.field.clone())))
            .ok_or("indexed child borrow lost an enclosing allocation")?;
        if !child.matches(layout, &step.element) {
            return Err("indexed child borrow changed an enclosing address domain".into());
        }
        root = child.subtree.as_ref().ok_or("indexed child borrow lost its checked descendants")?;
    }
    Ok(root)
}

fn borrow_child<'ctx>(
    frame: &ProjectedOwnerEmitter<'ctx>, layout: ScalarTargetLayout, borrow: &EmittableIndexedOwnerBorrow,
) -> Result<IndexedChild<'ctx>, String> {
    let root = borrow_parent(frame, layout, borrow)?;
    frame.children.get(root).and_then(|children| children.get(&(borrow.row.clone(), borrow.field.clone())))
        .cloned().ok_or_else(|| "indexed child borrow lacks its live backing".into())
}

pub(super) fn capture_indexed_address<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, expression: &ScalarExpression,
) -> Result<Option<PointerValue<'ctx>>, String> {
    let Some(frame) = state.projected_owner.as_mut() else { return Ok(None); };
    let Some(nodes) = state.body_call_nodes else { return Ok(None); };
    let Some(ordinal) = nodes.expression_ordinal(expression) else { return Ok(None); };
    let Some(borrow) = frame.plan.indexed_borrows.get(&ordinal) else { return Ok(None); };
    let ScalarExpression::CheckedAddress { mutability, place, .. } = expression
        else { return Err("indexed child borrow lost its checked address".into()); };
    if *mutability != borrow.mode || !matches_borrow_path(nodes, place, borrow)
        || !frame.indexed_borrows.insert(ordinal)
    { return Err("indexed child borrow differs from its checked occurrence".into()); }
    let pair = borrow_child(frame, state.target_layout, borrow)?;
    let element = borrow.element.clone();
    let pair = pair.current(context, state)?;
    if !pair.matches(state.target_layout, &element) {
        return Err("indexed child borrow lost its allocation domain".into());
    }
    Ok(Some(pair.backing))
}

pub(super) fn capture_index<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, place: &crate::ScalarPlace,
    element: &ScalarType,
) -> Result<Option<ProjectedArrayPair<'ctx>>, String> {
    let Some(frame) = state.projected_owner.as_mut() else { return Ok(None); };
    let nodes = state.body_call_nodes.ok_or("projected index lacks canonical nodes")?;
    let Some(ordinal) = nodes.place_ordinal(place) else { return Ok(None); };
    if let Some(indexed) = frame.indexed_result(ordinal) {
        let joined = frame.plan.checked_indexed_alternatives.is_some();
        let crate::ScalarPlace::Index { base, index, .. } = place
            else { return Err("indexed checked result lost its element selector".into()); };
        if !matches_borrow_path(nodes, base, &indexed.backing)
            || nodes.expression_ordinal(index) != Some(indexed.element_selector)
            || &indexed.backing.element != element || frame.indexed_return_base.is_some()
        { return Err("indexed checked result changed its original array occurrence".into()); }
        let child = borrow_child(frame, state.target_layout, &indexed.backing)?;
        if child.subtree.is_some() { return Err("checked element result would omit a nested owner".into()); }
        let flag = child.flag;
        let pair = child.current(context, state)?;
        if !pair.matches(state.target_layout, element) {
            return Err("indexed checked result changed its element domain".into());
        }
        let frame = state.projected_owner.as_mut().ok_or("missing indexed result owner")?;
        if joined {
            if !frame.indexed_return_arms.insert(ordinal) {
                return Err("duplicate authored indexed result arm".into());
            }
            let flag = flag.ok_or("selectable indexed result lost exact remaining-custody bit")?;
            set_indexed_live(context, state, flag, false)?;
            super::aggregate_transfer::publish_indexed_checked_choice(state, pair.backing())?;
        } else {
            frame.indexed_return_base = Some(pair.backing());
        }
        return Ok(Some(pair));
    }
    if let Some(read) = frame.plan.indexed_accesses.get(&ordinal) {
        let crate::ScalarPlace::Index { base, index, .. } = place else {
            return Err("indexed loan read lost its exact selector".into());
        };
        let crate::ScalarPlace::Dereference { pointer, .. } = base.as_ref() else {
            return Err("indexed loan read lost its checked reference".into());
        };
        let borrow = frame.plan.indexed_borrows.get(&read.address)
            .ok_or("indexed loan read did not preserve its issuance")?;
        if !frame.indexed_borrows.contains(&read.address) || element != &borrow.element
            || nodes.expression_ordinal(pointer) != Some(read.handle) || nodes.expression_ordinal(index) != Some(read.selector)
            || nodes.lexical_expression_binding(pointer) != Some(&read.binding) || !frame.indexed_accesses.insert(ordinal)
        { return Err("indexed loan read does not match its checked occurrence".into()); }
        let pair = borrow_child(frame, state.target_layout, borrow)?;
        let pair = pair.current(context, state)?;
        if !pair.matches(state.target_layout, element) {
            return Err("indexed loan read lost its allocation domain".into());
        }
        return Ok(Some(pair));
    }
    let Some(access) = frame.plan.accesses.get(&ordinal) else { return Ok(None); };
    let crate::ScalarPlace::Index { base, index, .. } = place else { return Err("projected index changed place shape".into()); };
    if frame.plan.elements.get(&access.field) != Some(element)
        || nodes.expression_ordinal(index) != Some(access.selector) || !frame.accesses.insert(ordinal)
    { return Err("projected index differs from its prepared type or selector".into()); }
    if access.detached {
        if !matches!(base.as_ref(), crate::ScalarPlace::Name { .. })
            || !matches!(nodes.named_place_root(base), Some(crate::scalar::control::NamedPlaceRootIdentity::Lexical(owner))
                if owner == &access.owner)
        { return Err("detached index changed its prepared lexical owner".into()); }
        let entry = frame.generated.get(&access.owner).ok_or("detached index lost its exact pair")?;
        if state.runtime_array_owners.get(&entry.name) != Some(&true)
            || state.storage.get(&entry.name).is_none_or(|(base, _)| base != &entry.pair.backing)
            || !entry.pair.matches(state.target_layout, element)
        { return Err("detached index lost its live construction".into()); }
        return Ok(Some(entry.pair.clone()));
    }
    let crate::ScalarPlace::Field { base: owner, field: ScalarFieldReference::Resolved(field), .. } = base.as_ref()
        else { return Err("projected index lost its checked field".into()); };
    if field != &access.field
        || !matches!(nodes.named_place_root(owner), Some(crate::scalar::control::NamedPlaceRootIdentity::Lexical(owner)) if owner == &access.owner)
    { return Err("projected index differs from its prepared owner or field".into()); }
    let key = (access.owner.clone(), field.clone());
    let frame = state.projected_owner.take().expect("selected projected index");
    if frame.vacant.contains(&key) { return Err("projected index observed a moved field".into()); }
    let slot = frame.fields.get(&key)
        .ok_or("projected index lacks its live field slot")?;
    let pair = slot.current(context, state)?;
    state.projected_owner = Some(frame);
    Ok(Some(pair))
}

pub(super) fn exact_indexed_loan_copy_field(
    state: &EmitState<'_, '_>, leaf: usize, prefix: usize, field: &ScalarStructFieldId,
) -> bool {
    state.projected_owner.as_ref().and_then(|frame| frame.plan.indexed_accesses.get(&prefix))
        .and_then(|access| access.field.as_ref())
        .is_some_and(|(actual_leaf, actual_field)| *actual_leaf == leaf && actual_field == field)
}

pub(super) fn is_indexed_call(state: &EmitState<'_, '_>, call: usize) -> bool {
    state.projected_owner.as_ref().and_then(|frame| frame.plan.borrows.get(&call))
        .is_some_and(|borrow| borrow.indexed.is_some())
}

pub(super) fn capture_borrow<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, call: usize,
    place: &crate::ScalarPlace, element: &ScalarType, declaration: wosy_syntax::ByteSpan,
) -> Result<ProjectedArrayPair<'ctx>, String> {
    let nodes = state.body_call_nodes.ok_or("projected loan lacks its authored occurrence")?;
    let mut frame = state.projected_owner.take().ok_or("projected loan lacks closed owner")?;
    let loan = frame.plan.borrows.get(&call).ok_or("unplanned projected loan")?;
    if let Some(reborrow) = &loan.reborrow {
        let crate::ScalarPlace::Dereference { pointer, .. } = place
        else { return Err("projected call reborrow lost its dereference".into()); };
        let ScalarExpression::Name { name, .. } = pointer.as_ref()
        else { return Err("projected call reborrow lost its lexical reference".into()); };
        let indexed = loan.indexed.as_ref().ok_or("projected call reborrow lost its indexed parent")?;
        if loan.call != call || loan.owner.declaration_span != declaration || loan.field != indexed.field
            || &indexed.element != element || nodes.place_ordinal(place) != Some(loan.place)
            || nodes.expression_ordinal(pointer) != Some(reborrow.pointer)
            || nodes.lexical_expression_binding(pointer) != Some(&reborrow.holder)
            || !matches!(nodes.checked_place_type(place), Some(ScalarType::RuntimeArray { element: actual, .. })
                if actual.as_ref() == element)
            || !matches!(state.storage.get(name), Some((_, ScalarType::CheckedReference {
                mutability, inner,
            })) if *mutability == indexed.mode && matches!(inner.as_ref(), ScalarType::RuntimeArray { element: actual, .. } if actual.as_ref() == element))
            || !frame.indexed_borrows.contains(&indexed.address) || !frame.borrows.insert(call)
        { return Err("projected call reborrow changed its authenticated lexical parent".into()); }
        let pair = borrow_child(&frame, state.target_layout, indexed)?.current(context, state)?;
        if !pair.matches(state.target_layout, element) {
            return Err("projected call reborrow changed the original address domain".into());
        }
        state.projected_owner = Some(frame);
        return Ok(pair);
    }
    let crate::ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(field), .. } = place
        else { return Err("projected loan lost its exact field".into()); };
    if loan.call != call || loan.field != *field || loan.owner.declaration_span != declaration
        || nodes.place_ordinal(place) != Some(loan.place)
        || !matches!(nodes.checked_place_type(place), Some(ScalarType::RuntimeArray { element: actual, .. })
            if actual.as_ref() == element)
        || !frame.borrows.insert(call)
    { return Err("projected loan differs from the approved checked occurrence".into()); }
    let pair = if let Some(indexed) = &loan.indexed {
        if indexed.place != loan.place || &indexed.element != element
            || !matches_borrow_path(nodes, place, indexed) || !frame.indexed_borrows.insert(indexed.address)
        { return Err("projected loan changed its exact indexed owner".into()); }
        borrow_child(&frame, state.target_layout, indexed)?.current(context, state)?
    } else {
        if frame.plan.elements.get(field) != Some(element)
            || !matches!(nodes.named_place_root(base), Some(crate::scalar::control::NamedPlaceRootIdentity::Lexical(owner)) if owner == &loan.owner)
        { return Err("projected loan changed its exact field owner".into()); }
        let key = (loan.owner.clone(), field.clone());
        if frame.vacant.contains(&key) { return Err("projected loan observed a moved field".into()); }
        let slot = frame.fields.get(&key).ok_or("projected loan lacks a live owner pair")?;
        slot.current(context, state)?
    };
    if !pair.matches(state.target_layout, element) { return Err("projected loan changed signed extent domain".into()); }
    state.projected_owner = Some(frame);
    Ok(pair)
}

pub(super) fn capture_return<'ctx>(
    _context: &'ctx Context, state: &mut EmitState<'ctx, '_>, block: &ScalarBlock,
    result: &EmitValue<'ctx>, outputs: &crate::ScalarOutputSequence,
) -> Result<ProjectedArrayPair<'ctx>, String> {
    let nodes = state.body_call_nodes.ok_or("projected descriptor return lacks authored occurrences")?;
    let mut frame = state.projected_owner.take().ok_or("projected descriptor return has no owner plan")?;
    let returned = frame.plan.returning.as_ref().ok_or("projected descriptor lacks a typed result")?;
    let element = frame.plan.elements.get(&returned.field).ok_or("projected return lacks element type")?;
    let mut expressions = block.final_expressions();
    let (expression, _) = expressions.next().ok_or("projected descriptor return lacks expression")?;
    if !nodes.is_root_block(block) || expressions.next().is_some()
        || nodes.expression_ordinal(expression) != Some(returned.ordinal)
        || nodes.lexical_expression_binding(expression) != Some(&returned.owner)
        || !matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
            ScalarType::RuntimeArray { element: actual, .. } if actual.as_ref() == element))
        || frame.returned
    { return Err("projected descriptor return changed its resolved output".into()); }
    let NamedPair { name, pair } = frame.generated.remove(&returned.owner)
        .ok_or("projected descriptor return lost its detached owner")?;
    let source = (returned.source.clone(), returned.field.clone());
    if !frame.vacant.remove(&source) || frame.fields.remove(&source).is_none()
        || !matches!(result, EmitValue::Basic(BasicValueEnum::PointerValue(backing)) if *backing == pair.backing)
        || !matches!(state.storage.get(&name), Some((backing, ScalarType::RuntimeArray { element: actual, .. }))
            if *backing == pair.backing && actual.as_ref() == element)
        || !pair.matches(state.target_layout, element)
        // emit_project_final_outputs has already recorded this exact lexical
        // owner's transfer; root cleanup must never free it a second time.
        || state.runtime_array_owners.get(&name) != Some(&false)
    { return Err("projected descriptor return did not carry its exact moved backing".into()); }
    frame.returned = true;
    state.projected_owner = Some(frame);
    Ok(pair)
}

pub(super) fn record_return_sidecar_type<'ctx>(
    context: &'ctx Context, fields: &BTreeSet<ScalarStructFieldId>,
) -> inkwell::types::StructType<'ctx> {
    let pair = super::aggregate_transfer::array_descriptor_type(context);
    context.struct_type(&fields.iter().map(|_| pair.into()).collect::<Vec<BasicTypeEnum<'ctx>>>(), false)
}

pub(super) fn publish_record_return<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, block: &ScalarBlock,
    result: &EmitValue<'ctx>, outputs: &crate::ScalarOutputSequence, sidecar: PointerValue<'ctx>,
) -> Result<(), String> {
    let nodes = state.body_call_nodes.ok_or("owning record return lacks authored occurrences")?;
    let mut frame = state.projected_owner.take().ok_or("owning record return lacks a closed ownership plan")?;
    let returned = frame.plan.returning_record.as_ref().ok_or("missing owning record result proof")?;
    let mut expressions = block.final_expressions();
    let (expression, _) = expressions.next().ok_or("missing owning record returned expression")?;
    let [output] = outputs.outputs.as_slice() else { return Err("owning record changed output arity".into()); };
    let ScalarType::Struct(structure) = &output.ty else { return Err("owning record changed nominal type".into()); };
    let stamp = frame.plan.record_return_stamp.as_ref().ok_or("owning record lost the output ABI stamp")?;
    if stamp.target != state.target_layout || &stamp.nominal != structure
        || !stamp.lanes.keys().eq(returned.fields.iter())
        || stamp.lanes.iter().any(|(field, element)| frame.plan.elements.get(field) != Some(element))
    { return Err("owning record output descriptor stamp changed at emission".into()); }
    if !nodes.is_root_block(block) || expressions.next().is_some() || frame.returned
        || nodes.expression_ordinal(expression) != Some(returned.ordinal)
        || returned.fields.is_empty() || returned.fields.iter().any(|field| &field.structure != structure)
    { return Err("owning record return changed its exact output".into()); }
    if let [movement] = returned.movements.as_slice() {
        if movement.scope_exit.is_some() || !frame.record_return_arms.is_empty() {
            return Err("direct record return changed its exact scope".into());
        }
        if movement.formal_call.is_some() {
            let at = returned.ordinal;
            let owner = movement.owner.clone();
            forward_record_result(context, state, &mut frame, at, result, sidecar, &owner)?;
        } else {
            let owner = movement.owner.clone();
            let fields = returned.fields.clone();
            write_record_return_sidecar(context, state, &mut frame, expression, result, sidecar, &owner, &fields)?;
        }
    } else if !matches!(expression, ScalarExpression::If { .. })
        || !matches!(result, EmitValue::Basic(BasicValueEnum::PointerValue(_)))
        || returned.movements.len() != 2 || frame.record_return_arms.len() != 2
        || returned.movements.iter().any(|arm| arm.scope_exit.is_none() || !frame.record_return_arms.contains(&arm.ordinal))
    { return Err("owning record return lost an exact conditional arm".into()); }
    frame.returned = true;
    state.projected_owner = Some(frame);
    Ok(())
}

pub(super) fn publish_local_record_arm<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, block: &ScalarBlock, result: &EmitValue<'ctx>,
) -> Result<(), String> {
    let Some(nodes) = state.body_call_nodes else { return Ok(()); };
    let mut outputs = block.final_expressions();
    let Some((expression, _)) = outputs.next() else { return Ok(()); };
    let Some(ordinal) = nodes.expression_ordinal(expression) else { return Ok(()); };
    let Some(events) = state.projected_owner.as_ref()
        .and_then(|frame| frame.selected_record_arms.get(&ordinal)).cloned() else { return Ok(()); };
    let ScalarExpression::Name { name, .. } = expression
    else { return Err("selected local record arm no longer moves a named owner".into()); };
    let mut frame = state.projected_owner.take().ok_or("selected local record lost its owner frame")?;
    if outputs.next().is_some() || !frame.used_selected_record_arms.insert(ordinal) {
        return Err("selected local record arm changed arity or published twice".into());
    }
    for event in events {
        let owner = &event.from;
        let field = &event.field;
        if nodes.lexical_expression_binding(expression) != Some(owner)
            || !matches!(state.storage.get(name), Some((base, ScalarType::Struct(actual)))
                if actual == &field.structure
                    && matches!(result, EmitValue::Basic(BasicValueEnum::PointerValue(value)) if value == base))
        { return Err("selected local record arm changed its exact moved owner".into()); }
        let original = (owner.clone(), field.clone());
        if frame.vacant.contains(&original) || frame.plan.indexed_carrier_roots.contains_key(&original) {
            return Err("selected local record arm has an unproved owner lane".into());
        }
        let pair = frame.fields.remove(&original).ok_or("selected local record lost its original owned pair")?
            .current(context, state)?;
        let destination = (event.destination, event.field);
        if event.complement.is_some() || event.conditional_cleanup {
            publish_record_cleanup(context, state, &mut frame, (event.cleanup_block, Some(destination.0.clone()), destination.1.clone()),
                &event.element, event.complement, event.conditional_cleanup)?;
        }
        let slot = match frame.selected_record_slots.entry(destination) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(entry) =>
                entry.insert(ProjectedPairSlot::reserve(context, state, state.target_layout, &event.element)?),
        };
        slot.publish(context, state, pair)?;
    }
    state.projected_owner = Some(frame);
    Ok(())
}

fn publish_record_cleanup<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, frame: &mut ProjectedOwnerEmitter<'ctx>,
    receipt: (Option<usize>, Option<ReferenceBindingId>, ScalarStructFieldId), element: &ScalarType,
    complement: Option<ReferenceBindingId>, conditional: bool,
) -> Result<(), String> {
    let field = receipt.2.clone();
    let (slot, presence) = match frame.selected_cleanup_slots.entry(receipt) {
        std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
        std::collections::btree_map::Entry::Vacant(entry) => {
            let presence = if conditional {
                Some(entry_alloca(state, context.bool_type().into(), "record_complement_present")?)
            } else { None };
            entry.insert((ProjectedPairSlot::reserve(context, state, state.target_layout, element)?, presence))
        }
    };
    if let Some(flag) = *presence {
        set_indexed_live(context, state, flag, complement.is_some())?;
    }
    if let Some(complement) = complement {
        let lane = (complement, field);
        if frame.vacant.contains(&lane) || frame.plan.indexed_carrier_roots.contains_key(&lane) {
            return Err("unselected record arm has an unproved cleanup lane".into());
        }
        let descriptor = frame.fields.remove(&lane).ok_or("unselected record lost its checked pair")?
            .current(context, state)?;
        slot.publish(context, state, descriptor)?;
    }
    Ok(())
}

pub(super) fn publish_record_return_arm<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, block: &ScalarBlock,
    result: &EmitValue<'ctx>, sidecar: PointerValue<'ctx>,
) -> Result<(), String> {
    let Some(nodes) = state.body_call_nodes else { return Ok(()); };
    if nodes.is_root_block(block) { return Ok(()); }
    let mut expressions = block.final_expressions();
    let Some((expression, _)) = expressions.next() else { return Ok(()); };
    let Some(at) = nodes.expression_ordinal(expression) else { return Ok(()); };
    let Some(returned) = state.projected_owner.as_ref().and_then(|frame| frame.plan.returning_record.as_ref()) else {
        return Ok(());
    };
    let Some(arm) = returned.movements.iter().find(|arm| arm.scope_exit.is_some() && arm.ordinal == at) else {
        return Ok(());
    };
    if expressions.next().is_some() { return Err("owning record arm changed its tail arity".into()); }
    let owner = arm.owner.clone();
    let formal = arm.formal_call.is_some();
    let cleanup = returned.complementary_cleanup(at).map(|(owner, conditional)| (owner.cloned(), conditional));
    let fields = returned.fields.clone();
    let mut frame = state.projected_owner.take().ok_or("record result arm lost its prepared ownership")?;
    if !frame.record_return_arms.insert(at) {
        return Err("owning record result arm published its backing twice".into());
    }
    if formal {
        forward_record_result(context, state, &mut frame, at, result, sidecar, &owner)?;
    } else {
        write_record_return_sidecar(context, state, &mut frame, expression, result, sidecar, &owner, &fields)?;
    }
    if let Some((complement, conditional)) = cleanup {
        for field in &fields {
            let element = frame.plan.elements.get(field).ok_or("unselected return lane lost its type")?.clone();
            publish_record_cleanup(context, state, &mut frame, (None, None, field.clone()),
                &element, complement.clone(), conditional)?;
        }
    }
    state.projected_owner = Some(frame);
    Ok(())
}

fn forward_record_result<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, frame: &mut ProjectedOwnerEmitter<'ctx>,
    at: usize, result: &EmitValue<'ctx>, sidecar: PointerValue<'ctx>, owner: &ReferenceBindingId,
) -> Result<(), String> {
    let stamp = frame.plan.record_return_stamp.as_ref().ok_or("owning record lost the output ABI stamp")?;
    let formal = frame.plan.formal_record_calls.get(&at)
        .ok_or("owning record formal return lacks authorized descriptor emission")?;
    let (physical, incoming) = frame.pending_records.remove(&at)
        .ok_or("owning record formal tail lost its staged result")?;
    if !formal.tail || &formal.stamp != stamp || &formal.owner != owner
        || !matches!(result, EmitValue::Basic(BasicValueEnum::PointerValue(actual)) if *actual == physical)
        || !frame.received_records.insert(at)
    { return Err("owning record formal tail changed its exact receipt".into()); }
    let fields = stamp.lanes.keys().cloned().collect();
    let packed = state.builder.build_load(record_return_sidecar_type(context, &fields),
        incoming, "formal_record_result").map_err(builder_error)?;
    state.builder.build_store(sidecar, packed).map_err(builder_error)?;
    Ok(())
}

fn write_record_return_sidecar<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, frame: &mut ProjectedOwnerEmitter<'ctx>,
    expression: &ScalarExpression, result: &EmitValue<'ctx>, sidecar: PointerValue<'ctx>,
    owner: &ReferenceBindingId, fields: &BTreeSet<ScalarStructFieldId>,
) -> Result<(), String> {
    let nodes = state.body_call_nodes.ok_or("owning record return lacks authored occurrences")?;
    let ScalarExpression::Name { name, .. } = expression else { return Err("owning record returned a different expression".into()); };
    let structure = &fields.first().ok_or("owning record has no fields to transfer")?.structure;
    if nodes.lexical_expression_binding(expression) != Some(owner)
        || !matches!(state.storage.get(name), Some((base, ScalarType::Struct(actual))) if actual == structure
            && matches!(result, EmitValue::Basic(BasicValueEnum::PointerValue(value)) if value == base))
    { return Err("owning record return changed its exact moved declaration".into()); }
    let packed = take_record_descriptors(context, state, frame, owner, fields)?;
    state.builder.build_store(sidecar, packed).map_err(builder_error)?;
    Ok(())
}

// Consume existing descriptors; a nominal record does not create new backing.
// The caller must already have authenticated the exact whole-owner move.
fn take_record_descriptors<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, frame: &mut ProjectedOwnerEmitter<'ctx>,
    owner: &ReferenceBindingId, fields: &BTreeSet<ScalarStructFieldId>,
) -> Result<StructValue<'ctx>, String> {
    let descriptor = super::aggregate_transfer::array_descriptor_type(context);
    let mut packed = record_return_sidecar_type(context, fields).get_undef();
    for (index, field) in fields.iter().enumerate() {
        let key = (owner.clone(), field.clone());
        if frame.vacant.contains(&key) || frame.plan.indexed_carrier_roots.contains_key(&key) {
            return Err("owning record result includes a lane outside its proved inventory".into());
        }
        let element = frame.plan.elements.get(field).ok_or("owning record result lost its field type")?;
        let pair = frame.fields.remove(&key).ok_or("owning record result lost the transferred field")?
            .current(context, state)?;
        if !pair.matches(state.target_layout, element) {
            return Err("owning record result changed its construction domain".into());
        }
        let value = state.builder.build_insert_value(descriptor.get_undef(), pair.backing(), 0, "record_return_backing")
            .map_err(builder_error)?.into_struct_value();
        let value = state.builder.build_insert_value(value, pair.extent(), 1, "record_return_extent")
            .map_err(builder_error)?.into_struct_value();
        let index = u32::try_from(index).map_err(|_| "owning record sidecar index nonrepresentable")?;
        packed = state.builder.build_insert_value(packed, value, index, "record_return_lane")
            .map_err(builder_error)?.into_struct_value();
    }
    Ok(packed)
}

pub(super) fn formal_record_stamp(
    state: &EmitState<'_, '_>, expression: &ScalarExpression,
) -> Option<crate::scalar::control::RecordDescriptorStamp> {
    let ordinal = state.body_call_nodes?.expression_ordinal(expression)?;
    Some(state.projected_owner.as_ref()?.plan.formal_record_calls.get(&ordinal)?.stamp.clone())
}

pub(super) fn take_formal_record_argument<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, call: usize,
    argument: &ScalarExpression, value: BasicValueEnum<'ctx>,
) -> Result<StructValue<'ctx>, String> {
    let nodes = state.body_call_nodes.ok_or("owning record formal lacks authored nodes")?;
    let mut frame = state.projected_owner.take().ok_or("owning record formal lacks caller frame")?;
    let formal = frame.plan.formal_record_calls.get(&call).ok_or("owning record formal is not sealed")?.clone();
    let ScalarExpression::Name { name, .. } = argument else { return Err("owning record argument is not a whole name".into()); };
    if nodes.lexical_expression_binding(argument) != Some(&formal.owner)
        || !matches!(state.storage.get(name), Some((base, ScalarType::Struct(actual))) if actual == &formal.stamp.nominal
            && matches!(value, BasicValueEnum::PointerValue(pointer) if pointer == *base))
    { return Err("owning record formal changed the moved binding".into()); }
    let fields = formal.stamp.lanes.keys().cloned().collect();
    let descriptors = take_record_descriptors(context, state, &mut frame, &formal.owner, &fields)?;
    state.projected_owner = Some(frame);
    Ok(descriptors)
}

pub(super) fn reserve_record_input<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, expression: &ScalarExpression, output: &ScalarType,
) -> Result<Option<(usize, PointerValue<'ctx>)>, String> {
    let Some(frame) = state.projected_owner.as_ref() else { return Ok(None); };
    let Some(call) = state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(expression)) else { return Ok(None); };
    let Some(fields) = frame.record_calls.get(&call) else { return Ok(None); };
    let stamp = frame.plan.record_call_stamps.get(&call).ok_or("owning record call lost the input ABI stamp")?;
    if fields.is_empty() || stamp.target != state.target_layout
        || !matches!(output, ScalarType::Struct(nominal) if nominal == &stamp.nominal)
        || !stamp.lanes.keys().eq(fields.iter())
        || stamp.lanes.iter().any(|(field, element)| frame.plan.elements.get(field) != Some(element))
    { return Err("owning record call descriptor stamp changed at emission".into()); }
    let slot = entry_alloca(state, record_return_sidecar_type(context, fields).into(), "owning_record_sidecar")?;
    Ok(Some((call, slot)))
}

pub(super) fn stage_record_input<'ctx>(
    state: &mut EmitState<'ctx, '_>, call: usize, physical: PointerValue<'ctx>, sidecar: PointerValue<'ctx>,
) -> Result<(), String> {
    let frame = state.projected_owner.as_mut().ok_or("missing owning record caller frame")?;
    if !frame.record_calls.contains_key(&call) || frame.pending_records.insert(call, (physical, sidecar)).is_some() {
        return Err("owning record result duplicated or changed occurrence".into());
    }
    Ok(())
}

pub(super) fn bind_record_input<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, binding: &crate::ScalarBinding, value: &EmitValue<'ctx>,
) -> Result<bool, String> {
    let Some(frame) = state.projected_owner.as_ref() else { return Ok(false); };
    let Some(nodes) = state.body_call_nodes else { return Ok(false); };
    let Some((block, item)) = nodes.binding_position(binding) else { return Ok(false); };
    let Some((owner, call, fields)) = frame.plan.received_record_fields.get(&(block, item, 0)).cloned() else { return Ok(false); };
    let [receiver] = binding.receivers.as_slice() else { return Err("owning record changed receiver arity".into()); };
    let ScalarType::Struct(structure) = &receiver.ty else { return Err("owning record receiver lost its nominal identity".into()); };
    let (physical, sidecar) = frame.pending_records.get(&call).copied().ok_or("owning record binding lacks call receipt")?;
    if receiver.name_span != owner.declaration_span || nodes.expression_ordinal(&binding.value) != Some(call)
        || !matches!(value, EmitValue::Basic(BasicValueEnum::PointerValue(actual)) if *actual == physical)
        || fields.keys().any(|field| &field.structure != structure)
        || frame.received_records.contains(&call)
    { return Err("owning record changed its exact receipt destination".into()); }
    let shape: BTreeSet<_> = fields.keys().cloned().collect();
    let raw = state.builder.build_load(record_return_sidecar_type(context, &shape), sidecar, "owned_record_descriptor")
        .map_err(builder_error)?.into_struct_value();
    let slots = unpack_record_descriptors(context, state, &owner, fields, raw)?;
    let frame = state.projected_owner.as_mut().ok_or("owning record lost its receipt frame")?;
    for (key, slot) in slots {
        if frame.fields.insert(key, slot).is_some() { return Err("owning record receipt overwrote a live field".into()); }
    }
    frame.pending_records.remove(&call);
    frame.received_records.insert(call);
    state.storage.insert(receiver.name.clone(), (physical, receiver.ty.clone()));
    Ok(true)
}

// Decode the same ordered, by-value descriptor aggregate that the return
// sidecar stores. A future formal cannot install a pointer to a caller slot.
fn unpack_record_descriptors<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, owner: &ReferenceBindingId,
    fields: BTreeMap<ScalarStructFieldId, ScalarType>, raw: StructValue<'ctx>,
) -> Result<BTreeMap<(ReferenceBindingId, ScalarStructFieldId), ProjectedPairSlot<'ctx>>, String> {
    let shape = fields.keys().cloned().collect();
    if fields.is_empty() || raw.get_type() != record_return_sidecar_type(context, &shape) {
        return Err("owning record receipt changed its descriptor shape".into());
    }
    let mut slots = BTreeMap::new();
    for (index, (field, element)) in fields.into_iter().enumerate() {
        let index = u32::try_from(index).map_err(|_| "owning record sidecar index nonrepresentable")?;
        let tuple = state.builder.build_extract_value(raw, index, "owned_record_field")
            .map_err(builder_error)?.into_struct_value();
        let slot = ProjectedPairSlot::reserve(context, state, state.target_layout, &element)?;
        let pair = slot.unpack(state, tuple)?;
        slot.publish(context, state, pair)?;
        slots.insert((owner.clone(), field), slot);
    }
    Ok(slots)
}

pub(super) fn expected_tree_input(
    state: &EmitState<'_, '_>, occurrence: usize,
) -> Result<crate::scalar::control::projected_tree::IndexedTreeInput, String> {
    state.projected_owner.as_ref().and_then(|frame| frame.plan.received_trees.get(&occurrence))
        .cloned().ok_or_else(|| "unsealed indexed tree result call".to_owned())
}

pub(super) fn expected_tree_formal(
    state: &EmitState<'_, '_>, formal: usize,
) -> Result<crate::scalar::control::projected_tree::IndexedTreeInput, String> {
    state.projected_owner.as_ref().and_then(|frame| frame.plan.formal_trees.get(&formal))
        .cloned().ok_or_else(|| "unsealed indexed tree owning formal".to_owned())
}

pub(super) fn stage_tree_input<'ctx>(
    state: &mut EmitState<'ctx, '_>, occurrence: usize, storage: PointerValue<'ctx>, pairs: Vec<IndexedTreeRecord<'ctx>>,
) -> Result<(), String> {
    let frame = state.projected_owner.as_mut().ok_or("missing indexed tree caller frame")?;
    if !frame.plan.received_trees.contains_key(&occurrence)
        || frame.pending_trees.insert(occurrence, pairs).is_some()
    { return Err("duplicate indexed tree output receipt".into()); }
    let key = IndexedTreeInputKey::Call(occurrence);
    if frame.plan.tree_handoff_inputs.contains(&key)
        && frame.handoff_sidecars.insert(key, storage).is_some()
    { return Err("duplicate indexed tree outgoing sidecar".into()); }
    Ok(())
}

pub(super) fn bind_tree_input<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, binding: &crate::ScalarBinding, value: &EmitValue<'ctx>,
) -> Result<bool, String> {
    let Some(nodes) = state.body_call_nodes else { return Ok(false); };
    let Some(call) = nodes.expression_ordinal(&binding.value) else { return Ok(false); };
    let Some(input) = state.projected_owner.as_ref().and_then(|frame| frame.plan.received_trees.get(&call)).cloned()
        else { return Ok(false); };
    let [receiver] = binding.receivers.as_slice() else { return Err("indexed tree has wrong receiver arity".into()); };
    if receiver.name_span != input.owner.declaration_span
        || !matches!(&receiver.ty, ScalarType::RuntimeArray { element, .. } if element.as_ref() == &input.shape.root_element)
    { return Err("indexed tree changed its exact destination declaration".into()); }
    let frame = state.projected_owner.as_mut().ok_or("missing indexed tree binding frame")?;
    let pairs = frame.pending_trees.remove(&call).ok_or("indexed tree binding lacks call receipt")?;
    if !frame.received_trees.insert(call) { return Err("duplicate indexed tree binding occurrence".into()); }
    let EmitValue::Basic(BasicValueEnum::PointerValue(backing)) = value
        else { return Err("indexed tree binding lost its source pointer".into()); };
    install_tree_input(context, state, input, &receiver.name, &receiver.ty, *backing, pairs)?;
    Ok(true)
}

pub(super) fn bind_tree_formal<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, formal: usize,
    name: &str, ty: &ScalarType, backing: PointerValue<'ctx>, storage: PointerValue<'ctx>,
    input: crate::scalar::control::projected_tree::IndexedTreeInput,
    pairs: Vec<IndexedTreeRecord<'ctx>>,
) -> Result<(), String> {
    let frame = state.projected_owner.as_mut().ok_or("missing indexed tree formal frame")?;
    if !matches!(input.origin, crate::scalar::control::projected_tree::IndexedTreeInputOrigin::Formal(slot) if slot == formal)
        || !matches!(ty, ScalarType::RuntimeArray { element, .. } if element.as_ref() == &input.shape.root_element)
        || !frame.tree_formals.insert(formal)
    { return Err("indexed tree input changed its typed formal".into()); }
    let key = IndexedTreeInputKey::Formal(formal);
    if frame.plan.tree_handoff_inputs.contains(&key)
        && frame.handoff_sidecars.insert(key, storage).is_some()
    { return Err("duplicate indexed tree outgoing formal sidecar".into()); }
    install_tree_input(context, state, input, name, ty, backing, pairs)
}

fn install_tree_input<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
    input: crate::scalar::control::projected_tree::IndexedTreeInput,
    name: &str, ty: &ScalarType, backing: PointerValue<'ctx>, pairs: Vec<IndexedTreeRecord<'ctx>>,
) -> Result<(), String> {
    let mut flags = BTreeMap::new();
    {
        let plan = &state.projected_owner.as_ref().ok_or("missing indexed tree binding frame")?.plan;
        for (slot, node) in input.shape.nodes.iter().enumerate() {
            let parent = match node.parent {
                Some(parent) if parent < slot => input.subtree_identity(parent).ok_or("invalid indexed subtree identity")?,
                Some(_) => return Err("unordered indexed tree child receipt".into()),
                None => input.owner.clone(),
            };
            if plan.conditional_children.contains_key(&(parent, node.row.clone(), node.field.clone())) {
                flags.insert(slot, entry_alloca(state, context.bool_type().into(), "tree_received_live_flag")?);
            }
        }
    }
    let root_live = if state.projected_owner.as_ref().is_some_and(|frame|
        frame.plan.conditional_root_releases.contains(&input.owner))
    {
        let flag = entry_alloca(state, context.bool_type().into(), "tree_received_root_live")?;
        set_indexed_live(context, state, flag, true)?;
        Some(flag)
    } else { None };
    let frame = state.projected_owner.as_mut().ok_or("missing indexed tree binding frame")?;
    if root_live.is_some_and(|flag| frame.live_roots.insert(input.owner.clone(), flag).is_some()) {
        return Err("duplicate conditional received tree owner".into());
    }
    let mut pairs = pairs.into_iter();
    let IndexedTreeRecord { pair: root, .. } = pairs.next().ok_or("indexed tree binding lacks root descriptor")?;
    if backing != root.backing() || !root.matches(state.target_layout, &input.shape.root_element)
        || frame.children.insert(input.owner.clone(), BTreeMap::new()).is_some()
    { return Err("indexed tree root is not the exact received allocation".into()); }
    let parents: BTreeSet<_> = input.shape.nodes.iter().filter_map(|node| node.parent).collect();
    for (slot, node) in input.shape.nodes.iter().enumerate() {
        let IndexedTreeRecord { pair, live } = pairs.next().ok_or("indexed tree binding omitted a child descriptor")?;
        if !pair.matches(state.target_layout, &node.element) {
            return Err("indexed tree child did not retain its exact address domain".into());
        }
        let parent = match node.parent {
            Some(parent) if parent < slot => input.subtree_identity(parent).ok_or("invalid indexed subtree identity")?,
            Some(_) => return Err("unordered indexed tree child receipt".into()),
            None => input.owner.clone(),
        };
        let subtree = if parents.contains(&slot) {
            let child = input.subtree_identity(slot).ok_or("invalid indexed subtree identity")?;
            if frame.children.insert(child.clone(), BTreeMap::new()).is_some() {
                return Err("duplicate indexed subtree result".into());
            }
            Some(child)
        } else { None };
        let flag = flags.get(&slot).copied();
        if let Some(flag) = flag { state.builder.build_store(flag, live).map_err(builder_error)?; }
        let siblings = frame.children.get_mut(&parent).ok_or("indexed tree binding lost parent")?;
        if siblings.insert((node.row.clone(), node.field.clone()), IndexedChild {
            subtree, storage: IndexedChildStorage::Dominating(pair), flag,
        }).is_some() { return Err("duplicate indexed tree sibling result".into()); }
    }
    if pairs.next().is_some() {
        return Err("indexed tree binding has extra child receipts".into());
    }
    state.storage.insert(name.into(), (root.backing(), ty.clone()));
    install_runtime_array_binding_owner(state, name, true, true, None);
    let frame = state.projected_owner.as_mut().ok_or("missing indexed tree binding frame")?;
    if frame.generated.insert(input.owner, NamedPair { name: name.into(), pair: root }).is_some() {
        return Err("duplicate exact indexed tree root binding".into());
    }
    Ok(())
}

pub(super) fn inline_tree_output_abi<'a>(
    state: &'a EmitState<'_, '_>,
) -> Option<&'a crate::scalar::control::projected_tree::IndexedTreeAbiProjection> {
    state.projected_owner.as_ref()?.plan.inline_tree_abi.as_ref()
}

pub(super) fn tree_output_has_conditional_children(state: &EmitState<'_, '_>) -> Option<bool> {
    state.projected_owner.as_ref()?.plan.returning_tree.as_ref()
        .map(|(_, _, shape)| shape.has_conditional_children())
}

pub(super) fn move_indexed_tree_out<'ctx>(
    state: &mut EmitState<'ctx, '_>, block: &ScalarBlock, result: &EmitValue<'ctx>, outputs: &crate::ScalarOutputSequence,
    context: &'ctx Context,
) -> Result<Vec<IndexedTreeRecord<'ctx>>, String> {
    let nodes = state.body_call_nodes.ok_or("missing indexed tree result occurrences")?;
    let mut frame = state.projected_owner.take().ok_or("missing indexed tree result frame")?;
    let (owner, occurrence, shape) = frame.plan.returning_tree.as_ref().ok_or("missing exact indexed tree result")?.clone();
    let mut authored = block.final_expressions();
    let Some((expression, _)) = authored.next() else { return Err("missing indexed tree result expression".into()); };
    if frame.returned || !nodes.is_root_block(block) || authored.next().is_some()
        || nodes.expression_ordinal(expression) != Some(occurrence)
        || nodes.lexical_expression_binding(expression) != Some(&owner)
        || !matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
            ScalarType::RuntimeArray { element, .. } if element.as_ref() == &shape.root_element))
    { return Err("indexed tree result changed its authored root move".into()); }
    let NamedPair { name, pair } = frame.generated.remove(&owner).ok_or("missing original indexed tree backing")?;
    if state.runtime_array_owners.get(&name) != Some(&false)
        || !matches!(result, EmitValue::Basic(BasicValueEnum::PointerValue(pointer)) if *pointer == pair.backing())
        || !pair.matches(state.target_layout, &shape.root_element)
    { return Err("indexed tree result did not move its original root".into()); }
    let root = indexed_inventory_root(&frame.plan, &owner).clone();
    let mut parents = Vec::<Option<ReferenceBindingId>>::new();
    let live = context.bool_type().const_all_ones();
    let mut pairs = vec![IndexedTreeRecord { pair, live }];
    for node in &shape.nodes {
        let parent = match node.parent {
            Some(slot) => parents.get(slot).and_then(Option::as_ref).ok_or("indexed result lost ancestor")?,
            None => &root,
        };
        let child = frame.children.get_mut(parent).and_then(|rows| rows.remove(&(node.row.clone(), node.field.clone())))
            .ok_or("indexed result omitted a live child")?;
        if !child.matches(state.target_layout, &node.element) {
            return Err("indexed result did not preserve the original child".into());
        }
        let present = match node.presence {
            IndexedChildPresence::Live => live,
            IndexedChildPresence::Conditional => {
                let flag = child.flag.ok_or("indexed tree conditional child lacks its original live state")?;
                state.builder.build_load(context.bool_type(), flag, "tree_child_present").map_err(builder_error)?.into_int_value()
            }
            IndexedChildPresence::Released => return Err("indexed tree result includes a retired child".into()),
        };
        pairs.push(IndexedTreeRecord { pair: child.current(context, state)?, live: present });
        parents.push(child.subtree);
    }
    for owner in std::iter::once(&root).chain(parents.iter().filter_map(Option::as_ref)) {
        if !frame.children.remove(owner).is_some_and(|children| children.is_empty()) {
            return Err("indexed result would leave an unstaged child".into());
        }
    }
    frame.returned = true;
    state.projected_owner = Some(frame);
    Ok(pairs)
}

pub(super) fn capture_indexed_null<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, expression: &crate::ScalarExpression,
) -> Result<(), String> {
    let Some(frame) = state.projected_owner.as_mut() else { return Ok(()); };
    let Some(choice) = &frame.plan.checked_indexed_alternatives else { return Ok(()); };
    let ordinal = state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(expression))
        .ok_or("null alternative lacks an authored occurrence")?;
    if !choice.nulls.contains(&ordinal) { return Ok(()); }
    if !frame.indexed_null_arms.insert(ordinal) {
        return Err("duplicate projected null alternative".into());
    }
    let null = context.ptr_type(inkwell::AddressSpace::default()).const_null();
    super::aggregate_transfer::publish_indexed_checked_choice(state, null)
}

pub(super) fn finish_indexed_checked_choice(
    state: &mut EmitState<'_, '_>, block: &ScalarBlock,
    result: &EmitValue<'_>, outputs: &crate::ScalarOutputSequence,
) -> Result<bool, String> {
    let Some(frame) = state.projected_owner.as_mut() else { return Ok(false); };
    let Some(choice) = &frame.plan.checked_indexed_alternatives else { return Ok(false); };
    let nodes = state.body_call_nodes.ok_or("missing exact authored checked join")?;
    let mut authored = block.final_expressions();
    let Some((expression, _)) = authored.next() else { return Err("missing checked join expression".into()); };
    let first = choice.places.first_key_value().and_then(|(&place, _)| choice.at_place(place));
    if frame.returned || !nodes.is_root_block(block) || authored.next().is_some()
        || nodes.expression_ordinal(expression) != Some(choice.ordinal)
        || !frame.indexed_return_arms.iter().eq(choice.places.keys()) || frame.indexed_null_arms != choice.nulls
        || !matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
            ScalarType::CheckedReference { inner, mutability }
                if first.is_some_and(|arm| inner.as_ref() == &arm.pointee && *mutability == arm.backing.mode)))
        || !matches!(result, EmitValue::Basic(BasicValueEnum::IntValue(_)))
    { return Err("checked return join lost an authored original backing alternative".into()); }
    frame.returned = true;
    Ok(true)
}

pub(super) fn capture_checked_return<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, block: &ScalarBlock,
    result: &EmitValue<'ctx>, outputs: &crate::ScalarOutputSequence,
) -> Result<PointerValue<'ctx>, String> {
    let nodes = state.body_call_nodes.ok_or("checked projected result lacks authored occurrences")?;
    let mut frame = state.projected_owner.take().ok_or("checked projected result has no owner plan")?;
    let returned = frame.plan.returning.as_ref().filter(|result| result.checked_reference)
        .ok_or("missing checked projected result receipt")?;
    let mut expressions = block.final_expressions();
    let Some((expression @ ScalarExpression::CheckedAddress { place, mutability: authored_mode, .. }, _)) = expressions.next()
        else { return Err("missing checked projected result expression".into()); };
    let place = nodes.place_ordinal(place).ok_or("checked projected result lacks its typed place")?;
    if let Some(indexed) = &returned.indexed {
        let terminal = indexed.member.as_ref().map_or(indexed.element_place, |(place, _)| *place);
        if frame.returned || expressions.next().is_some() || !nodes.is_root_block(block)
            || nodes.expression_ordinal(expression) != Some(returned.ordinal) || place != terminal
            || !matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
                ScalarType::CheckedReference { inner, mutability }
                    if inner.as_ref() == &indexed.pointee && *mutability == indexed.backing.mode && mutability == authored_mode))
            || !matches!(result, EmitValue::Basic(BasicValueEnum::IntValue(_)))
        { return Err("indexed checked result changed its authored signature".into()); }
        let root = borrow_parent(&frame, state.target_layout, &indexed.backing)?.clone();
        let leaf = (indexed.backing.row.clone(), indexed.backing.field.clone());
        let element = indexed.backing.element.clone();
        let child = frame.children.get_mut(&root).and_then(|children| children.remove(&leaf))
            .ok_or("indexed checked result lost its live original backing")?;
        if child.subtree.is_some() { return Err("indexed checked result omitted its descendants".into()); }
        if !child.matches(state.target_layout, &element) {
            return Err("indexed checked result changed its exact captured backing".into());
        }
        let backing = frame.indexed_return_base.take().ok_or("indexed checked result has no captured backing")?;
        frame.returned = true;
        state.projected_owner = Some(frame);
        return Ok(backing);
    }
    let access = frame.plan.accesses.get(&place).ok_or("checked projected result did not retain its extent")?;
    let element = frame.plan.elements.get(&returned.field).ok_or("checked projected result lacks its type")?;
    if frame.returned || expressions.next().is_some() || !nodes.is_root_block(block)
        || nodes.expression_ordinal(expression) != Some(returned.ordinal)
        || !frame.accesses.contains(&place) || access.owner != returned.owner || access.field != returned.field
        || !matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
            ScalarType::CheckedReference { inner, mutability }
                if inner.as_ref() == element && mutability == authored_mode))
        || !matches!(result, EmitValue::Basic(BasicValueEnum::IntValue(_)))
    { return Err("checked projected result changed its exact origin or output".into()); }
    let key = (returned.source.clone(), returned.field.clone());
    let pair = if access.detached {
        // The field was already moved into a local array binding. Transfer
        // that binding's live original allocation, not the vacant slot.
        let owner = returned.owner.clone();
        let element = element.clone();
        if returned.owner == returned.source || !frame.vacant.remove(&key) || frame.fields.remove(&key).is_none() {
            return Err("checked projected result lost its exact detached owner".into());
        }
        take_generated(state, &mut frame, &owner, &element)?
    } else {
        if returned.owner != returned.source || frame.vacant.contains(&key) {
            return Err("checked projected result is not the live original field".into());
        }
        frame.fields.remove(&key).ok_or("checked projected result lost its original backing slot")?.current(context, state)?
    };
    if !pair.matches(state.target_layout, &frame.plan.elements[&key.1]) {
        return Err("checked projected result changed its storage domain".into());
    }
    frame.returned = true;
    state.projected_owner = Some(frame);
    Ok(pair.backing())
}

pub(super) fn take_tree_handoff<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, handoff: &crate::scalar::control::projected_tree::IndexedTreeHandoff,
    arguments: &[BasicMetadataValueEnum<'ctx>],
) -> Result<Vec<PointerValue<'ctx>>, String> {
    let mut frame = state.projected_owner.take().ok_or("missing indexed tree handoff frame")?;
    if !frame.handed_off_trees.insert(handoff.call) {
        return Err("indexed tree was handed off twice".into());
    }
    let mut sidecars = Vec::with_capacity(handoff.lanes.len());
    for (&slot, lane) in &handoff.lanes {
        let conditional = frame.plan.conditional_handoff_inputs.get(&lane.input.owner) == Some(&lane.receipt);
        if indexed_root(&frame.plan, &lane.owner) != &lane.input.owner
            || frame.live_roots.contains_key(&lane.input.owner) != conditional
        { return Err("indexed tree handoff changed original custody".into()); }
        let root = if conditional {
            let NamedPair { name, pair } = frame.generated.get(&lane.owner).ok_or("conditional handoff lost its original backing")?;
            verify_generated_pair(state, name, pair, &lane.input.shape.root_element)?;
            set_indexed_live(context, state, frame.live_roots[&lane.input.owner], false)?;
            pair.clone()
        } else {
            take_generated(state, &mut frame, &lane.owner, &lane.input.shape.root_element)?
        };
        if !matches!(arguments.get(slot), Some(BasicMetadataValueEnum::PointerValue(pointer)) if *pointer == root.backing()) {
            return Err("indexed tree handoff used a different root argument".into());
        }
        let original = if conditional { frame.handoff_sidecars.get(&lane.receipt).copied() }
            else { frame.handoff_sidecars.remove(&lane.receipt) }
            .ok_or("indexed tree handoff lost its original sidecar")?;
        let needs_repack = lane.cohort_projection.is_some() || !lane.retired.is_empty() || (!lane.cohort_conditions.is_empty()
            && lane.forwarded_shape().nodes.iter().zip(&lane.input.shape.nodes)
                .any(|(out, old)| out.presence != old.presence));
        let sidecar = if needs_repack {
            let mut flags = BTreeMap::new();
            for &slot in &lane.retired {
                let node = lane.input.shape.nodes.get(slot).ok_or("invalid indexed handoff retirement slot")?;
                let root = match node.parent {
                    Some(parent) => lane.input.subtree_identity(parent).ok_or("indexed handoff retirement lost its ancestor")?,
                    None => lane.input.owner.clone(),
                };
                let flag = frame.children.get(&root).and_then(|children|
                    children.get(&(node.row.clone(), node.field.clone()))).and_then(|child| child.flag)
                    .ok_or("indexed handoff lost the exact runtime retirement bit")?;
                flags.insert(slot, flag);
            }
            super::projected_tree_transfer::repack_retired_children(context, state, original, lane, &flags)?
        } else { original };
        let mut parents = BTreeSet::from([lane.input.owner.clone()]);
        for parent in lane.input.shape.nodes.iter().filter_map(|node| node.parent) {
            parents.insert(lane.input.subtree_identity(parent).ok_or("nonrepresentable handoff subtree")?);
        }
        if !conditional {
            for parent in parents {
                frame.children.remove(&parent).ok_or("indexed tree handoff lost child inventory")?;
            }
        }
        sidecars.push(sidecar);
    }
    state.projected_owner = Some(frame);
    Ok(sidecars)
}

pub(super) fn release_root<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, block: &ScalarBlock,
) -> Result<(), String> {
    let Some(frame) = state.projected_owner.as_ref() else { return Ok(()); };
    let Some(nodes) = state.body_call_nodes else { return Ok(()); };
    let root_block = nodes.is_root_block(block);
    let received = !frame.plan.received_trees.is_empty() || !frame.plan.formal_trees.is_empty();
    let local = nodes.block_ordinal(block).and_then(|block| if received {
        frame.plan.received_block_releases.get(&block)
    } else {
        frame.plan.indexed_branch_releases.get(&block)
    });
    let block_ordinal = if root_block { None } else { nodes.block_ordinal(block) };
    let local_records = block_ordinal.and_then(|at| frame.plan.record_block_releases.get(&at));
    let complementary = frame.selected_cleanup_slots.keys().filter(|(scope, _, _)|
        *scope == block_ordinal && (root_block || block_ordinal.is_some())).cloned().collect::<Vec<_>>();
    if !root_block && local.is_none() && local_records.is_none() && complementary.is_empty() { return Ok(()); }
    let releases = if root_block { frame.plan.releases.clone() }
        else { local_records.cloned().unwrap_or_default() };
    let direct = if received || !root_block { local.cloned().unwrap_or_default() } else {
        frame.plan.indexed_plain_releases.iter().map(|(owner, element)| (owner.clone(), element.clone())).collect()
    };
    let mut frame = state.projected_owner.take().expect("projected root cleanup");
    if root_block {
        if !frame.fixed_arrays.keys().eq(frame.plan.fixed_array_releases.iter()) {
            return Err("fixed owning array cleanup differs from the prepared terminal owners".into());
        }
        for (_, inventory) in std::mem::take(&mut frame.fixed_arrays) {
            for child in inventory { release_pair(context, state, child)?; }
        }
    }
    for (owner, element) in direct {
        let root = indexed_root(&frame.plan, &owner);
        if let Some(key) = frame.plan.conditional_handoff_inputs.get(root) {
            frame.handoff_sidecars.remove(key).ok_or("conditional cleanup lost its alternate handoff sidecar")?;
        }
        let resume = if let Some(flag) = frame.live_roots.remove(root) {
            let active = state.builder.build_load(context.bool_type(), flag, "indexed_root_live")
                .map_err(builder_error)?.into_int_value();
            let function = state.builder.get_insert_block().and_then(|block| block.get_parent())
                .ok_or("indexed root cleanup lacks a function")?;
            let cleanup = context.append_basic_block(function, "indexed_root_cleanup");
            let resume = context.append_basic_block(function, "indexed_root_resume");
            state.builder.build_conditional_branch(active, cleanup, resume).map_err(builder_error)?;
            state.builder.position_at_end(cleanup);
            Some(resume)
        } else { None };
        let children = frame.children.remove(root).ok_or("ordinary indexed owner lost its child receipts")?;
        for ((index, field), child) in children {
            let key = (root.clone(), index, field);
            let presence = frame.plan.conditional_children.get(&key).or_else(|| frame.plan.branch_children.get(&key))
                .copied().unwrap_or(IndexedChildPresence::Live);
            retire_indexed_child_tree(context, state, &mut frame.children, &frame.plan, child, presence, false, None)?;
        }
        let pair = take_generated(state, &mut frame, &owner, &element)?;
        release_pair(context, state, pair)?;
        if let Some(resume) = resume {
            state.builder.build_unconditional_branch(resume).map_err(builder_error)?;
            state.builder.position_at_end(resume);
        }
    }
    for release in releases {
        let slot = frame.fields.remove(&release)
            .ok_or("root cleanup lacks a selected projected owner")?;
        let detached = frame.plan.detached_releases.get(&release).cloned();
        let empty = frame.plan.vacant_releases.contains(&release);
        let pair = match (frame.vacant.remove(&release), detached, empty) {
            (false, None, false) => {
                if let Some(root) = frame.plan.indexed_carrier_roots.get(&release) {
                    let children = frame.children.remove(root).ok_or("projected carrier lost its indexed children")?;
                    for ((index, field), child) in children {
                        let key = (root.clone(), index, field);
                        let presence = frame.plan.conditional_children.get(&key).or_else(|| frame.plan.branch_children.get(&key))
                            .copied().unwrap_or(IndexedChildPresence::Live);
                        retire_indexed_child_tree(context, state, &mut frame.children, &frame.plan, child, presence, false, None)?;
                    }
                }
                slot.current(context, state)?
            },
            (true, None, true) => continue,
            (true, Some(detached), false) => {
                let element = frame.plan.elements.get(&release.1)
                    .ok_or("detached retirement lacks its element type")?.clone();
                let root = indexed_root(&frame.plan, &detached);
                if let Some(children) = frame.children.remove(root) {
                    for ((index, field), child) in children {
                        let key = (root.clone(), index, field);
                        let presence = frame.plan.conditional_children.get(&key).or_else(|| frame.plan.branch_children.get(&key))
                            .copied().unwrap_or(IndexedChildPresence::Live);
                        retire_indexed_child_tree(context, state, &mut frame.children, &frame.plan, child, presence, false, None)?;
                    }
                }
                take_generated(state, &mut frame, &detached, &element)?
            }
            _ => return Err("projected cleanup disagrees with detached ownership".into()),
        };
        release_pair(context, state, pair)?;
    }
    for complement in complementary {
        let (slot, presence) = frame.selected_cleanup_slots.remove(&complement)
            .ok_or("record cleanup lost its exact scoped complement")?;
        // This bit records the authored arm, not a check of a pointer or
        // extent. The inactive arm does not have a descriptor to read.
        let resume = if let Some(flag) = presence {
            let active = state.builder.build_load(context.bool_type(), flag, "record_complement_live")
                .map_err(builder_error)?.into_int_value();
            let function = state.builder.get_insert_block().and_then(|block| block.get_parent())
                .ok_or("record complement cleanup lacks a function")?;
            let cleanup = context.append_basic_block(function, "record_complement_cleanup");
            let resume = context.append_basic_block(function, "record_complement_resume");
            state.builder.build_conditional_branch(active, cleanup, resume).map_err(builder_error)?;
            state.builder.position_at_end(cleanup);
            Some(resume)
        } else { None };
        let pair = slot.current(context, state)?;
        release_pair(context, state, pair)?;
        if let Some(resume) = resume {
            state.builder.build_unconditional_branch(resume).map_err(builder_error)?;
            state.builder.position_at_end(resume);
        }
    }
    if root_block { frame.released = true; }
    state.projected_owner = Some(frame);
    Ok(())
}
