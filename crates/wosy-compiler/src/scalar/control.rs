use std::collections::{BTreeMap, HashMap, HashSet};

use super::reference::{BlockOrdinal, OccurrenceMetadata, OccurrenceOrdinal, OccurrenceStructure};
use super::{
    ConcreteCallSelection, CoreOperationId, ScalarBinding, ScalarEnumId, ScalarItem,
    ScalarNamespaceBinding, ScalarOutputSequence, ScalarOverloadSelection, ScalarStructFieldId,
    ScalarType,
};
use wosy_syntax::{ByteSpan, SourceIdentity, SourceSpan};

mod initializer_call_nodes;
pub(super) mod fixed_owner;
pub(super) mod projected_extents;
pub(crate) mod projected_tree;
pub(crate) use projected_extents::{IndexedChildKey, IndexedChildPresence, ClosedProjectedOwner, EmittableProjectedBinding, EmittableProjectedBindingEvent, EmittableIndexedCheckedResult, EmittableIndexedOwnerBorrow, EmittableProjectedBorrow};

pub(crate) use super::reference::{
    DirectDestinationIdentity, NamedPlaceRootIdentity, PlainNameIdentity,
};
pub(crate) use initializer_call_nodes::AuthoredLexicalOccurrence;
pub(crate) use initializer_call_nodes::{
    BoundInitializerMember, CallableBodyCallNodes, InitializerCallNodes, InitializerFacts,
    InitializerFactsError,
};

#[derive(Clone, Copy)]
pub(super) enum ForwardInitialGraph {
    Branched,
    Linear,
}

pub(super) struct GuardedAllocationEdge {
    pub(super) condition: OccurrenceOrdinal,
    pub(super) binding: super::ReferenceBindingId,
    pub(super) present: super::CfgPointId,
    pub(super) absent: Option<super::CfgPointId>,
}

#[derive(Clone, Copy)]
pub(super) struct GuardedAllocationScope {
    pub(super) scope: super::ReferenceScopeId,
    pub(super) entry: super::CfgPointId,
    pub(super) exit: super::CfgPointId,
}

pub(super) struct GuardedAllocationBinding {
    pub(super) scope: super::ReferenceScopeId,
    pub(super) ty: ScalarType,
    pub(super) whole_copy: bool,
    pub(super) fixed_array_copy: bool,
    /// The entire nominal record is stored in its backing; no separate child ownership is required.
    pub(super) move_record_backing: bool,
    pub(super) runtime_literal_length: Option<u64>,
    pub(super) runtime_returned: bool,
    pub(super) discardable_literal: bool,
    pub(super) allocator_qualified: bool,
}

impl GuardedAllocationBinding {
    pub(super) fn moves_backing_to(&self, target: &ScalarType) -> bool {
        matches!((&self.ty, target), (ScalarType::RuntimeArray { element: from, .. }, ScalarType::RuntimeArray { element: into, .. }) if super::scalar_type_identity(from) == super::scalar_type_identity(into))
            || (self.move_record_backing && self.ty == *target)
    }
    pub(super) fn has_indexed_extent(&self) -> bool { self.runtime_returned || self.indexed_extent().is_some() }
    pub(super) fn has_runtime_extent(&self) -> bool { self.runtime_returned || self.runtime_literal_length.is_some() }
    pub(super) fn indexed_extent(&self) -> Option<u64> {
        match &self.ty {
            ScalarType::Array { length, .. } => Some(*length),
            ScalarType::RuntimeArray { .. } => self.runtime_literal_length,
            _ => None,
        }
    }
}

pub(super) struct LocalValueBorrow {
    pub(super) point: super::CfgPointId,
    pub(super) includes_fields: bool,
}

#[derive(Default)]
pub(crate) struct CallablePointFacts {
    pub(super) local_borrow: Option<Box<super::reference::local_borrow::Sealed>>,
    pub(super) evaluations: HashMap<OccurrenceOrdinal, super::CfgPointId>,
    pub(super) installs: HashMap<OccurrenceOrdinal, FrozenInstall>,
    pub(super) generated_array_extents: HashMap<super::CfgPointId, GeneratedArrayExtent>,
    pub(super) generated_array_bindings: HashMap<super::CfgPointId, super::CfgPointId>,
    pub(super) standard_projected_births: HashMap<super::CfgPointId, StandardProjectedBirth>,
    pub(super) projected_array_inputs: HashMap<super::CfgPointId, Vec<ProjectedArrayInput>>,
    pub(super) detached_projected_arrays: HashMap<super::ReferenceBindingId, (super::ReferenceBindingId, ScalarStructFieldId)>,
    pub(super) projected_array_accesses: HashMap<super::CfgPointId, ProjectedArrayAccess>,
    pub(super) projected_checked_result_addresses:
        HashMap<super::CfgPointId, (OccurrenceOrdinal, super::ReferenceOriginId)>,
    pub(super) indexed_tree_call_receivers:
        HashMap<super::ReferenceBindingId, (super::CfgPointId, OccurrenceOrdinal, ScalarType)>,
    // Private by-value formal nominations. They do not carry an extent or
    // receive the hidden input receipt until the caller cohort is closed.
    pub(super) indexed_tree_formals: HashMap<super::ReferenceBindingId, (usize, ScalarType)>,
    pub(super) indexed_checked_result_addresses:
        HashMap<super::CfgPointId, (IndexedOwnerBorrow, IndexedCheckedResultPlace)>,
    pub(super) indexed_result_nulls: HashMap<super::CfgPointId, OccurrenceOrdinal>,
    pub(super) indexed_owner_releases: HashMap<super::CfgPointId, IndexedOwnerRelease>,
    pub(super) indexed_owner_root_releases: HashMap<super::CfgPointId, IndexedOwnerRootRelease>,
    pub(super) deferred_indexed_owner_releases: Vec<(super::CfgPointId, bool)>,
    pub(super) deferred_indexed_owner_accesses: Vec<super::CfgPointId>,
    pub(super) indexed_owner_accesses: HashMap<super::CfgPointId, IndexedOwnerAccess>,
    pub(super) indexed_owner_origins: HashSet<super::ReferenceOriginId>,
    pub(super) indexed_owner_borrows: HashMap<super::CfgPointId, IndexedOwnerBorrow>,
    pub(super) indexed_owner_installs: HashMap<super::CfgPointId, IndexedOwnerInstall>,
    pub(super) indexed_populated_roots: HashSet<super::ReferenceBindingId>,
    pub(super) indexed_owner_moves: BTreeMap<super::ReferenceBindingId, IndexedOwnerMove>,
    pub(super) indexed_root_replacements: BTreeMap<super::CfgPointId, IndexedRootReplacement>,
    pub(super) indexed_carrier_roots: BTreeMap<(super::ReferenceBindingId, ScalarStructFieldId), super::ReferenceBindingId>,
    // Assignment candidates from typed moves, not a claim that every
    // predecessor holds this root. The closed flow checks each nomination.
    pub(super) indexed_carrier_installs: BTreeMap<super::CfgPointId, ((super::ReferenceBindingId, ScalarStructFieldId), Option<super::ReferenceBindingId>)>,
    pub(super) indexed_detached_roots: BTreeMap<super::ReferenceBindingId, super::ReferenceBindingId>,
    pub(super) carrier_scalar_members: BTreeMap<super::CfgPointId, (super::ReferenceBindingId, ScalarStructFieldId, OccurrenceOrdinal)>,
    // Direct primitive accesses before the original runtime allocation is
    // handed into an indexed child. No ownership moves through this slot.
    pub(super) local_indexed_scalar_accesses: BTreeMap<super::CfgPointId, LocalIndexedScalarAccess>,
    pub(super) definitions: HashMap<(BlockOrdinal, usize, usize), BindingDefinition>,
    // None is the explicit detached/unprepared transfer mode.
    pub(super) scope_exit_bindings: Option<HashMap<super::CfgPointId, ScopeExitBindings>>,
    pub(super) forward_initial_graph: Option<ForwardInitialGraph>,
    pub(super) has_grouped_assignment_capture: Option<bool>,
    pub(super) pending_named_reborrow: Option<PendingNamedReborrow>,
    pub(super) projected_result_scalar_writes: BTreeMap<super::CfgPointId, super::reference::ProjectedResultSource>,
    pub(super) shared_reborrow_parents: BTreeMap<super::CfgPointId, Option<super::reference::ProjectedResultSource>>,
    pub(super) indexed_holders: Option<Box<super::reference::SelectedIndexedHolders>>,
    pub(super) raw_address_exposures: Vec<(super::CfgPointId, Option<super::ReferenceBindingId>)>,
    pub(super) checked_join_values: Vec<(super::CfgPointId, [Option<super::CfgPointId>; 2])>,
    pub(super) checked_block_values: Vec<(super::CfgPointId, super::CfgPointId)>,
    pub(super) fallible_allocation_bindings: Option<HashMap<super::ReferenceBindingId, GuardedAllocationBinding>>,
    pub(super) pending_returned_extent: Option<super::CfgPointId>,
    pub(super) widened_rebind_points: Option<HashSet<super::CfgPointId>>,
    pub(super) array_length_owners: HashSet<super::ReferenceBindingId>,
    pub(super) fixed_module_extent_arguments: HashSet<super::CfgPointId>,
    pub(super) ordinary_array_receivers: HashMap<super::ReferenceBindingId, OccurrenceOrdinal>,
    pub(super) fallible_aliases: HashMap<super::ReferenceBindingId, super::ReferenceBindingId>,
    pub(super) fallible_projected_aliases: HashSet<super::ReferenceBindingId>,
    pub(super) fallible_alias_accesses: Vec<(OccurrenceOrdinal, super::ReferenceBindingId)>,
    pub(super) discarded_guarded_addresses: HashMap<OccurrenceOrdinal, super::ReferenceBindingId>,
    pub(super) fallible_present_borrows: HashSet<super::CfgPointId>,
    pub(super) guarded_indexed_stores: HashSet<super::CfgPointId>,
    pub(super) guarded_scalar_field_stores: HashSet<super::CfgPointId>,
    pub(super) guarded_inline_moves: Vec<super::CfgPointId>,
    pub(super) guarded_runtime_receivers: HashSet<super::ReferenceBindingId>,
    pub(super) guarded_runtime_moves: BTreeMap<super::CfgPointId, super::reference::GuardedRuntimeMove>,
    pub(super) guarded_owning_inputs: BTreeMap<super::CfgPointId, super::reference::GuardedOwningInput>,
    pub(super) nominal_formal_releases: BTreeMap<super::CfgPointId, (usize, super::ReferenceBindingId)>,
    pub(super) guarded_releases: BTreeMap<super::CfgPointId, super::ReferenceBindingId>,
    pub(super) guarded_allocation_scopes: HashMap<usize, GuardedAllocationScope>,
    pub(super) checked_null_branches: BTreeMap<super::CfgPointId, Vec<(super::ReferenceBindingId, bool)>>,
    pub(super) guarded_allocation_edges: BTreeMap<super::CfgPointId, GuardedAllocationEdge>,
    pub(super) checked_binding_initializers: Vec<(super::CfgPointId, super::CfgPointId)>,
    pub(super) checked_shared_copy_installs: Vec<super::CfgPointId>,
    pub(super) resolved_checked_call_outputs: Vec<super::CfgPointId>,
    pub(super) private_runtime_relay_projections: HashMap<super::CfgPointId, super::CfgPointId>,
    pub(super) checked_named_scalar_stores: Vec<super::CfgPointId>,
    pub(super) private_runtime_formal_stores: HashMap<super::CfgPointId, OccurrenceOrdinal>,
    pub(super) private_runtime_formal_whole_row_stores: HashSet<super::CfgPointId>,
    pub(super) private_runtime_formal_copy_stores: HashMap<super::CfgPointId, (OccurrenceOrdinal, ScalarStructFieldId)>,
    pub(super) private_runtime_formal_copy_borrows: Vec<PrivateCopyFieldBorrow>,
    pub(super) local_value_borrows: Vec<LocalValueBorrow>,
    pub(super) checked_pointee_reads: Vec<super::CfgPointId>,
    pub(super) joined_reborrow_descendants: Vec<super::CfgPointId>,
    pub(super) joined_shared_aliases: Vec<(super::CfgPointId, super::CfgPointId)>,
    pub(super) exclusive_scalar_write_moves: Vec<(super::CfgPointId, super::CfgPointId, super::CfgPointId)>,
    pub(super) shared_scalar_read_calls: Vec<(super::CfgPointId, super::CfgPointId)>,
    // (primary call, returned reference point, exact shared argument)
    pub(super) joined_shared_return_calls: Vec<(super::CfgPointId, super::CfgPointId, super::CfgPointId)>,
    pub(super) projected_joined_shared_returns: std::collections::HashMap<super::CfgPointId, (usize, super::CfgPointId)>,
    pub(super) joined_checked_releases: Vec<super::CfgPointId>,
    pub(super) named_reborrow_parents: Vec<NamedReborrowParent>,
    pub(super) runtime_field_borrows: HashMap<ByteSpan, (super::CfgPointId, super::ReferenceOriginId)>,
    pub(super) formals: HashMap<usize, super::ReferenceBindingId>,
    pub(super) indirect_selections: super::reference::IndirectSelectionReceipts,
    pub(super) scalar_descriptor_install: ScalarDescriptorCandidates,
    pub(super) backing_descriptor_install: ScalarDescriptorCandidates,
    pub(super) has_nonlexical_install: bool,
}

impl CallablePointFacts {
    // A typed result rooted in a supplied tree is not an independent
    // local allocation. Its exact incoming cohort must prove custody.
    pub(super) fn indexed_input_checked_results(&self) -> impl Iterator<Item = (super::CfgPointId, &IndexedOwnerBorrow)> {
        self.indexed_checked_result_addresses.iter().filter_map(|(&point, (receipt, _))| {
            let origin = self.indexed_owner_moves.get(&receipt.owner).map_or(&receipt.owner, |moved| &moved.root);
            (self.indexed_tree_formals.contains_key(origin) || self.indexed_tree_call_receivers.contains_key(origin))
                .then_some((point, receipt))
        })
    }

    pub(super) fn record_guarded_allocation(
        &mut self,
        branch: super::CfgPointId,
        condition: OccurrenceOrdinal,
        binding: super::ReferenceBindingId,
        [then, otherwise]: [super::CfgPointId; 2],
        present_on_then: bool,
    ) {
        if then == otherwise {
            return;
        }
        let (present, absent) = if present_on_then { (then, otherwise) } else { (otherwise, then) };
        self.guarded_allocation_edges.entry(branch).or_insert(GuardedAllocationEdge {
            condition,
            binding,
            present,
            absent: Some(absent),
        });
    }

    pub(super) fn record_implied_allocation_presence(
        &mut self,
        branch: super::CfgPointId,
        condition: OccurrenceOrdinal,
        binding: super::ReferenceBindingId,
        present: super::CfgPointId,
    ) {
        self.guarded_allocation_edges.entry(branch).or_insert(GuardedAllocationEdge {
            condition, binding, present, absent: None,
        });
    }
}

#[derive(Default)]
pub(super) struct ScopeExitBindings {
    uniform_block_span: Option<ByteSpan>,
    bindings: HashSet<super::ReferenceBindingId>,
}

impl ScopeExitBindings {
    pub(super) fn insert(&mut self, binding: super::ReferenceBindingId) {
        if self.bindings.is_empty() {
            self.uniform_block_span = Some(binding.block_span);
        } else if self.uniform_block_span != Some(binding.block_span) {
            self.uniform_block_span = None;
        }
        self.bindings.insert(binding);
    }

    pub(super) fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &super::ReferenceBindingId> {
        self.bindings.iter()
    }

    pub(super) fn singleton(&self) -> Option<&super::ReferenceBindingId> {
        if self.bindings.len() != 1 {
            return None;
        }
        self.bindings.iter().next()
    }

    pub(super) fn contains(&self, binding: &super::ReferenceBindingId) -> bool {
        // A different span can only rule out membership. Matching spans
        // still require the entire checked identity.
        self.uniform_block_span.is_none_or(|span| span == binding.block_span)
            && self.bindings.contains(binding)
    }
}

#[derive(Clone)]
pub(super) enum DeferredReborrowRoot {
    Formal { parameter: usize },
    Local {
        owner: super::ReferenceBindingId,
        borrow: super::CfgPointId,
    },
}

pub(super) struct PendingReborrowSite {
    pub(super) point: super::CfgPointId,
    pub(super) read: super::CfgPointId,
    pub(super) holder: Option<super::CfgPointId>,
    pub(super) parent: Option<(super::CfgPointId, super::CfgPointId)>,
}

pub(super) struct PendingNamedReborrow {
    pub(super) sites: Vec<PendingReborrowSite>,
    pub(super) entry: super::CfgPointId,
    pub(super) handle: super::ReferenceBindingId,
    pub(super) root: DeferredReborrowRoot,
    pub(super) origin: super::ReferenceOriginId,
}

pub(super) struct NamedReborrowParent {
    pub(super) borrow: super::CfgPointId,
    pub(super) pointer: super::CfgPointId,
    pub(super) origin: super::ReferenceOriginId,
    pub(super) runtime_selector: Option<super::CfgPointId>,
    pub(super) exact_entry_parent: bool,
}

#[derive(Default)]
pub(super) enum ScalarDescriptorCandidates {
    #[default]
    None,
    One(OccurrenceOrdinal, Box<ScalarDescriptorInstall>),
    Multiple,
}

#[derive(Clone, Debug)]
pub(crate) struct ScalarDescriptorInstall {
    pub(crate) validate_backing: bool,
    pub(crate) frozen: FrozenInstall,
    pub(crate) capture: super::CfgPointId,
    pub(crate) binding: super::ReferenceBindingId,
    pub(crate) call: OccurrenceOrdinal,
    pub(crate) output: usize,
    pub(crate) structure: super::ScalarStructId,
}

#[derive(Clone, Debug)]
pub(super) struct LocalIndexedScalarAccess {
    pub(super) owner: super::ReferenceBindingId,
    pub(super) place: OccurrenceOrdinal,
    pub(super) index: OccurrenceOrdinal,
    pub(super) evaluated_index: super::CfgPointId,
    pub(super) store_rhs: Option<super::CfgPointId>,
    pub(super) field: Option<ScalarStructFieldId>,
}

#[derive(Debug)]
pub(super) struct ProjectedArrayAccess {
    pub(super) owner: super::ReferenceBindingId,
    pub(super) detached_from: Option<super::ReferenceBindingId>,
    pub(super) field: ScalarStructFieldId,
    pub(super) place: OccurrenceOrdinal,
    pub(super) index: OccurrenceOrdinal,
    pub(super) evaluated_index: super::CfgPointId,
    pub(super) store_rhs: Option<super::CfgPointId>,
}

#[derive(Debug)]
pub(super) struct ProjectedArrayInput {
    pub(super) field: ScalarStructFieldId,
    pub(super) expression: OccurrenceOrdinal,
    pub(super) value: super::CfgPointId,
    pub(super) transfer: Option<super::CfgPointId>,
}

// An authored construction and the result of evaluating its count, in one
// callable. The key is the construction point, not a lexical array binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct GeneratedArrayExtent {
    pub(super) construction: OccurrenceOrdinal,
    pub(super) count: OccurrenceOrdinal,
    pub(super) evaluated_count: super::CfgPointId,
}

// The count is an authenticated source occurrence, evaluated by the ordinary
// allocation emitter. Unlike a GeneratedArray, this CFG marks its allocation
// with the declaration placeholder rather than an expression-count point.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct StandardProjectedBirth {
    pub(super) bind: super::CfgPointId,
    pub(super) placeholder: super::CfgPointId,
    pub(super) count: OccurrenceOrdinal,
    pub(super) no_prior_owned_locals: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum IndexedOwnerRow {
    Literal(u64),
    Stable(super::ReferenceBindingId),
}

impl IndexedOwnerRow {
    pub(super) fn known_distinct(&self, other: &Self) -> bool {
        matches!((self, other), (Self::Literal(a), Self::Literal(b)) if a != b)
    }
}

pub(super) struct IndexedOwnerMove {
    pub(super) source: super::ReferenceBindingId,
    pub(super) root: super::ReferenceBindingId,
    pub(super) bind: super::CfgPointId,
    pub(super) value: super::CfgPointId,
    pub(super) moved: super::CfgPointId,
    pub(super) rhs: OccurrenceOrdinal,
    pub(super) element: ScalarType,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct IndexedRootReplacement {
    pub(super) destination: super::ReferenceBindingId,
    pub(super) destination_place: OccurrenceOrdinal,
    pub(super) source: super::ReferenceBindingId,
    pub(super) source_value: OccurrenceOrdinal,
    pub(super) transfer: super::CfgPointId,
    pub(super) element: ScalarType,
}

pub(super) struct IndexedOwnerRootRelease {
    pub(super) address: super::CfgPointId,
    pub(super) release: super::CfgPointId,
    pub(super) call: OccurrenceOrdinal,
    pub(super) owner: super::ReferenceBindingId,
    pub(super) place: OccurrenceOrdinal,
    pub(super) address_ordinal: OccurrenceOrdinal,
    pub(super) element: ScalarType,
    pub(super) origin: super::ReferenceOriginId,
    pub(super) mode: super::ScalarReferenceMutability,
}

pub(super) struct IndexedOwnerRelease {
    pub(super) address: super::CfgPointId,
    pub(super) release: super::CfgPointId,
    pub(super) call: OccurrenceOrdinal,
}

#[derive(Clone, Debug)]
pub(super) struct IndexedOwnerAccess {
    pub(super) access: OccurrenceOrdinal,
    pub(super) handle: OccurrenceOrdinal,
    pub(super) selector: OccurrenceOrdinal,
    pub(super) write: bool,
    pub(super) field: Option<(usize, ScalarStructFieldId)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct IndexedOwnerProjection {
    pub(crate) field: ScalarStructFieldId,
    pub(crate) element: ScalarType,
    pub(crate) row: IndexedOwnerRow,
    pub(crate) selector: usize,
}

#[derive(Clone, Debug)]
pub(super) struct IndexedCheckedResultPlace {
    pub(super) element: OccurrenceOrdinal,
    pub(super) selector: OccurrenceOrdinal,
    pub(super) member: Option<(OccurrenceOrdinal, ScalarStructFieldId)>,
    pub(super) pointee: ScalarType,
}

pub(super) struct IndexedOwnerBorrow {
    pub(super) owner: super::ReferenceBindingId,
    pub(super) prefix: Vec<IndexedOwnerProjection>,
    pub(super) field: ScalarStructFieldId,
    pub(super) element: ScalarType,
    pub(super) row: IndexedOwnerRow,
    pub(super) issuance: OccurrenceOrdinal,
    pub(super) address: OccurrenceOrdinal,
    pub(super) selector: OccurrenceOrdinal,
    pub(super) origin: super::ReferenceOriginId,
    pub(super) mode: super::ScalarReferenceMutability,
}

pub(super) struct IndexedOwnerInstall {
    pub(super) owner: super::ReferenceBindingId,
    pub(super) carrier: Option<(super::ReferenceBindingId, ScalarStructFieldId)>,
    pub(super) child_field: ScalarStructFieldId,
    pub(super) child: super::ReferenceBindingId,
    pub(super) populated_child: bool,
    pub(super) element: ScalarType,
    pub(super) receiver: OccurrenceOrdinal,
    pub(super) selector: OccurrenceOrdinal,
    pub(super) index: IndexedOwnerRow,
    pub(super) rhs: super::CfgPointId,
    pub(super) value: OccurrenceOrdinal,
    pub(super) transfer: super::CfgPointId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FrozenInstall {
    pub(crate) rhs: super::CfgPointId,
    pub(crate) install: super::CfgPointId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BindingDefinition {
    Allocation {
        bind: super::CfgPointId,
    },
    Initialized {
        bind: super::CfgPointId,
        value: super::CfgPointId,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ModuleInitializationRegion {
    pub(crate) source: SourceIdentity,
    pub(crate) steps: Vec<ModuleInitializationStep>,
    pub(super) has_private_runtime_owner_candidate: bool,
    pub(super) detail: ModuleInitializationDetail,
}

impl ModuleInitializationRegion {
    pub(super) fn lexical_call_sites(&self, path: &[ByteSpan]) -> Option<&super::reference::FunctionCallSites> {
        let ModuleInitializationDetail::Occurrences(topology) = &self.detail else { return None; };
        let (first, remainder) = path.split_first()?;
        let root = topology.lexical_calls.get(first)?;
        if remainder.is_empty() { Some(root) } else { root.lexical_descendant(remainder) }
    }

    #[cfg(test)]
    pub(crate) fn remove_first_member_fact(&mut self, remove_type: bool) -> (ByteSpan, usize) {
        use super::reference::InitializerMemberRequirement;
        let ModuleInitializationDetail::Occurrences(topology) = &mut self.detail else {
            panic!("prepared initializer topology");
        };
        let (index, span) = topology
            .occurrences
            .iter()
            .enumerate()
            .find_map(|(index, metadata)| match metadata.initializer_member {
                InitializerMemberRequirement::Token(span) => Some((index, span)),
                InitializerMemberRequirement::NotRequired => None,
            })
            .expect("initializer member");
        let ordinal = OccurrenceOrdinal(index);
        if remove_type {
            assert!(topology
                .structure
                .checked_types
                .expressions
                .remove(&ordinal)
                .is_some());
        } else {
            assert!(topology.identities.members.remove(&ordinal).is_some());
        }
        (span, index)
    }

    #[cfg(test)]
    pub(crate) fn remove_only_call_target(&mut self) {
        let ModuleInitializationDetail::Occurrences(topology) = &mut self.detail else {
            panic!("prepared initializer topology");
        };
        let [ordinal] = topology.calls.as_slice() else {
            panic!("exactly one initializer call");
        };
        assert!(topology.call_targets.remove(ordinal).is_some());
    }

    pub(crate) fn bind_call_nodes<'a>(
        &'a self,
        items: &'a [ScalarItem],
    ) -> Result<InitializerCallNodes<'a>, String> {
        InitializerCallNodes::bind(self, items)
    }

    pub(super) fn call_target(
        &self,
        ordinal: OccurrenceOrdinal,
    ) -> Option<&ModuleInitializationCallTarget> {
        match &self.detail {
            ModuleInitializationDetail::DispatchOnly => None,
            ModuleInitializationDetail::Occurrences(topology) => {
                topology.call_targets.get(&ordinal)
            }
        }
    }

    pub(crate) fn legacy_reservation_targets(
        &self,
    ) -> Result<impl Iterator<Item = (usize, bool, &ModuleInitializationCallTarget)>, String> {
        let ModuleInitializationDetail::Occurrences(topology) = &self.detail else {
            return Err(format!(
                "internal error: missing initializer call topology for {:?}",
                self.source
            ));
        };
        Ok(topology
            .legacy_reservations
            .iter()
            .map(|&(item, ordinal, unqualified)| {
                (item, unqualified, &topology.call_targets[&ordinal])
            }))
    }

    pub(crate) fn call_targets(
        &self,
    ) -> Result<impl Iterator<Item = Result<&ModuleInitializationCallTarget, String>>, String> {
        let ModuleInitializationDetail::Occurrences(topology) = &self.detail else {
            return Err(format!(
                "internal error: missing initializer call topology for {:?}",
                self.source,
            ));
        };
        Ok(topology.calls.iter().map(|&ordinal| {
            self.call_target(ordinal)
                .ok_or_else(|| topology.missing_call_target(&self.source, ordinal))
        }))
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) enum ModuleInitializationDetail {
    DispatchOnly,
    Occurrences(Box<ModuleInitializationTopology>),
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct ModuleInitializationTopology {
    pub(super) lexical_calls: HashMap<ByteSpan, super::reference::FunctionCallSites>,
    pub(super) structure: OccurrenceStructure,
    pub(super) occurrences: Vec<OccurrenceMetadata>,
    pub(super) calls: Vec<OccurrenceOrdinal>,
    pub(super) call_targets: HashMap<OccurrenceOrdinal, ModuleInitializationCallTarget>,
    pub(super) legacy_reservations: Vec<(usize, OccurrenceOrdinal, bool)>,
    pub(super) checked_call_signatures: HashMap<OccurrenceOrdinal, CheckedCallSignature>,
    pub(super) identities: InitializationIdentities,
    pub(super) callable_escapes: HashSet<SourceSpan>,
    pub(super) assignments: HashMap<(BlockOrdinal, usize), AssignmentGroup>,
    pub(super) conditionals: HashMap<OccurrenceOrdinal, ConditionalRegion>,
    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) initializer_predicates: HashMap<OccurrenceOrdinal, super::checker_directive::InitializerPredicate>,
    pub(super) short_circuits: HashMap<OccurrenceOrdinal, ShortCircuitRegion>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct InitializationIdentities {
    pub(super) names: HashMap<OccurrenceOrdinal, InitializationName>,
    pub(super) roots: HashMap<OccurrenceOrdinal, InitializationStorage>,
    pub(super) destinations: HashMap<OccurrenceOrdinal, InitializationDestination>,
    #[cfg(feature = "internal-checker")]
    pub(super) qualified_destinations: HashMap<OccurrenceOrdinal, (ByteSpan, SourceSpan)>,
    pub(super) members: HashMap<OccurrenceOrdinal, InitializationMember>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum InitializationMember {
    Field {
        receiver: InitializationStorage,
        receiver_name: String,
        field: ScalarStructFieldId,
        through_raw_pointer: bool,
    },
    Module {
        qualifier: ByteSpan,
        declaration: SourceSpan,
        name: String,
    },
    Enum {
        enumeration: ScalarEnumId,
        tag: u32,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct InitializationLocal {
    pub(crate) declaration_span: ByteSpan,
    pub(crate) block_span: ByteSpan,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InitializationStorage {
    Lexical(InitializationLocal),
    Module(ByteSpan),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum InitializationName {
    Storage(InitializationStorage),
    Null,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum InitializationDestination {
    Existing(InitializationStorage),
    Introduce(InitializationLocal),
    IntroduceModule(ByteSpan),
}

impl ModuleInitializationTopology {
    pub(in crate::scalar) fn missing_call_target(&self, source: &SourceIdentity, ordinal: OccurrenceOrdinal) -> String {
        let span = self.occurrences[ordinal.0].span;
        format!(
            "internal error: missing initializer call target in {source:?} at {}..{} (occurrence {})",
            span.start, span.end, ordinal.0,
        )
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ModuleInitializationCallTarget {
    Core(CoreOperationId),
    Direct {
        declaration: SourceSpan,
        concrete: ConcreteCallSelection,
    },
    Generic {
        declaration: SourceSpan,
        type_arguments: Vec<ScalarType>,
    },
    Extern(SourceSpan),
    CallableBinding(SourceSpan),
    CallableField {
        receiver: SourceSpan,
        field: ScalarStructFieldId,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct CheckedCallSignature {
    pub(super) parameters: Vec<ScalarType>,
    pub(super) outputs: ScalarOutputSequence,
    pub(super) overload: Option<ScalarOverloadSelection>,
    pub(super) overload_origin: Option<(usize, usize)>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct CheckedOccurrenceTypes {
    pub(super) expressions: HashMap<OccurrenceOrdinal, ScalarType>,
    pub(super) places: HashMap<OccurrenceOrdinal, ScalarType>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FoldedOccurrence {
    SignedIntegerMagnitude,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SyntheticOccurrence {
    QueryAllocationPlaceholder,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ModuleInitializationStep {
    pub(crate) item: usize,
    pub(crate) kind: ModuleInitializationStepKind,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ModuleInitializationStepKind {
    NamespaceDispatch {
        binding: String,
        binding_span: ByteSpan,
        target: NamespaceTarget,
    },
    BindingInitialization,
    ExecutableItem,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum NamespaceTarget {
    Bound(SourceIdentity),
    Unbound,
}

pub(crate) fn module_initialization_region(
    source: &SourceIdentity,
    items: &[ScalarItem],
    namespace_bindings: &[ScalarNamespaceBinding],
) -> ModuleInitializationRegion {
    let mut namespace_targets = HashMap::new();
    for binding in namespace_bindings {
        namespace_targets
            .entry(binding.binding.as_str())
            .or_insert(&binding.target);
    }
    let mut has_private_runtime_owner_candidate = false;
    let steps = items
        .iter()
        .enumerate()
        .filter_map(|(item, declaration)| {
            let kind = match declaration {
                ScalarItem::Namespace(namespace) => {
                    ModuleInitializationStepKind::NamespaceDispatch {
                        binding: namespace.binding.clone(),
                        binding_span: namespace.binding_span,
                        target: match namespace_targets.get(namespace.binding.as_str()) {
                            Some(target) => NamespaceTarget::Bound((*target).clone()),
                            None => NamespaceTarget::Unbound,
                        },
                    }
                }
                ScalarItem::Binding(binding) => {
                    has_private_runtime_owner_candidate |= binding.is_allocation && binding.name.starts_with('_');
                    ModuleInitializationStepKind::BindingInitialization
                },
                ScalarItem::Executable(_) => ModuleInitializationStepKind::ExecutableItem,
                ScalarItem::Function(_) | ScalarItem::Extern(_) => return None,
            };
            Some(ModuleInitializationStep { item, kind })
        })
        .collect();
    ModuleInitializationRegion {
        source: source.clone(),
        steps,
        has_private_runtime_owner_candidate,
        detail: ModuleInitializationDetail::DispatchOnly,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct AssignmentEvaluation {
    pub(super) position: usize,
    pub(super) expression: OccurrenceOrdinal,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct AssignmentProjection {
    pub(super) producer: AssignmentEvaluation,
    pub(super) output: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum AssignmentReplacement {
    Resolved(ScalarType),
    Missing,
    StructuralOnly,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AssignmentSlot {
    pub(super) position: usize,
    pub(super) destination: OccurrenceOrdinal,
    pub(super) target_span: ByteSpan,
    pub(super) replacement: AssignmentReplacement,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AssignmentGroup {
    pub(super) span: ByteSpan,
    evaluations: Vec<AssignmentEvaluation>,
    projections: Vec<AssignmentProjection>,
    slots: Vec<AssignmentSlot>,
    next: BlockPosition,
}

impl AssignmentGroup {
    pub(super) fn new(
        span: ByteSpan,
        evaluations: Vec<AssignmentEvaluation>,
        projections: Vec<AssignmentProjection>,
        slots: Vec<AssignmentSlot>,
        next: BlockPosition,
    ) -> Self {
        Self {
            span,
            evaluations,
            projections,
            slots,
            next,
        }
    }

    pub(super) fn rhs_evaluations(&self) -> std::slice::Iter<'_, AssignmentEvaluation> {
        self.evaluations.iter()
    }

    pub(super) fn projected_outputs(&self) -> std::slice::Iter<'_, AssignmentProjection> {
        self.projections.iter()
    }

    pub(super) fn destinations(&self) -> std::slice::Iter<'_, AssignmentSlot> {
        self.slots.iter()
    }

    pub(super) fn previous_observations(&self) -> std::slice::Iter<'_, AssignmentSlot> {
        self.slots.iter()
    }

    pub(super) fn installs(&self) -> std::slice::Iter<'_, AssignmentSlot> {
        self.slots.iter()
    }

    pub(super) fn continuation(&self) -> BlockPosition {
        self.next
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct FinalOutputSlot {
    pub(super) item: usize,
    pub(super) output: usize,
    pub(super) expression: OccurrenceOrdinal,
    pub(super) span: ByteSpan,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ConditionalOutputProjection {
    pub(super) types: Vec<ScalarType>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum BindingOutput {
    Evaluate {
        position: usize,
        expression: OccurrenceOrdinal,
    },
    ProjectPrimary {
        output: usize,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BindingReceiverSlot {
    pub(super) position: usize,
    pub(super) name: String,
    pub(super) span: ByteSpan,
    pub(super) ty: ScalarType,
    pub(super) contextual_storage: Option<super::ReferenceBindingId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BindingAllocationLengthSlot {
    pub(super) position: usize,
    pub(super) expression: OccurrenceOrdinal,
    pub(super) ty: ScalarType,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BindingOutputs {
    pub(super) primary: OccurrenceOrdinal,
    pub(super) secondary: Vec<BindingOutput>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum BindingInitialization {
    UninitializedRaw,
    Outputs(BindingOutputs),
    Allocation {
        lengths: Vec<BindingAllocationLengthSlot>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BindingRegion {
    pub(super) initialization: BindingInitialization,
    receivers: Vec<BindingReceiverSlot>,
}

impl BindingRegion {
    pub(super) fn new(initialization: BindingInitialization, binding: &ScalarBinding) -> Self {
        let mut receivers = Vec::with_capacity(binding.receivers.len().max(1));
        receivers.push(BindingReceiverSlot {
            position: 0,
            name: binding.name.clone(),
            span: binding.name_span,
            ty: binding.declared_type.clone(),
            contextual_storage: binding.receivers.first().and_then(|receiver| receiver.contextual_storage.clone()),
        });
        receivers.extend(binding.receivers.iter().enumerate().skip(1).map(
            |(position, receiver)| BindingReceiverSlot {
                position,
                name: receiver.name.clone(),
                span: receiver.name_span,
                ty: receiver.ty.clone(),
                contextual_storage: receiver.contextual_storage.clone(),
            },
        ));
        Self {
            initialization,
            receivers,
        }
    }

    pub(super) fn receivers(&self) -> &[BindingReceiverSlot] {
        &self.receivers
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum BlockItemKind {
    ClosureConstruction { span: ByteSpan },
    Binding(BindingRegion),
    Evaluation { expression: OccurrenceOrdinal },
    FinalOutput(FinalOutputSlot),
    Assignment { group: BlockPosition },
}

#[derive(Clone, Debug)]
pub(super) struct PrivateCopyFieldBorrow {
    pub(super) issuance: super::CfgPointId,
    pub(super) parent_read: super::CfgPointId,
    pub(super) parent: super::ReferenceOriginId,
    pub(super) child: super::ReferenceOriginId,
    pub(super) leaf: OccurrenceOrdinal,
    pub(super) prefix: OccurrenceOrdinal,
    pub(super) field: ScalarStructFieldId,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BlockItem {
    pub(super) position: usize,
    pub(super) kind: BlockItemKind,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BlockRegion {
    pub(super) span: ByteSpan,
    #[cfg(feature = "internal-checker")]
    pub(super) unsafe_context: bool,
    pub(super) items: Vec<BlockItem>,
    projected_outputs: Vec<FinalOutputSlot>,
}

impl BlockRegion {
    pub(super) fn new(
        span: ByteSpan, items: Vec<BlockItem>,
        #[cfg_attr(not(feature = "internal-checker"), allow(unused_variables))] unsafe_context: bool,
    ) -> Self {
        Self {
            span,
            #[cfg(feature = "internal-checker")]
            unsafe_context,
            items,
            projected_outputs: Vec::new(),
        }
    }

    pub(super) fn project_tail_outputs(&mut self, primary: FinalOutputSlot, arity: usize) {
        debug_assert_eq!(primary.output, 0);
        debug_assert!(self.projected_outputs.is_empty());
        self.projected_outputs
            .extend((1..arity).map(|output| FinalOutputSlot { output, ..primary }));
    }

    pub(super) fn final_outputs(&self) -> impl Iterator<Item = &FinalOutputSlot> {
        self.items
            .iter()
            .filter_map(|item| match &item.kind {
                BlockItemKind::FinalOutput(slot) => Some(slot),
                _ => None,
            })
            .chain(&self.projected_outputs)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ConditionalRegion {
    Value {
        span: ByteSpan,
        condition: OccurrenceOrdinal,
        then_block: BlockOrdinal,
        else_block: BlockOrdinal,
        resume: OccurrenceOrdinal,
    },
    Unit {
        span: ByteSpan,
        condition: OccurrenceOrdinal,
        then_block: BlockOrdinal,
        fallthrough: OccurrenceOrdinal,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct BlockPosition {
    pub(super) block: BlockOrdinal,
    pub(super) item: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ShortCircuitRegion {
    pub(super) span: ByteSpan,
    pub(super) left: OccurrenceOrdinal,
    pub(super) right: OccurrenceOrdinal,
    pub(super) evaluate_right_when: bool,
    pub(super) bypass: bool,
    pub(super) join: OccurrenceOrdinal,
}
