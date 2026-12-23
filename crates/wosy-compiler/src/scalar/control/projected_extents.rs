//! Private source-preparation evidence. This does not authorize an access or release.
use super::*;
use std::collections::BTreeSet;
#[cfg(test)]
use std::{cell::RefCell, rc::Rc};
use crate::scalar::{CfgPointId, CfgPointKind, ReferenceBindingId, ReferencePlaceId, ResolvedCallTarget,
    ReferenceFlowPoint, ReferencePlaceProjection, ScalarExpression, ScalarReferenceCfg, ScalarStructId};

// A plain scalar read needs no reference candidates. A dereference with
// no authenticated origin is different: absence is not proof of disjointness.
fn opaque_empty_place_read(point: &ReferenceFlowPoint) -> bool {
    matches!(&point.kind, CfgPointKind::ReadPlace {
        candidates, pointer_point: Some(_), reads_origin, ..
    } if candidates.is_empty() && (*reads_origin || point.possible_origins.as_ref().is_none_or(BTreeSet::is_empty)))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::scalar) struct PreparedExtent {
    pub(in crate::scalar) construction: CfgPointId,
    pub(in crate::scalar) extent: GeneratedArrayExtent,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::scalar) enum ProjectedOwnerTransition<'a> {
    Construction { owner: &'a ReferenceBindingId, pair: PreparedExtent },
    Standard { owner: &'a ReferenceBindingId, birth: StandardProjectedBirth },
    IndexedMove {
        owner: &'a ReferenceBindingId, source: &'a ReferenceBindingId,
        element: &'a ScalarType, transfer: CfgPointId, rhs: OccurrenceOrdinal,
    },
    RootReplacement { receipt: &'a super::IndexedRootReplacement, rhs: CfgPointId },
    RecordInput {
        owner: &'a ReferenceBindingId, field: &'a ScalarStructFieldId,
        call: OccurrenceOrdinal, incoming: CfgPointId,
    },
    FieldFromLiteral {
        owner: &'a ReferenceBindingId, field: &'a ScalarStructFieldId,
        rhs: OccurrenceOrdinal, source: &'a ReferenceBindingId, transfer: CfgPointId,
    },
    WholeMove {
        owner: &'a ReferenceBindingId, field: &'a ScalarStructFieldId,
        source: &'a ReferenceBindingId, transfer: CfgPointId,
        arm_moves: Option<[(CfgPointId, usize); 2]>,
    },
    SelectRecord {
        owner: &'a ReferenceBindingId, field: &'a ScalarStructFieldId,
        join: CfgPointId, arms: [RecordChoiceArm<'a>; 2],
    },
    DetachField {
        owner: &'a ReferenceBindingId, field: &'a ScalarStructFieldId,
        source: &'a ReferenceBindingId, transfer: CfgPointId, rhs: OccurrenceOrdinal,
    },
    FieldReplacement {
        owner: &'a ReferenceBindingId, field: &'a ScalarStructFieldId,
        destination: OccurrenceOrdinal, rhs: CfgPointId,
        source: &'a ReferenceBindingId, source_field: Option<&'a ScalarStructFieldId>,
        source_occurrence: Option<OccurrenceOrdinal>, transfer: CfgPointId,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::scalar) struct RecordChoiceArm<'a> {
    owner: &'a ReferenceBindingId,
    read: CfgPointId,
    moved: CfgPointId,
    end: CfgPointId,
    ordinal: usize,
    local: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum EmittableProjectedBinding {
    Generated { construction: usize },
    Standard { count: usize, recover: bool },
    IndexedMove { source: ReferenceBindingId, rhs: usize },
    FixedArray { members: Vec<super::fixed_owner::FixedOwnedMember> },
    FixedArrayMove { source: ReferenceBindingId, rhs: usize },
    Literal { field: ScalarStructFieldId, source: ReferenceBindingId, rhs: usize },
    Move { field: ScalarStructFieldId, source: ReferenceBindingId, choice: Option<[usize; 2]> },
    SelectRecord { field: ScalarStructFieldId, arms: [(ReferenceBindingId, usize, bool); 2], cleanup_block: Option<usize> },
    Detach { field: ScalarStructFieldId, source: ReferenceBindingId, rhs: usize },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct EmittableProjectedBindingEvent {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) kind: EmittableProjectedBinding,
    pub(crate) element: ScalarType,
}

#[derive(Clone, Debug)]
pub(crate) struct EmittableProjectedReplacement {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) field: ScalarStructFieldId,
    pub(crate) source: ReferenceBindingId,
    pub(crate) source_field: Option<ScalarStructFieldId>,
    pub(crate) source_occurrence: Option<usize>,
    pub(crate) retire_previous: bool,
    pub(crate) indexed_retirement: Option<(ReferenceBindingId, BTreeMap<(IndexedOwnerRow, ScalarStructFieldId), IndexedChildPresence>)>,

}

#[derive(Clone, Debug)]
pub(crate) struct EmittableRootReplacement {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) source: ReferenceBindingId,
    pub(crate) rhs: usize,
    pub(crate) element: ScalarType,
    pub(crate) retired: BTreeMap<(IndexedOwnerRow, ScalarStructFieldId), IndexedChildPresence>,
}

#[derive(Clone, Debug)]
pub(crate) struct EmittableProjectedAccess {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) selector: usize,
    pub(crate) field: ScalarStructFieldId,
    pub(crate) detached: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct EmittableIndexedCallReborrow {
    pub(crate) parent: CfgPointId,
    pub(crate) holder_read: CfgPointId,
    pub(crate) holder: ReferenceBindingId,
    pub(crate) pointer: usize,
}

#[derive(Clone, Debug)]
pub(crate) struct EmittableProjectedBorrow {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) field: ScalarStructFieldId,
    pub(crate) call: usize,
    pub(crate) place: usize,
    pub(crate) issuance: CfgPointId,
    pub(crate) invocation: CfgPointId,
    pub(crate) retirement: CfgPointId,
    pub(crate) result_reads: Vec<CfgPointId>,
    pub(crate) indexed: Option<EmittableIndexedOwnerBorrow>,
    pub(crate) reborrow: Option<EmittableIndexedCallReborrow>,
}

#[derive(Clone, Debug)]
pub(crate) struct EmittableProjectedReturn {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) source: ReferenceBindingId,
    pub(crate) field: ScalarStructFieldId,
    pub(crate) ordinal: usize,
    pub(crate) checked_reference: bool,
    pub(crate) indexed: Option<EmittableIndexedCheckedResult>,
    read: CfgPointId,
    moved: CfgPointId,
    output: CfgPointId,
}

#[derive(Clone, Debug)]
pub(crate) struct ClosedDirectArrayReturn {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) construction_owner: ReferenceBindingId,
    pub(crate) output: usize,
    pub(crate) element: ScalarType,
    pub(crate) binding_position: (usize, usize, usize),
    pub(crate) owned_formal: Option<(crate::ByteSpan, ScalarType)>,
}

#[derive(Clone, Debug)]
pub(crate) struct EmittableProjectedRecordReturn {
    pub(crate) ordinal: usize,
    pub(crate) fields: BTreeSet<ScalarStructFieldId>,
    pub(crate) movements: Vec<EmittableProjectedRecordMove>,
    output: CfgPointId,
}

impl EmittableProjectedRecordReturn {
    pub(crate) fn complementary_cleanup(&self, ordinal: usize) -> Option<(Option<&ReferenceBindingId>, bool)> {
        let [first, second] = self.movements.as_slice() else { return None; };
        if first.owner == second.owner || !(first.preexisting || second.preexisting) { return None; }
        let other = if first.ordinal == ordinal { second }
            else if second.ordinal == ordinal { first }
            else { return None; };
        Some((other.preexisting.then_some(&other.owner), first.preexisting != second.preexisting))
    }
}

#[derive(Clone, Debug)]
pub(crate) struct EmittableProjectedRecordMove {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) ordinal: usize,
    pub(crate) scope_exit: Option<CfgPointId>,
    preexisting: bool,
    read: CfgPointId,
    moved: CfgPointId,
    // A direct output discharges at ReturnOutput; a formal relay first
    // rekeys the same staged lanes at its exact call, never births lanes.
    pub(crate) formal_call: Option<CfgPointId>,
}

#[derive(Clone, Debug)]
pub(crate) struct CheckedIndexedAlternatives {
    pub(crate) ordinal: usize,
    output: CfgPointId,
    arms: BTreeMap<CfgPointId, EmittableIndexedCheckedResult>,
    pub(crate) places: BTreeMap<usize, CfgPointId>,
    pub(crate) addresses: BTreeSet<usize>,
    pub(crate) enclosing_choices: BTreeSet<usize>,
    pub(crate) nulls: BTreeSet<usize>,
}

impl CheckedIndexedAlternatives {
    pub(crate) fn at_place(&self, place: usize) -> Option<&EmittableIndexedCheckedResult> {
        self.arms.get(self.places.get(&place)?)
    }
}

#[derive(Clone, Debug)]
pub(crate) struct EmittableIndexedOwnerRelease {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) prefix: Vec<super::IndexedOwnerProjection>,
    pub(crate) field: ScalarStructFieldId,
    pub(crate) element: ScalarType,
    pub(crate) row: IndexedOwnerRow,
    pub(crate) address: usize,
    pub(crate) place: usize,
    pub(crate) selector: usize,
    pub(crate) mode: crate::scalar::ScalarReferenceMutability,
    pub(crate) descendants: BTreeMap<IndexedChildKey, IndexedChildPresence>,
}

impl EmittableIndexedOwnerRelease {
    pub(crate) fn projection(&self) -> EmittableIndexedOwnerBorrow {
        EmittableIndexedOwnerBorrow {
            owner: self.owner.clone(), prefix: self.prefix.clone(), field: self.field.clone(),
            element: self.element.clone(), row: self.row.clone(), address: self.address,
            place: self.place, selector: self.selector, mode: self.mode,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct EmittableIndexedRootRelease {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) element: ScalarType,
    pub(crate) address: usize,
    pub(crate) place: usize,
    pub(crate) mode: crate::scalar::ScalarReferenceMutability,
    pub(crate) children: BTreeMap<IndexedChildKey, IndexedChildPresence>,
}

#[derive(Clone, Debug)]
pub(crate) struct EmittableIndexedOwnerBorrow {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) prefix: Vec<super::IndexedOwnerProjection>,
    pub(crate) field: ScalarStructFieldId,
    pub(crate) element: ScalarType,
    pub(crate) row: IndexedOwnerRow,
    pub(crate) address: usize,
    pub(crate) place: usize,
    pub(crate) selector: usize,
    pub(crate) mode: crate::scalar::ScalarReferenceMutability,
}

impl EmittableIndexedOwnerBorrow {
    fn selections(&self) -> impl Iterator<Item = (&IndexedOwnerRow, &ScalarStructFieldId)> {
        self.prefix.iter().map(|step| (&step.row, &step.field))
            .chain(std::iter::once((&self.row, &self.field)))
    }

    fn overlaps(&self, other: &Self) -> bool {
        self.owner == other.owner && self.selections().zip(other.selections())
            .all(|((left, lf), (right, rf))| lf == rf && !left.known_distinct(right))
    }

    fn touches_child(&self, owner: &ReferenceBindingId, row: &IndexedOwnerRow, field: &ScalarStructFieldId) -> bool {
        &self.owner == owner && self.selections().next()
            .is_some_and(|(selected, member)| member == field && !selected.known_distinct(row))
    }
}

#[derive(Clone, Debug)]
struct IndexedTreeOutput {
    owner: ReferenceBindingId,
    element: ScalarType,
    ordinal: usize,
    read: CfgPointId,
    moved: CfgPointId,
    output: CfgPointId,
}

#[derive(Clone, Debug)]
pub(crate) struct EmittableIndexedCheckedResult {
    pub(crate) backing: EmittableIndexedOwnerBorrow,
    pub(crate) element_place: usize,
    pub(crate) element_selector: usize,
    pub(crate) member: Option<(usize, ScalarStructFieldId)>,
    pub(crate) pointee: ScalarType,
}

#[derive(Clone, Debug)]
pub(crate) struct EmittableIndexedOwnerAccess {
    pub(crate) address: usize,
    pub(crate) handle: usize,
    pub(crate) binding: ReferenceBindingId,
    pub(crate) selector: usize,
    pub(crate) point: CfgPointId,
    pub(crate) field: Option<(usize, ScalarStructFieldId)>,
}

#[derive(Default)]
struct IndexedLoans {
    borrows: HashMap<usize, EmittableIndexedOwnerBorrow>,
    reads: HashMap<usize, EmittableIndexedOwnerAccess>,
    issuances: BTreeMap<CfgPointId, usize>,
    uses: BTreeMap<CfgPointId, CfgPointId>,
    region: BTreeMap<CfgPointId, BTreeSet<CfgPointId>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IndexedChildPresence {
    Live,
    Released,
    Conditional,
}

impl IndexedChildPresence {
    fn join(self, other: Self) -> Self {
        if self == other { self } else { Self::Conditional }
    }
}

pub(crate) type IndexedChildKey = (ReferenceBindingId, IndexedOwnerRow, ScalarStructFieldId);

#[derive(Clone, Debug)]
pub(crate) struct EmittableIndexedOwnerInstall {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) field: ScalarStructFieldId,
    pub(crate) child: ReferenceBindingId,
    pub(crate) subtree: Option<ReferenceBindingId>,
    pub(crate) element: ScalarType,
    pub(crate) rhs: usize,
    pub(crate) selector: usize,
    pub(crate) index: IndexedOwnerRow,
    pub(crate) previous: IndexedChildPresence,
}

pub(crate) type ProjectedFieldLane = (ReferenceBindingId, ScalarStructFieldId);

#[derive(Default)]
struct IndexedCarrierFlow {
    aliases: BTreeMap<ReferenceBindingId, ReferenceBindingId>,
    standalone: BTreeMap<ReferenceBindingId, ScalarStructFieldId>,
    nested_installs: BTreeMap<CfgPointId, ReferenceBindingId>,
    subtree_choices: BTreeMap<ReferenceBindingId, ReferenceBindingId>,
    optional_subtrees: BTreeMap<CfgPointId, BTreeMap<IndexedChildKey, ReferenceBindingId>>,
    explicit_indexed_descendants: BTreeMap<usize, BTreeMap<IndexedChildKey, IndexedChildPresence>>,
    terminal: BTreeMap<ProjectedFieldLane, ReferenceBindingId>,
    replacement: BTreeMap<CfgPointId, (ReferenceBindingId, BTreeMap<(IndexedOwnerRow, ScalarStructFieldId), IndexedChildPresence>)>,
    returned_tree: Option<super::projected_tree::IndexedTreeShape>,
}


#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RecordDescriptorStamp {
    pub(crate) target: crate::scalar::ScalarTargetLayout,
    pub(crate) nominal: ScalarStructId,
    pub(crate) lanes: BTreeMap<ScalarStructFieldId, ScalarType>,
}

#[derive(Clone, Debug)]
pub(crate) struct ClosedFormalRecordCall {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) stamp: RecordDescriptorStamp,
    pub(crate) tail: bool,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct ClosedProjectedOwner {
    pub(crate) bindings: HashMap<(usize, usize, usize), Vec<EmittableProjectedBindingEvent>>,
    pub(crate) fixed_array_releases: BTreeSet<ReferenceBindingId>,
    pub(crate) conditional_children: BTreeMap<IndexedChildKey, IndexedChildPresence>,
    pub(crate) branch_children: BTreeMap<IndexedChildKey, IndexedChildPresence>,
    pub(crate) initially_absent_children: BTreeSet<IndexedChildKey>,
    pub(crate) absent_child_joins: HashMap<usize, BTreeSet<IndexedChildKey>>,
    pub(crate) indexed_release_points: BTreeSet<CfgPointId>,
    pub(crate) indexed_releases: HashMap<usize, EmittableIndexedOwnerRelease>,
    pub(crate) indexed_root_releases: HashMap<usize, EmittableIndexedRootRelease>,
    pub(crate) indexed_root_release_points: BTreeSet<CfgPointId>,
    pub(crate) conditional_root_releases: BTreeSet<ReferenceBindingId>,
    pub(crate) indexed_borrows: HashMap<usize, EmittableIndexedOwnerBorrow>,
    pub(crate) indexed_accesses: HashMap<usize, EmittableIndexedOwnerAccess>,
    pub(crate) indexed_installs: HashMap<usize, EmittableIndexedOwnerInstall>,
    pub(crate) indexed_move_roots: BTreeMap<ReferenceBindingId, ReferenceBindingId>,
    pub(crate) subtree_choices: BTreeMap<ReferenceBindingId, ReferenceBindingId>,
    pub(crate) optional_subtrees: HashMap<usize, BTreeMap<IndexedChildKey, ReferenceBindingId>>,
    pub(crate) indexed_carrier_roots: BTreeMap<(ReferenceBindingId, ScalarStructFieldId), ReferenceBindingId>,
    pub(crate) replacements: HashMap<usize, EmittableProjectedReplacement>,
    pub(crate) root_replacements: HashMap<usize, EmittableRootReplacement>,
    pub(crate) accesses: HashMap<usize, EmittableProjectedAccess>,
    pub(crate) borrows: HashMap<usize, EmittableProjectedBorrow>,
    pub(crate) elements: BTreeMap<ScalarStructFieldId, ScalarType>,
    pub(crate) releases: Vec<ProjectedFieldLane>,
    pub(crate) record_block_releases: BTreeMap<usize, Vec<ProjectedFieldLane>>,
    pub(crate) returning: Option<EmittableProjectedReturn>,
    pub(crate) returning_record: Option<EmittableProjectedRecordReturn>,
    pub(crate) record_return_stamp: Option<RecordDescriptorStamp>,
    pub(crate) formal_record_calls: BTreeMap<usize, ClosedFormalRecordCall>,
    pub(crate) record_call_stamps: BTreeMap<usize, RecordDescriptorStamp>,
    pub(crate) received_record_fields: BTreeMap<(usize, usize, usize),
        (ReferenceBindingId, usize, BTreeMap<ScalarStructFieldId, ScalarType>)>,
    pub(crate) returning_tree: Option<(ReferenceBindingId, usize, super::projected_tree::IndexedTreeShape)>,
    pub(crate) inline_tree_abi: Option<super::projected_tree::IndexedTreeAbiProjection>,
    pub(crate) forwarded_tree: Option<super::projected_tree::IndexedTreeForward>,
    pub(crate) forwarded_checked: BTreeSet<usize>,
    pub(crate) forwarded_other_checked: BTreeSet<usize>,
    pub(crate) checked_indexed_alternatives: Option<CheckedIndexedAlternatives>,
    pub(crate) received_trees: BTreeMap<usize, super::projected_tree::IndexedTreeInput>,
    pub(crate) formal_trees: BTreeMap<usize, super::projected_tree::IndexedTreeInput>,
    pub(crate) tree_handoffs: BTreeMap<usize, super::projected_tree::IndexedTreeHandoff>,
    pub(crate) tree_handoff_inputs: BTreeSet<super::projected_tree::IndexedTreeInputKey>,
    pub(crate) conditional_handoff_inputs: BTreeMap<ReferenceBindingId, super::projected_tree::IndexedTreeInputKey>,
    pub(crate) received_block_releases: BTreeMap<usize, Vec<(ReferenceBindingId, ScalarType)>>,
    pub(crate) indexed_branch_releases: BTreeMap<usize, Vec<(ReferenceBindingId, ScalarType)>>,
    pub(crate) recover_standard_origin: bool,
    pub(crate) indexed_plain_releases: BTreeMap<ReferenceBindingId, ScalarType>,
    pub(crate) detached_releases: BTreeMap<ProjectedFieldLane, ReferenceBindingId>,
    pub(crate) vacant_releases: BTreeSet<ProjectedFieldLane>,
}

impl ClosedProjectedOwner {
    pub(in crate::scalar) fn owns_checked_input_result(&self, point: CfgPointId, receipt: &super::IndexedOwnerBorrow) -> bool {
        let planned = self.returning.as_ref().filter(|result| result.checked_reference && result.read == point)
            .and_then(|result| result.indexed.as_ref())
            .or_else(|| self.checked_indexed_alternatives.as_ref()?.arms.get(&point));
        planned.is_some_and(|result| {
            let actual = &result.backing;
            actual.address == receipt.address.0 && actual.owner == receipt.owner && actual.field == receipt.field
                && actual.element == receipt.element && actual.prefix == receipt.prefix && actual.row == receipt.row
                && actual.place == receipt.issuance.0 && actual.selector == receipt.selector.0 && actual.mode == receipt.mode
        })
    }

    pub(crate) fn result_tree_shape(&self) -> Option<&super::projected_tree::IndexedTreeShape> {
        self.returning_tree.as_ref().map(|(_, _, shape)| shape)
            .or_else(|| self.forwarded_tree.as_ref().map(|tree| &tree.shape))
    }
}

#[cfg(test)]
#[derive(Debug)]
pub(in crate::scalar) struct ProjectedExtentEdges {
    pub(in crate::scalar) frontier: CfgPointId,
    pub(in crate::scalar) incoming: Rc<[(CfgPointId, PreparedExtent)]>,
}

#[cfg(test)]
#[derive(Debug)]
pub(in crate::scalar) struct PreparedProjectedAccess<'a> {
    pub(in crate::scalar) owner: &'a ReferenceBindingId,
    pub(in crate::scalar) field: &'a ScalarStructFieldId,
    pub(in crate::scalar) place: OccurrenceOrdinal,
    pub(in crate::scalar) index: OccurrenceOrdinal,
    pub(in crate::scalar) evaluated_index: CfgPointId,
    pub(in crate::scalar) store_rhs: Option<CfgPointId>,
    pub(in crate::scalar) extents: ProjectedExtentEdges,
}

#[cfg(test)]
#[derive(Debug)]
pub(in crate::scalar) struct PreparedProjectedRelease<'a> {
    pub(in crate::scalar) owner: &'a ReferenceBindingId,
    pub(in crate::scalar) field: &'a ScalarStructFieldId,
    pub(in crate::scalar) exit: CfgPointId,
    pub(in crate::scalar) extents: ProjectedExtentEdges,
}

#[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq)]
enum Probe<'a> {
    Before(CfgPointId, &'a ReferenceBindingId, &'a [ScalarStructFieldId]),
    After(CfgPointId, &'a ReferenceBindingId, &'a [ScalarStructFieldId]),
    Value(CfgPointId, &'a [ScalarStructFieldId]),
}

#[derive(Clone, Copy)]
enum Dependencies<'a> {
    One(Probe<'a>),
    Incoming(&'a [CfgPointId], &'a ReferenceBindingId, &'a [ScalarStructFieldId]),
}

impl<'a> Dependencies<'a> {
    fn iter(self) -> impl Iterator<Item = Probe<'a>> {
        let (one, incoming) = match self {
            Self::One(probe) => (Some(probe), None),
            Self::Incoming(edges, owner, fields) => (None, Some(
                edges.iter().map(move |&edge| Probe::After(edge, owner, fields)),
            )),
        };
        one.into_iter().chain(incoming.into_iter().flatten())
    }
}

enum Step<'a> {
    Extent(PreparedExtent),
    Depends(Dependencies<'a>),
}

#[cfg(test)]
#[derive(Default)]
struct ForwardedExtentCache {
    frontiers: HashMap<CfgPointId, CfgPointId>,
    edges: HashMap<CfgPointId, Option<Rc<[(CfgPointId, PreparedExtent)]>>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum RecordCallEndpoint {
    Bind { destination: ReferenceBindingId, point: CfgPointId },
    ReturnOutput { point: CfgPointId },
    ReturnArm { exit: CfgPointId, join: CfgPointId },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::scalar) struct FormalRecordMoveReceipt {
    source: ReferenceBindingId,
    moved: CfgPointId,
    call: CfgPointId,
    ordinal: OccurrenceOrdinal,
    endpoint: RecordCallEndpoint,
}

enum RecordInputOrigin {
    Fresh,
    Formal(FormalRecordMoveReceipt),
}

struct RecordInputReceipt {
    destination: ReferenceBindingId,
    caller: CfgPointId,
    ordinal: OccurrenceOrdinal,
    fields: BTreeMap<ScalarStructFieldId, ScalarType>,
    origin: RecordInputOrigin,
}

// Construct only at a requested private preparation query. The ordinary builder
// neither computes a second CFG nor traverses every join.
pub(in crate::scalar) struct ProjectedExtents<'a> {
    cfg: &'a ScalarReferenceCfg,
    facts: &'a CallablePointFacts,
    predecessors: Vec<Vec<CfgPointId>>,
    initialized: HashMap<CfgPointId, Option<CfgPointId>>,
    expression_at: HashMap<CfgPointId, Option<OccurrenceOrdinal>>,
    installed: HashMap<CfgPointId, Option<(OccurrenceOrdinal, CfgPointId)>>,
    record_inputs: BTreeMap<CfgPointId, RecordInputReceipt>,
    #[cfg(test)]
    authored_accesses: HashMap<OccurrenceOrdinal, Option<CfgPointId>>,
    #[cfg(test)]
    forwarded: RefCell<BTreeMap<(ReferenceBindingId, ScalarStructFieldId), ForwardedExtentCache>>,
}

impl<'a> ProjectedExtents<'a> {
    pub(in crate::scalar) fn new(cfg: &'a ScalarReferenceCfg, facts: &'a CallablePointFacts) -> Option<Self> {
        facts.scope_exit_bindings.as_ref()?;
        let mut predecessors = vec![Vec::new(); cfg.points.len()];
        for point in &cfg.points {
            for &successor in &point.successors {
                predecessors.get_mut(successor.0)?.push(point.id);
            }
        }
        let mut initialized = HashMap::new();
        for definition in facts.definitions.values() {
            let (bind, value) = match *definition {
                BindingDefinition::Initialized { bind, value } if !facts.generated_array_bindings.contains_key(&bind) =>
                    (bind, Some(value)),
                BindingDefinition::Initialized { bind, .. } => (bind, None),
                BindingDefinition::Allocation { bind } => {
                    let value = facts.generated_array_bindings.get(&bind).copied().filter(|value|
                        facts.generated_array_extents.contains_key(value)
                            && matches!(cfg.points.get(bind.0).map(|point| &point.kind),
                                Some(CfgPointKind::Bind { binding }) if cfg.allocations.contains(binding)));
                    (bind, value)
                }
            };
            initialized.entry(bind).and_modify(|value| *value = None).or_insert(value);
        }
        let mut expression_at = HashMap::new();
        for (&ordinal, &point) in &facts.evaluations {
            if matches!(cfg.points.get(point.0).map(|point| &point.kind), Some(CfgPointKind::ReadPlace { .. })) {
                expression_at.entry(point).and_modify(|value| *value = None).or_insert(Some(ordinal));
            }
        }
        let mut installed = HashMap::new();
        for (&ordinal, &FrozenInstall { rhs, install }) in &facts.installs {
            installed.entry(install).and_modify(|rhs| *rhs = None).or_insert(Some((ordinal, rhs)));
        }
        #[cfg(test)]
        let mut authored_accesses = HashMap::new();
        #[cfg(test)]
        for (&point, access) in &facts.projected_array_accesses {
            authored_accesses.entry(access.place).and_modify(|point| *point = None).or_insert(Some(point));
        }
        Some(Self { cfg, facts, predecessors, initialized, installed, expression_at, record_inputs: BTreeMap::new(),
            #[cfg(test)]
            authored_accesses,
            #[cfg(test)]
            forwarded: RefCell::default(),
        })
    }

    #[cfg(test)]
    pub(in crate::scalar) fn incoming(
        &self, point: CfgPointId, owner: &ReferenceBindingId, fields: &[ScalarStructFieldId],
    ) -> Option<Vec<(CfgPointId, PreparedExtent)>> {
        let incoming = self.predecessors.get(point.0)?;
        if fields.is_empty() || incoming.is_empty() { return None; }
        let mut previous = None;
        let mut memo = BTreeMap::new();
        incoming.iter().map(|&edge| {
            // The index is built in CFG point order. A duplicate edge cannot
            // stand as a separate incoming ownership witness.
            if edge >= point || previous.is_some_and(|before| before >= edge) { return None; }
            previous = Some(edge);
            Some((edge, self.resolve(Probe::After(edge, owner, fields), &mut memo)?))
        }).collect()
    }

    // The selected access obtains the existing evaluated index and the
    // constructor's exact extent; it does not certify index < extent.
    #[cfg(test)]
    pub(in crate::scalar) fn access_at_place(&self, place: OccurrenceOrdinal) -> Option<PreparedProjectedAccess<'a>> {
        self.access(self.authored_accesses.get(&place).copied().flatten()?)
    }

    #[cfg(test)]
    pub(in crate::scalar) fn access(&self, point: CfgPointId) -> Option<PreparedProjectedAccess<'a>> {
        let authored = self.checked_access_shape(point)?;
        let extents = self.forwarded_edges(point, &authored.owner, &authored.field)?;
        Some(PreparedProjectedAccess { owner: &authored.owner, field: &authored.field, place: authored.place,
            index: authored.index, evaluated_index: authored.evaluated_index, store_rhs: authored.store_rhs, extents })
    }

    fn checked_access_shape(&self, point: CfgPointId) -> Option<&'a ProjectedArrayAccess> {
        use CfgPointKind as K;
        let authored = self.facts.projected_array_accesses.get(&point)?;
        let event = self.cfg.points.get(point.0)?;
        let target = match (&event.kind, authored.store_rhs) {
            (K::ReadPlace { candidates, pointer_point: None, reads_origin: false, .. }, None) =>
                match candidates.as_slice() { [place] => place, _ => return None },
            (K::Borrow { place, loan }, None)
                if self.facts.projected_checked_result_addresses.contains_key(&point)
                    && loan.origin_place == *place && loan.parent.is_none() => place,
            (K::Assign { target, rhs_point, .. }, Some(rhs)) if *rhs_point == rhs
                && self.facts.installs.get(&authored.place) == Some(&FrozenInstall { rhs, install: point })
                && self.installed.get(&point).copied().flatten().map(|(_, rhs)| rhs) == Some(rhs)
                && self.install_corridor(rhs, authored.evaluated_index, &[]).is_some() => target,
            _ => return None,
        };
        let exact = match (&authored.detached_from, target.projections.as_slice()) {
            (None, [ReferencePlaceProjection::Field(crate::scalar::ScalarFieldReference::Resolved(field)),
                ReferencePlaceProjection::Index(_)]) => field == &authored.field,
            (Some(source), [ReferencePlaceProjection::Index(_)]) =>
                self.facts.detached_projected_arrays.get(&authored.owner)
                    .is_some_and(|(actual, field)| actual == source && field == &authored.field),
            _ => false,
        };
        if !exact || authored.owner != target.binding
            || self.facts.evaluations.get(&authored.index) != Some(&authored.evaluated_index)
        { return None; }
        self.install_corridor(authored.evaluated_index, point, &[])?;
        Some(authored)
    }

    // Retirement is only a candidate for the compiler's existing scope-exit
    // action, not authority to emit a second free or change cleanup ordering.
    #[cfg(test)]
    pub(in crate::scalar) fn scope_release<'site>(
        &self, exit: CfgPointId, owner: &'site ReferenceBindingId, field: &'site ScalarStructFieldId,
    ) -> Option<PreparedProjectedRelease<'site>> {
        if !matches!(self.cfg.points.get(exit.0)?.kind, CfgPointKind::ScopeExit)
            || !self.facts.scope_exit_bindings.as_ref()?.get(&exit)?.contains(owner)
        { return None; }
        Some(PreparedProjectedRelease { owner, field, exit, extents: self.forwarded_edges(exit, owner, field)? })
    }

    // Read/index preparation and plain scalar stores after an earlier join
    // don't erase the relation between its incoming edge and the extent.
    // Stop at the first event that could change the selected owner, at a
    // split, or before an unknown edge: never infer a frontier by ID alone.
    #[cfg(test)]
    fn forwarded_edges(
        &self, operation: CfgPointId, owner: &ReferenceBindingId, field: &ScalarStructFieldId,
    ) -> Option<ProjectedExtentEdges> {
        use CfgPointKind as K;
        let mut cached = self.forwarded.borrow_mut();
        let path = cached.entry((owner.clone(), field.clone())).or_default();
        let mut traversed = Vec::new();
        let mut frontier = operation;
        loop {
            if let Some(&known) = path.frontiers.get(&frontier) {
                frontier = known;
                break;
            }
            traversed.push(frontier);
            let [prior] = self.predecessors.get(frontier.0)?.as_slice() else { break; };
            let candidate = self.cfg.points.get(prior.0)?;
            if *prior >= frontier || candidate.successors.as_slice() != [frontier] { break; }
            let neutral = match &candidate.kind {
                K::Read { .. } | K::Join
                | K::Evaluate(ScalarExpression::Integer { .. } | ScalarExpression::Boolean { .. }) => true,
                K::Bind { binding } => binding != owner,
                K::ScopeExit => !self.facts.scope_exit_bindings.as_ref()?.get(prior)
                    .is_some_and(|leaving| leaving.contains(owner)),
                K::ReadPlace { pointer_point: None, reads_origin: false, .. } =>
                    self.same_projected_access(*prior, owner, field, false),
                K::Assign { .. } => self.same_projected_access(*prior, owner, field, true),
                _ => false,
            };
            if !neutral { break; }
            frontier = *prior;
        }
        path.frontiers.extend(traversed.into_iter().map(|point| (point, frontier)));
        let incoming = path.edges.entry(frontier).or_insert_with(||
            self.incoming(frontier, owner, std::slice::from_ref(field)).map(Rc::from)).clone()?;
        Some(ProjectedExtentEdges { frontier, incoming })
    }

    #[cfg(test)]
    fn same_projected_access(
        &self, point: CfgPointId, owner: &ReferenceBindingId, field: &ScalarStructFieldId, write: bool,
    ) -> bool {
        self.facts.projected_array_accesses.get(&point).is_some_and(|site| {
            &site.owner == owner && &site.field == field && match site.store_rhs {
                None => !write,
                Some(rhs) => write && self.facts.installs.get(&site.place) == Some(&FrozenInstall { rhs, install: point })
                    && self.installed.get(&point).copied().flatten().map(|(_, rhs)| rhs) == Some(rhs),
            }
        })
    }

    fn local_record_choice(&self, join: CfgPointId, bind: CfgPointId)
        -> Option<(&ScalarStructId, [RecordChoiceArm<'_>; 2])>
    {
        use CfgPointKind as K;
        let node = self.cfg.points.get(join.0)?;
        if node.successors.as_slice() != [bind] || self.predecessors.get(bind.0)?.as_slice() != [join]
            || !matches!(node.kind, K::Join | K::ConditionalOutput { .. })
        { return None; }
        let arms = self.facts.conditional_record_arms.get(&join)?;
        let exits = self.facts.scope_exit_bindings.as_ref()?;
        let qualify = |(ordinal, read, end): (OccurrenceOrdinal, CfgPointId, CfgPointId)| {
            if self.facts.evaluations.get(&ordinal) != Some(&read) { return None; }
            let moved = point_of_exact_move(self.cfg, read)?;
            let point = self.cfg.points.get(moved.0)?;
            let endpoint = self.cfg.points.get(end.0)?;
            let K::Move { owner, place, ty: ScalarType::Struct(structure) } = &point.kind else { return None; };
            if &place.binding != owner || !place.projections.is_empty()
                || point.scope != endpoint.scope || !matches!(endpoint.kind, K::ScopeExit)
                || point.successors.as_slice() != [end] || endpoint.successors.as_slice() != [join]
            { return None; }
            let local = exits.get(&end).is_some_and(|leaving| leaving.contains(owner));
            Some((structure, RecordChoiceArm { owner, read, moved, end, ordinal: ordinal.0, local }))
        };
        let (structure, first) = qualify(arms[0])?;
        let (right_type, second) = qualify(arms[1])?;
        let incoming = self.predecessors.get(join.0)?;
        if first.end == second.end || incoming.len() != 2 || !incoming.contains(&first.end)
            || !incoming.contains(&second.end) || structure != right_type
            || (first.owner == second.owner && (first.local || second.local))
        { return None; }
        if first.owner != second.owner && (!first.local || !second.local) {
            // The surviving cleanup has the exact common authored
            // endpoint; neither unselected backing may be released at the
            // inner choice join. Branch-local choices have no complement.
            let K::Bind { binding } = &self.cfg.points.get(bind.0)?.kind else { return None; };
            let endpoint = self.ordinary_owner_exit(binding)?;
            if [first, second].into_iter().filter(|arm| !arm.local)
                .any(|arm| self.ordinary_owner_exit(arm.owner) != Some(endpoint))
            { return None; }
        }
        Some((structure, [first, second]))
    }

    fn ordinary_owner_exit(&self, owner: &ReferenceBindingId) -> Option<(CfgPointId, usize)> {
        use CfgPointKind as K;
        let declarations = self.facts.definitions.iter().filter_map(|(&(block, _, _), def)| {
            let bind = match *def { BindingDefinition::Allocation { bind } | BindingDefinition::Initialized { bind, .. } => bind };
            let node = self.cfg.points.get(bind.0)?;
            matches!(&node.kind, K::Bind { binding } if binding == owner).then_some((block, node))
        }).collect::<Vec<_>>();
        let [(block, declaration)] = declarations.as_slice() else { return None; };
        let mut endpoints = self.facts.scope_exit_bindings.as_ref()?.iter().filter_map(|(&end, leaving)| {
            let scope = self.cfg.points.get(end.0)?;
            (end > declaration.id && scope.scope == declaration.scope && matches!(scope.kind, K::ScopeExit)
                && leaving.contains(owner)).then_some(end)
        });
        let end = endpoints.next()?;
        endpoints.next().is_none().then_some((end, block.0))
    }

    // Follow only exact whole-value binding moves of this nominal struct.
    // The same aggregate before and after relocation identifies one
    // retirement, while different aggregates keep separate field lanes.
    fn retirement_owners<'b>(
        &'b self, exit: CfgPointId,
        anchors: impl IntoIterator<Item = (&'b ScalarStructId, &'b ReferenceBindingId)>,
        returned_scope_exits: &BTreeMap<&'b ReferenceBindingId, CfgPointId>,
    ) -> Option<BTreeSet<(&'b ScalarStructId, &'b ReferenceBindingId)>> {
        use CfgPointKind as K;
        let leaving = self.facts.scope_exit_bindings.as_ref()?.get(&exit)?;
        let mut successors = BTreeMap::new();
        for (&bind, &value) in &self.initialized {
            let Some(value) = value else { continue; };
            let (moved, structure, source) = if let Some(moved) = point_of_exact_move(self.cfg, value) {
                let K::Move { owner: source, place, ty: ScalarType::Struct(structure), .. } =
                    &self.cfg.points.get(moved.0)?.kind else { continue; };
                if !place.projections.is_empty() { continue; }
                (moved, structure, source)
            } else if let Some((structure, [left, right])) = self.local_record_choice(value, bind) {
                let K::Bind { binding: destination } = &self.cfg.points.get(bind.0)?.kind else { continue; };
                let mut insert = |source| {
                    successors.entry((structure, source)).and_modify(|entry| *entry = None)
                        .or_insert((source != destination && value < bind).then_some(destination));
                };
                insert(left.owner);
                if left.owner != right.owner { insert(right.owner); }
                continue;
            } else { continue; };
            let K::Bind { binding: destination } = &self.cfg.points.get(bind.0)?.kind else { continue; };
            // This index only nominates the exit binding. closed_lineage
            // checks the actual frozen install corridor for each reached move.
            successors.entry((structure, source)).and_modify(|entry| *entry = None)
                .or_insert((source != destination && moved < bind).then_some(destination));
        }

        for input in self.record_inputs.values() {
            if let RecordInputOrigin::Formal(receipt) = &input.origin {
                let nominal = &input.fields.first_key_value()?.0.structure;
                let RecordCallEndpoint::Bind { destination, point } = &receipt.endpoint else { return None; };
                let candidate = (destination == &input.destination && receipt.moved < *point)
                    .then_some(destination);
                successors.entry((nominal, &receipt.source)).and_modify(|entry| *entry = None)
                    .or_insert(candidate);
            }
        }
        let mut terminals = BTreeSet::new();
        let mut memo = BTreeMap::new();
        for (structure, mut owner) in anchors {
            let mut pending = BTreeSet::new();
            while let Some(successor) = successors.get(&(structure, owner)) {
                if let Some(&known) = memo.get(&(structure, owner)) {
                    owner = known;
                    break;
                }
                if !pending.insert(owner) { return None; }
                owner = (*successor)?;
            }
            if let Some(end) = returned_scope_exits.get(owner) {
                if !self.facts.scope_exit_bindings.as_ref()?.get(end)?.contains(owner) { return None; }
            } else if !leaving.contains(owner) { self.ordinary_owner_exit(owner)?; }
            terminals.insert((structure, owner));
            memo.extend(pending.into_iter().map(|source| ((structure, source), owner)));
        }
        (!terminals.is_empty()).then_some(terminals)
    }

    // Certify a complete ordinary lifecycle for a direct local field.
    // Every use of its owners must be represented by a value transfer or by
    // one of the checked index operations. This is deliberately separate
    // from the useful but narrower backward source-origin query.
    pub(in crate::scalar) fn closed_owners(
        &self, lanes: &BTreeMap<ScalarStructFieldId, ScalarType>,
        borrows: HashMap<usize, EmittableProjectedBorrow>,
    ) -> Option<ClosedProjectedOwner> {
        self.closed_owners_with_return(lanes, borrows, None, None, None, None, None, &BTreeSet::new())
    }

    // A reference returned into a projected array does not own the
    // address as a standalone allocation. Identify the carrier and
    // originating checked borrow before choosing any return ABI.
    pub(in crate::scalar) fn checked_returned_backing(
        &self, ordinal: OccurrenceOrdinal,
    ) -> Option<(CfgPointId, CfgPointId, &ReferenceBindingId, &ScalarStructFieldId)> {
        use CfgPointKind as K;
        let &issue = self.facts.evaluations.get(&ordinal)?;
        let (origin, source, field) = self.checked_backing_origin(issue, ordinal)?;
        let issued = self.cfg.points.get(issue.0)?;
        let [output] = issued.successors.as_slice() else { return None; };
        let output = self.cfg.points.get(output.0)?;
        if !matches!(output.kind, K::ReturnOutput { output: 0, value_point, checked: true } if value_point == issue)
            || !output.possible_origins.as_ref()
                .is_some_and(|origins| origins.len() == 1 && origins.contains(&origin))
        { return None; }
        Some((issue, output.id, source, field))
    }

    fn checked_backing_origin(
        &self, issue: CfgPointId, ordinal: OccurrenceOrdinal,
    ) -> Option<(crate::scalar::ReferenceOriginId, &ReferenceBindingId, &ScalarStructFieldId)> {
        use CfgPointKind as K;
        let (origin, source, field) = if let Some(&(expression, origin)) =
            self.facts.projected_checked_result_addresses.get(&issue)
        {
            if expression != ordinal { return None; }
            let access = self.checked_access_shape(issue)?;
            (origin, access.detached_from.as_ref().unwrap_or(&access.owner), &access.field)
        } else {
            let (receipt, place) = self.facts.indexed_checked_result_addresses.get(&issue)?;
            if receipt.address != ordinal { return None; }
            let evaluated = *self.facts.evaluations.get(&place.selector)?;
            self.install_corridor(evaluated, issue, &[])?;
            (receipt.origin, &receipt.owner, &receipt.field)
        };
        let issued = self.cfg.points.get(issue.0)?;
        if !issued.possible_origins.as_ref().is_some_and(|origins| origins.len() == 1 && origins.contains(&origin)) {
            return None;
        }
        let K::Borrow { place, loan } = &issued.kind else { return None; };
        if !matches!(self.cfg.facts.get(origin.0), Some(crate::scalar::ReferenceOrigin::Fresh { allocation, loan: recorded })
            if loan == recorded && allocation.declaration_span == place.binding.declaration_span
                && allocation.function_span == place.binding.function_span && allocation.source == place.binding.source)
        { return None; }
        Some((origin, source, field))
    }

    pub(in crate::scalar) fn detached_return_field(&self, ordinal: OccurrenceOrdinal) -> Option<&ScalarStructFieldId> {
        let &read = self.facts.evaluations.get(&ordinal)?;
        let CfgPointKind::Read { binding } = &self.cfg.points.get(read.0)?.kind else { return None; };
        self.facts.detached_projected_arrays.get(binding).map(|(_, field)| field)
    }

    pub(in crate::scalar) fn closed_returned_owner(
        &self, lanes: &BTreeMap<ScalarStructFieldId, ScalarType>, ordinal: OccurrenceOrdinal,
    ) -> Option<ClosedProjectedOwner> {
        use CfgPointKind as K;
        let &read = self.facts.evaluations.get(&ordinal)?;
        let K::Read { binding } = &self.cfg.points.get(read.0)?.kind else { return None; };
        let (source, field) = self.facts.detached_projected_arrays.get(binding)?;
        if !lanes.contains_key(field) { return None; }
        let moved = point_of_exact_move(self.cfg, read)?;
        let [output] = self.cfg.points.get(moved.0)?.successors.as_slice() else { return None; };
        if !matches!(self.cfg.points.get(output.0)?.kind,
            K::ReturnOutput { output: 0, value_point, checked: false } if value_point == read)
        { return None; }
        self.closed_owners_with_return(lanes, HashMap::new(), Some(EmittableProjectedReturn {
            owner: binding.clone(), source: source.clone(), field: field.clone(),
            ordinal: ordinal.0, checked_reference: false, indexed: None, read, moved, output: *output,
        }), None, None, None, None, &BTreeSet::new())
    }

    // Both call edges must transfer the same whole binding read by the
    // argument/result expression. Field reads are not formal-owner moves.
    fn whole_formal_move(
        &self, read: CfgPointId,
    ) -> Option<(&ReferenceBindingId, CfgPointId, &ScalarType, &[CfgPointId])> {
        use CfgPointKind as K;
        let K::Read { binding } = &self.cfg.points.get(read.0)?.kind else { return None; };
        let moved = self.cfg.points.get(point_of_exact_move(self.cfg, read)?.0)?;
        let K::Move { ty, .. } = &moved.kind else { return None; };
        Some((binding, moved.id, ty, &moved.successors))
    }

    // Source-side call proof, independent of the result's Bind/ReturnOutput.
    // This only authenticates the edge; it cannot mint backing or prove a
    // different endpoint received the descriptor.
    fn exact_direct_formal_argument(
        &self, call: CfgPointId,
    ) -> Option<(&ReferenceBindingId, CfgPointId, &ScalarType)> {
        use CfgPointKind as K;
        let node = self.cfg.points.get(call.0)?;
        let K::Call { output: 0, argument_points, target: super::super::ResolvedCallTarget::ModuleCallable {
            concrete: super::super::ConcreteCallSelection::Declaration, .. }, .. }
            = &node.kind else { return None; };
        let [read] = argument_points.as_slice() else { return None; };
        let (binding, moved, ty, successors) = self.whole_formal_move(*read)?;
        if successors != [call] || self.predecessors.get(call.0)?.as_slice() != [moved] {
            return None;
        }
        Some((binding, moved, ty))
    }

    pub(in crate::scalar) fn direct_owned_array_argument(
        &self, call: CfgPointId, element: &ScalarType,
    ) -> Option<ReferenceBindingId> {
        let (binding, _, ty) = self.exact_direct_formal_argument(call)?;
        matches!(ty, ScalarType::RuntimeArray { element: actual, .. }
            if actual.as_ref() == element).then(|| binding.clone())
    }

    pub(in crate::scalar) fn censused_record_call(
        &self, ordinal: OccurrenceOrdinal, declaration: &wosy_syntax::SourceSpan,
    ) -> Option<CfgPointId> {
        let call = self.cfg.primary_call_point(ordinal)?;
        if self.facts.evaluations.get(&ordinal) != Some(&call)
            || !matches!(&self.cfg.points.get(call.0)?.kind, CfgPointKind::Call {
                output: 0, target: ResolvedCallTarget::ModuleCallable {
                    source, declaration_span, concrete: super::super::ConcreteCallSelection::Declaration,
                }, ..
            } if source == &declaration.source && declaration_span == &declaration.range)
        { return None; }
        Some(call)
    }

    // Endpoint receipts are deliberately distinct: a bind creates a lexical
    // destination; a root output leaves the callable and does not.
    fn exact_record_call_bind(
        &self, call: CfgPointId,
    ) -> Option<(&ReferenceBindingId, CfgPointId, OccurrenceOrdinal, &ScalarStructId)> {
        let mut candidates = self.facts.owning_record_call_receivers.iter()
            .filter(|(_, (point, _, _, _))| *point == call);
        let (owner, (_, bind, ordinal, structure)) = candidates.next()?;
        let caller = self.cfg.points.get(call.0)?;
        if candidates.next().is_some()
            || !matches!(caller.kind, CfgPointKind::Call { output: 0, .. })
            || caller.successors.as_slice() != [*bind]
            || !matches!(&self.cfg.points.get(bind.0)?.kind,
                CfgPointKind::Bind { binding } if binding == owner)
            || self.initialized.get(bind).copied().flatten() != Some(call)
            || self.predecessors.get(bind.0)?.as_slice() != [call]
            || self.facts.evaluations.get(ordinal) != Some(&call)
        { return None; }
        Some((owner, *bind, *ordinal, structure))
    }

    fn exact_unchecked_root_output(&self, output: CfgPointId, value: CfgPointId) -> Option<()> {
        let endpoint = self.cfg.points.get(output.0)?;
        (endpoint.scope == crate::scalar::ReferenceScopeId(0)
            && matches!(endpoint.kind, CfgPointKind::ReturnOutput {
                output: 0, value_point, checked: false,
            } if value_point == value)).then_some(())
    }

    // Syntactic/lifecycle anti-confusion proof only. An exact move is not
    // grant to emit a descriptor transport; the callee and every site still
    // need a single compatible semantic/ABI proof.
    fn formal_record_call_receipt(
        &self, call: CfgPointId, ordinal: OccurrenceOrdinal, nominal: &ScalarStructId,
    ) -> Option<FormalRecordMoveReceipt> {
        if self.cfg.primary_call_point(ordinal)? != call
            || self.facts.evaluations.get(&ordinal) != Some(&call)
        { return None; }
        let (source, moved, ty) = self.exact_direct_formal_argument(call)?;
        if !matches!(ty, ScalarType::Struct(actual) if actual == nominal) { return None; }
        let endpoint = if let Some((destination, point, authored, structure)) = self.exact_record_call_bind(call) {
            if authored != ordinal || structure != nominal || destination == source { return None; }
            RecordCallEndpoint::Bind { destination: destination.clone(), point }
        } else {
            let [point] = self.cfg.points.get(call.0)?.successors.as_slice() else { return None; };
            if self.predecessors.get(point.0)?.as_slice() != [call] { return None; }
            if self.exact_unchecked_root_output(*point, call).is_some() {
                RecordCallEndpoint::ReturnOutput { point: *point }
            } else {
                let exit = self.cfg.points.get(point.0)?;
                let [join] = exit.successors.as_slice() else { return None; };
                let [output] = self.cfg.points.get(join.0)?.successors.as_slice() else { return None; };
                self.exact_unchecked_root_output(*output, *join)?;
                let arms = self.facts.conditional_record_arms.get(join)?;
                if !matches!(exit.kind, CfgPointKind::ScopeExit)
                    || exit.scope != self.cfg.points.get(call.0)?.scope
                    || !arms.contains(&(ordinal, call, *point)) { return None; }
                RecordCallEndpoint::ReturnArm { exit: *point, join: *join }
            }
        };
        Some(FormalRecordMoveReceipt { source: source.clone(), moved, call, ordinal, endpoint })
    }

    pub(in crate::scalar) fn transport_record_call(
        receipt: &FormalRecordMoveReceipt, stamp: RecordDescriptorStamp,
    ) -> ClosedFormalRecordCall {
        ClosedFormalRecordCall {
            owner: receipt.source.clone(), stamp,
            tail: !matches!(&receipt.endpoint, RecordCallEndpoint::Bind { .. }),
        }
    }

    pub(in crate::scalar) fn censused_formal_record_move(
        &self, ordinal: OccurrenceOrdinal, declaration: &wosy_syntax::SourceSpan, nominal: &ScalarStructId,
    ) -> Option<FormalRecordMoveReceipt> {
        let call = self.censused_record_call(ordinal, declaration)?;
        self.formal_record_call_receipt(call, ordinal, nominal)
    }

    // Callee half only: identify the unique whole-value move of the formal
    // into the result. A matching caller-side move and descriptor ABI are
    // still required before admitting any call.
    pub(in crate::scalar) fn direct_owned_formal_return(
        &self, occurrence: OccurrenceOrdinal, parameter: crate::ByteSpan, input: &ScalarType,
    ) -> Option<()> {
        use CfgPointKind as K;
        let &read = self.facts.evaluations.get(&occurrence)?;
        let (binding, moved, ty, successors) = self.whole_formal_move(read)?;
        let [output] = successors else { return None; };
        if binding.declaration_span != parameter
            || !match (ty, input) {
                (ScalarType::RuntimeArray { element: actual, .. },
                 ScalarType::RuntimeArray { element: expected, .. }) => actual == expected,
                (ScalarType::Struct(actual), ScalarType::Struct(expected)) => actual == expected,
                _ => false,
            }
        { return None; }
        self.exact_unchecked_root_output(*output, read)?;
        self.cfg.points.iter().all(|point| match point.kind {
            K::Entry | K::ScopeEnter | K::ScopeExit | K::Return => true,
            K::Read { .. } => point.id == read,
            K::Move { .. } => point.id == moved,
            K::ReturnOutput { .. } => point.id == *output,
            _ => false,
        }).then_some(())
    }

    pub(in crate::scalar) fn direct_array_return(
        &self, ordinal: OccurrenceOrdinal, ty: &ScalarType,
    ) -> Option<ClosedDirectArrayReturn> {
        use CfgPointKind as K;
        let ScalarType::RuntimeArray { element, .. } = ty else { return None; };
        let &read = self.facts.evaluations.get(&ordinal)?;
        let node = self.cfg.points.get(read.0)?;
        let K::Read { binding: owner } = &node.kind else { return None; };
        let moved = point_of_exact_move(self.cfg, read)?;
        let move_point = self.cfg.points.get(moved.0)?;
        if !matches!(&move_point.kind, K::Move { ty: actual, .. }
            if matches!(actual, ScalarType::RuntimeArray { element: other, .. } if other == element)) { return None; }
        let [output] = move_point.successors.as_slice() else { return None; };
        if !matches!(self.cfg.points.get(output.0)?.kind, K::ReturnOutput {
            output: 0, value_point, checked: false,
        } if value_point == read)
        { return None; }
        // Walk only whole moves into fresh lexical owners. A rebind is not
        // a definition of the allocation represented by this receipt.
        let mut construction_owner = owner;
        if !self.cfg.allocations.contains(owner) {
            let mut seen = BTreeSet::new();
            while !self.cfg.allocations.contains(construction_owner) {
                if !seen.insert(construction_owner) { return None; }
                let mut inputs = self.facts.direct_local_array_moves.values()
                    .filter(|(_, _, destination)| destination == construction_owner);
                let (occurrence, source, _) = inputs.next()?;
                if inputs.next().is_some() || *self.facts.evaluations.get(occurrence)? >= read {
                    return None;
                }
                construction_owner = source;
            }
            if self.cfg.points.iter().any(|point| matches!(&point.kind,
                K::Assign { target, .. } if target.projections.is_empty()
                    && (seen.contains(&target.binding) || &target.binding == construction_owner)))
            { return None; }
        }
        let mut storage = self.facts.definitions.iter().filter_map(|(&(block, item, position), definition)| {
            let BindingDefinition::Allocation { bind } = *definition else { return None; };
            matches!(&self.cfg.points.get(bind.0)?.kind, K::Bind { binding } if binding == construction_owner)
                .then_some(((block.0, item, position), bind))
        });
        let (binding_position, birth) = storage.next()?;
        if storage.next().is_some() || birth >= read
            || !self.facts.standard_projected_births.contains_key(&birth)
        { return None; }
        Some(ClosedDirectArrayReturn { owner: owner.clone(), construction_owner: construction_owner.clone(),
            output: ordinal.0, element: element.as_ref().clone(), binding_position, owned_formal: None })
    }

    pub(in crate::scalar) fn with_owning_record_input(
        mut self, call: CfgPointId, returned: &ClosedProjectedOwner,
    ) -> Option<Self> {
        let proof = returned.returning_record.as_ref()?;
        let (owner, bind, ordinal, structure) = self.exact_record_call_bind(call)?;
        // The fresh-creation proof may not impersonate a consumed source.
        // Exact formal transfers must take the separate descriptor route.
        if self.formal_record_call_receipt(call, ordinal, structure).is_some() { return None; }
        let fields = proof.fields.iter().map(|field| {
            (&field.structure == structure).then_some((field.clone(), returned.elements.get(field)?.clone()))
        }).collect::<Option<BTreeMap<_, _>>>()?;
        if fields.is_empty() || self.record_inputs.insert(bind, RecordInputReceipt {
            destination: owner.clone(), caller: call, ordinal, fields, origin: RecordInputOrigin::Fresh,
        }).is_some() {
            return None;
        }
        Some(self)
    }

    pub(in crate::scalar) fn with_formal_record_binds<'receipt>(
        mut self, receipts: &[&'receipt FormalRecordMoveReceipt], nominal: &ScalarStructId,
        lanes: &BTreeMap<ScalarStructFieldId, ScalarType>,
    ) -> Option<(Self, Option<&'receipt FormalRecordMoveReceipt>, BTreeMap<CfgPointId, &'receipt FormalRecordMoveReceipt>)> {
        let mut tail = None;
        let mut arms = BTreeMap::new();
        for &receipt in receipts {
            match &receipt.endpoint {
                RecordCallEndpoint::Bind { .. } =>
                    self = self.with_formal_record_bind(receipt, nominal, lanes)?,
                RecordCallEndpoint::ReturnOutput { .. } if tail.is_none() => tail = Some(receipt),
                RecordCallEndpoint::ReturnOutput { .. } => return None,
                RecordCallEndpoint::ReturnArm { .. } => {
                    if &self.formal_record_call_receipt(receipt.call, receipt.ordinal, nominal)? != receipt
                        || arms.insert(receipt.call, receipt).is_some() { return None; }
                }
            }
        }
        if tail.is_some() && !arms.is_empty() { return None; }
        Some((self, tail, arms))
    }

    fn with_formal_record_bind(
        mut self, receipt: &FormalRecordMoveReceipt, nominal: &ScalarStructId,
        lanes: &BTreeMap<ScalarStructFieldId, ScalarType>,
    ) -> Option<Self> {
        let RecordCallEndpoint::Bind { destination, point } = &receipt.endpoint else { return None; };
        if &self.formal_record_call_receipt(receipt.call, receipt.ordinal, nominal)? != receipt {
            return None;
        }
        let fields = lanes.iter().filter(|(field, _)| &field.structure == nominal)
            .map(|(field, element)| (field.clone(), element.clone())).collect::<BTreeMap<_, _>>();
        if fields.is_empty() || self.record_inputs.insert(*point, RecordInputReceipt {
            destination: destination.clone(), caller: receipt.call, ordinal: receipt.ordinal,
            fields, origin: RecordInputOrigin::Formal(receipt.clone()),
        }).is_some() { return None; }
        Some(self)
    }

    pub(in crate::scalar) fn closed_owning_record_return(
        &self, lanes: &BTreeMap<ScalarStructFieldId, ScalarType>, ordinal: OccurrenceOrdinal,
        structure: &ScalarStructId,
    ) -> Option<ClosedProjectedOwner> {
        self.closed_record_return_with_arms(lanes, ordinal, structure, &BTreeMap::new())
    }

    pub(in crate::scalar) fn closed_record_return_with_arms(
        &self, lanes: &BTreeMap<ScalarStructFieldId, ScalarType>, ordinal: OccurrenceOrdinal,
        structure: &ScalarStructId, arms: &BTreeMap<CfgPointId, &FormalRecordMoveReceipt>,
    ) -> Option<ClosedProjectedOwner> {
        use CfgPointKind as K;
        let fields: BTreeSet<_> = lanes.keys().filter(|field| &field.structure == structure).cloned().collect();
        if fields.is_empty() { return None; }
        let &root = self.facts.evaluations.get(&ordinal)?;
        let make_move = |value: CfgPointId, expression: OccurrenceOrdinal, end: Option<CfgPointId>| {
            let (binding, read, moved, formal_call) = if let Some(receipt) = arms.get(&value) {
                let RecordCallEndpoint::ReturnArm { exit, join } = &receipt.endpoint else { return None; };
                if end != Some(*exit) || *join != root || receipt.ordinal != expression { return None; }
                let K::Call { argument_points, .. } = &self.cfg.points.get(value.0)?.kind else { return None; };
                let [read] = argument_points.as_slice() else { return None; };
                (&receipt.source, *read, receipt.moved, Some(value))
            } else {
                let K::Read { binding } = &self.cfg.points.get(value.0)?.kind else { return None; };
                (binding, value, point_of_exact_move(self.cfg, value)?, None)
            };
            let transfer = self.cfg.points.get(moved.0)?;
            if !matches!(&transfer.kind, K::Move { ty: ScalarType::Struct(actual), owner, place }
                if actual == structure && owner == binding && &place.binding == binding && place.projections.is_empty())
                || self.facts.evaluations.get(&expression) != Some(&value)
            { return None; }
            let [next] = self.cfg.points.get(formal_call.unwrap_or(moved).0)?.successors.as_slice() else { return None; };
            let preexisting = if let Some(end) = end {
                let endpoint = self.cfg.points.get(end.0)?;
                let exits = self.facts.scope_exit_bindings.as_ref()?;
                let ends_here = exits.get(&end).is_some_and(|leaving| leaving.contains(binding));
                let ends_at_callable = exits.iter().any(|(point, leaving)|
                    self.cfg.points.get(point.0).is_some_and(|node| node.scope == crate::scalar::ReferenceScopeId(0))
                    && leaving.contains(binding));
                if *next != end || transfer.scope != endpoint.scope || !matches!(endpoint.kind, K::ScopeExit)
                    || !(ends_here || ends_at_callable)
                { return None; }
                !ends_here
            } else { false };
            Some((EmittableProjectedRecordMove {
                owner: binding.clone(), ordinal: expression.0, scope_exit: end, preexisting, read, moved, formal_call,
            }, *next))
        };
        let (movements, output) = if let Some(&arms) = self.facts.conditional_record_arms.get(&root) {
            let join = root;
            let [(then_expression, then_value, then_exit), (else_expression, else_value, else_exit)] = arms;
            if then_exit == else_exit || then_expression == else_expression {
                return None;
            }
            let root = self.cfg.points.get(join.0)?;
            let [output] = root.successors.as_slice() else { return None; };
            let predecessors = self.predecessors.get(join.0)?;
            if predecessors.len() != 2 || !predecessors.contains(&then_exit) || !predecessors.contains(&else_exit) {
                return None;
            }
            let (then_move, _) = make_move(then_value, then_expression, Some(then_exit))?;
            let (else_move, _) = make_move(else_value, else_expression, Some(else_exit))?;
            if then_move.moved == else_move.moved { return None; }
            (vec![then_move, else_move], *output)
        } else {
            let (movement, output) = make_move(root, ordinal, None)?;
            (vec![movement], output)
        };
        if movements.iter().filter(|m| m.formal_call.is_some()).count() != arms.len() { return None; }
        self.exact_unchecked_root_output(output, root)?;
        self.closed_owners_with_return(lanes, HashMap::new(), None, None, None, None,
            Some(EmittableProjectedRecordReturn { ordinal: ordinal.0, fields, movements, output }), &BTreeSet::new())
    }

    pub(in crate::scalar) fn closed_formal_record_tail(
        &self, lanes: &BTreeMap<ScalarStructFieldId, ScalarType>, receipt: &FormalRecordMoveReceipt,
        nominal: &ScalarStructId,
    ) -> Option<ClosedProjectedOwner> {
        let RecordCallEndpoint::ReturnOutput { point: output } = &receipt.endpoint else { return None; };
        if &self.formal_record_call_receipt(receipt.call, receipt.ordinal, nominal)? != receipt { return None; }
        let CfgPointKind::Call { argument_points, .. } = &self.cfg.points.get(receipt.call.0)?.kind else { return None; };
        let [read] = argument_points.as_slice() else { return None; };
        let fields: BTreeSet<_> = lanes.keys().filter(|field| &field.structure == nominal).cloned().collect();
        if fields.is_empty() { return None; }
        self.closed_owners_with_return(lanes, HashMap::new(), None, None, None, None,
            Some(EmittableProjectedRecordReturn {
                ordinal: receipt.ordinal.0, fields, output: *output,
                movements: vec![EmittableProjectedRecordMove {
                    owner: receipt.source.clone(), ordinal: receipt.ordinal.0, scope_exit: None,
                    preexisting: false, read: *read, moved: receipt.moved, formal_call: Some(receipt.call),
                }],
            }), &BTreeSet::new())
    }

    pub(in crate::scalar) fn closed_indexed_tree_return(
        &self, lanes: &BTreeMap<ScalarStructFieldId, ScalarType>, ordinal: OccurrenceOrdinal,
        element: &ScalarType,
    ) -> Option<ClosedProjectedOwner> {
        use CfgPointKind as K;
        let &read = self.facts.evaluations.get(&ordinal)?;
        let K::Read { binding } = &self.cfg.points.get(read.0)?.kind else { return None; };
        if !matches!(element, ScalarType::Struct(_))
            || !self.facts.indexed_populated_roots.contains(self.indexed_root(binding))
        { return None; }
        let moved = point_of_exact_move(self.cfg, read)?;
        let move_point = self.cfg.points.get(moved.0)?;
        if !matches!(&move_point.kind, K::Move { owner, place, ty: ScalarType::RuntimeArray { element: actual, .. } }
            if owner == binding && &place.binding == binding && place.projections.is_empty() && actual.as_ref() == element)
        { return None; }
        let [output] = move_point.successors.as_slice() else { return None; };
        if !matches!(self.cfg.points.get(output.0)?.kind,
            K::ReturnOutput { output: 0, value_point, checked: false } if value_point == read)
        { return None; }
        self.closed_owners_with_return(lanes, HashMap::new(), None, Some(IndexedTreeOutput {
            owner: binding.clone(), element: element.clone(), ordinal: ordinal.0, read, moved, output: *output,
        }), None, None, None, &BTreeSet::new())
    }

    fn indexed_tree_forward_path(
        &self, occurrence: OccurrenceOrdinal,
    ) -> Option<(BTreeSet<CfgPointId>, BTreeMap<usize, (crate::ByteSpan, usize)>)> {
        use CfgPointKind as K;
        let mut root = self.cfg.points.iter().filter_map(|point|
            match point.kind {
                K::ReturnOutput { output: 0, value_point, checked: false }
                    if point.scope == crate::scalar::ReferenceScopeId(0) => Some(value_point),
                _ => None,
            });
        let value = root.next()?;
        // A typed conditional tail's projected outputs can be recorded as
        // direct CFG outputs without a standalone expression evaluation.
        // If an evaluation is present, its identity still has to agree.
        if root.next().is_some() || self.facts.evaluations.get(&occurrence).is_some_and(|evaluated| *evaluated != value)
            || (self.cfg.primary_call_point(occurrence).is_none()
                && !matches!(self.cfg.points.get(value.0)?.kind, K::ConditionalOutput { .. } | K::Read { .. }))
        { return None; }
        let mut calls = BTreeSet::new();
        let mut aliases = BTreeMap::new();
        let mut reads = BTreeSet::new();
        let mut moves = BTreeSet::new();
        let mut binds = BTreeSet::new();
        let mut owners = BTreeSet::new();
        let mut pending = vec![value];
        let mut seen = BTreeSet::new();
        while let Some(point) = pending.pop() {
            if !seen.insert(point) { return None; }
            match &self.cfg.points.get(point.0)?.kind {
                K::Call { output: 0, .. } => { calls.insert(point); }
                K::Read { binding } => {
                    let mut owner = binding;
                    let returned = point_of_exact_move(self.cfg, point)?;
                    let [next] = self.cfg.points.get(returned.0)?.successors.as_slice() else { return None; };
                    let tail = self.cfg.points.get(next.0)?;
                    let source = self.cfg.points.get(point.0)?;
                    let exact_tail = if point == value {
                        matches!(tail.kind, K::ReturnOutput { output: 0, value_point, checked: false }
                            if value_point == point)
                    } else {
                        source.scope != crate::scalar::ReferenceScopeId(0)
                            && tail.scope == source.scope && matches!(tail.kind, K::ScopeExit)
                    };
                    if !exact_tail || !moves.insert(returned) || !reads.insert(point)
                    { return None; }
                    let mut lexical = Vec::new();
                    loop {
                        if !owners.insert(owner.clone()) { return None; }
                        if let Some(receipt) = self.facts.indexed_owner_moves.get(owner) {
                            if receipt.bind >= point || self.initialized.get(&receipt.bind).copied().flatten() != Some(receipt.value)
                                || point_of_exact_move(self.cfg, receipt.value) != Some(receipt.moved)
                                || !binds.insert(receipt.bind) || !reads.insert(receipt.value) || !moves.insert(receipt.moved)
                            { return None; }
                            lexical.push((receipt.rhs.0, owner.declaration_span));
                            owner = &receipt.source;
                            continue;
                        }
                        let (call, ordinal, _) = self.facts.indexed_tree_call_receivers.get(owner)?;
                        let [bind] = self.cfg.points.get(call.0)?.successors.as_slice() else { return None; };
                        if *bind >= point || !matches!(&self.cfg.points.get(bind.0)?.kind, K::Bind { binding } if binding == owner)
                            || self.initialized.get(bind).copied().flatten() != Some(*call)
                            || !binds.insert(*bind)
                        { return None; }
                        lexical.push((ordinal.0, owner.declaration_span));
                        for (rhs, span) in lexical {
                            if aliases.insert(rhs, (span, ordinal.0)).is_some() { return None; }
                        }
                        pending.push(*call);
                        break;
                    }
                }
                K::ConditionalOutput { then_point, else_point } => {
                    if *then_point >= point || *else_point >= point { return None; }
                    pending.extend([*then_point, *else_point]);
                }
                K::ReturnOutput { output: 0, value_point, checked: false } if *value_point < point => pending.push(*value_point),
                _ => return None,
            }
        }
        if calls.is_empty() || self.cfg.points.iter().any(|point| match &point.kind {
            K::Call { .. } => !calls.contains(&point.id),
            K::Bind { binding } if !aliases.is_empty() && self.cfg.allocations.contains(binding) => true,
            K::Bind { binding } if owners.contains(binding) => !binds.contains(&point.id),
            K::Read { binding } if owners.contains(binding) => !reads.contains(&point.id),
            K::ReadPlace { candidates, .. } => opaque_empty_place_read(point)
                || candidates.iter().any(|candidate| owners.contains(&candidate.binding)),
            K::Move { .. } => !moves.contains(&point.id),
            K::Borrow { .. } | K::Assign { .. } | K::AssignThrough { .. }
            | K::MoveThrough { .. } | K::DeferredMove { .. } | K::DeferredMoveThrough { .. }
            | K::DeferredArrayElement { .. } | K::Release { .. } | K::Invalidate { .. } | K::ReborrowThrough { .. }
            | K::Evaluate(ScalarExpression::RawAddress { .. } | ScalarExpression::GeneratedArray { .. }
                | ScalarExpression::IndexedInvoke { .. } | ScalarExpression::AnonymousCallable { .. }) => true,
            _ => false,
        }) { return None; }
        // The selected calls all write one caller-owned sidecar. Merely
        // visiting each return arm is not enough: earlier lexical
        // definitions could have executed both producers. Count their
        // occurrences over the actual CFG with a finite, saturating lattice.
        if !aliases.is_empty() && !self.every_return_has_one_tree_producer(&calls) { return None; }
        Some((calls, aliases))
    }

    pub(in crate::scalar) fn checked_forward_leaves_for_mode(
        &self, ordinal: OccurrenceOrdinal, allowed: &BTreeMap<CfgPointId, usize>,
        mode: crate::scalar::ScalarReferenceMutability,
    ) -> Option<(BTreeSet<usize>, CfgPointId)> {
        let (calls, _, output) = self.checked_forward_leaves_with_absence(ordinal, allowed, mode, false)?;
        Some((calls, output))
    }

    pub(in crate::scalar) fn checked_forward_leaves_with_absence(
        &self, ordinal: OccurrenceOrdinal, allowed: &BTreeMap<CfgPointId, usize>,
        mode: crate::scalar::ScalarReferenceMutability, allow_absence: bool,
    ) -> Option<(BTreeSet<usize>, BTreeSet<usize>, CfgPointId)> {
        let (calls, absent, output, _) = self.checked_forward_leaves_with_caller_loans(
            ordinal, allowed, mode, allow_absence, &[])?;
        Some((calls, absent, output))
    }

    pub(in crate::scalar) fn checked_forward_leaves_with_caller_loans(
        &self, ordinal: OccurrenceOrdinal, allowed: &BTreeMap<CfgPointId, usize>,
        mode: crate::scalar::ScalarReferenceMutability, allow_absence: bool,
        formals: &[crate::scalar::reference::ParameterSlot],
    ) -> Option<(BTreeSet<usize>, BTreeSet<usize>, CfgPointId, BTreeSet<usize>)> {
        use CfgPointKind as K;
        let mut by_occurrence = BTreeSet::new();
        let mut absent = BTreeSet::new();
        let mut borrowed = BTreeSet::new();
        let mut borrowed_reads = BTreeMap::new();
        {
            let formals = formals.iter().filter_map(|row| matches!(&row.ty,
                ScalarType::CheckedReference { mutability, .. } if *mutability == mode).then_some(row.span))
                .collect::<HashSet<_>>();
            if !formals.is_empty() {
                for (&expression, &point) in &self.facts.evaluations {
                    if matches!(&self.cfg.points.get(point.0)?.kind, K::Read { binding } if formals.contains(&binding.declaration_span)) {
                        borrowed_reads.entry(point).and_modify(|row| *row = None).or_insert(Some(expression));
                    }
                }
            }
        }
        let output = self.authenticated_checked_return_leaves(ordinal, |_| {}, |point| {
            self.exact_checked_lexical_forward_input(point, mode)
        }, |value, origins| {
            let point = value.id;
            if let Some(null) = allow_absence.then(|| self.facts.indexed_result_nulls.get(&point)).flatten() {
                let possible = value.possible_origins.as_ref()?;
                let &origin = possible.first()?;
                if possible.len() != 1 || self.facts.evaluations.get(null) != Some(&point)
                    || !matches!(&value.kind, K::Evaluate(ScalarExpression::Name { name, .. }) if name == "null")
                    || !matches!(self.cfg.facts.get(origin.0), Some(crate::scalar::ReferenceOrigin::Null { span })
                        if *span == value.source_span.range)
                    || !absent.insert(null.0)
                { return None; }
                origins.insert(origin);
                return Some(());
            }
            if let Some(Some(expression)) = borrowed_reads.get(&point) {
                let K::Read { binding } = &value.kind else { return None; };
                let possible = value.possible_origins.as_ref()?;
                let &origin = possible.first()?;
                let crate::scalar::ReferenceOrigin::BorrowedFrom { parameter, loan } = self.cfg.facts.get(origin.0)?
                    else { return None; };
                let formal = formals.get(*parameter)?;
                if mode == crate::scalar::ScalarReferenceMutability::Mutable {
                    let [next] = value.successors.as_slice() else { return None; };
                    if self.predecessors.get(next.0)?.as_slice() != [point]
                        || !matches!(&self.cfg.points.get(next.0)?.kind, K::Move { owner, place, ty }
                            if owner == binding && place.binding == *binding && place.projections.is_empty()
                                && ty == &formal.ty)
                    { return None; }
                }
                if possible.len() != 1 || formal.ordinal != *parameter || formal.span != binding.declaration_span
                    || loan.origin_place.binding != *binding || !loan.origin_place.projections.is_empty()
                    || loan.parent.is_some() || loan.mode != mode || !absent.insert(expression.0)
                { return None; }
                borrowed.insert(*parameter);
                origins.insert(origin);
                return Some(());
            }
            if !matches!(value.kind, K::Call { output: 0, .. }) || !by_occurrence.insert(*allowed.get(&point)?) {
                return None;
            }
            let mut fresh = false;
            for &origin in value.possible_origins.as_ref()? {
                match self.cfg.facts.get(origin.0)? {
                    crate::scalar::ReferenceOrigin::Null { .. } => {},
                    crate::scalar::ReferenceOrigin::Fresh { loan, .. } if loan.mode == mode && matches!(loan.origin_place.binding.kind,
                        crate::scalar::ReferenceBindingKind::CallOutput { point: actual, output: 0 } if actual == point) => fresh = true,
                    _ => return None,
                }
                origins.insert(origin);
            }
            fresh.then_some(())
        })?;
        (!by_occurrence.is_empty()).then_some((by_occurrence, absent, output, borrowed))
    }

    /// A mixed call may carry a loan from its caller. Its origins have
    /// already been validated at the call site. Authenticate the edges
    /// to that exact call and each authored null alternative separately.
    pub(in crate::scalar) fn nullable_caller_loan_relay(
        &self, result: OccurrenceOrdinal, call: CfgPointId, mode: crate::scalar::ScalarReferenceMutability,
    ) -> Option<BTreeSet<usize>> {
        let mut absent = BTreeSet::new();
        let mut reaches_call = false;
        self.authenticated_checked_return_leaves(result, |_| {}, |value| {
            if let Some(input) = self.exact_checked_lexical_forward_input(value, mode) { return Some(input); }
            let CfgPointKind::ReadPlace { candidates, reads_origin: true, pointer_point: None, .. } = &value.kind
                else { return None; };
            let [place] = candidates.as_slice() else { return None; };
            let mut at = value.id;
            loop {
                let [prior] = self.predecessors.get(at.0)?.as_slice() else { return None; };
                let write = self.cfg.points.get(prior.0)?;
                if *prior >= at || write.scope != value.scope { return None; }
                let CfgPointKind::Assign { target, rhs_point, .. } = &write.kind else { return None; };
                if target.binding != place.binding { return None; }
                if target.projections == place.projections {
                    return (*rhs_point == call && self.cfg.points.get(call.0)?.possible_origins == value.possible_origins)
                        .then_some(call);
                }
                // Skip only writes to a distinct direct field of the same binding.
                if !matches!((target.projections.as_slice(), place.projections.as_slice()),
                    ([crate::scalar::ReferencePlaceProjection::Field(_)], [crate::scalar::ReferencePlaceProjection::Field(_)]))
                { return None; }
                at = *prior;
            }
        }, |value, origins| {
            let possible = value.possible_origins.as_ref()?;
            if value.id == call {
                reaches_call = true;
            } else {
                let ordinal = self.facts.indexed_result_nulls.get(&value.id)?;
                let &origin = possible.first()?;
                if possible.len() != 1 || self.facts.evaluations.get(ordinal) != Some(&value.id)
                    || !matches!(self.cfg.facts.get(origin.0), Some(crate::scalar::ReferenceOrigin::Null { span })
                        if *span == value.source_span.range)
                { return None; }
                absent.insert(ordinal.0);
            }
            origins.extend(possible.iter().copied());
            Some(())
        })?;
        reaches_call.then_some(absent)
    }

    // A branch-local checked name transports only the checked address.
    // Use the authored initializer and its exact predecessor edges: a
    // type-compatible name or an assigned/reborrowed value is not a relay.
    fn exact_checked_lexical_forward_input(
        &self, value: &ReferenceFlowPoint, mode: crate::scalar::ScalarReferenceMutability,
    ) -> Option<CfgPointId> {
        use CfgPointKind as K;
        let input = match &value.kind {
            K::Evaluate(ScalarExpression::Block(_)) => {
                let rows = &self.facts.checked_block_values;
                let entry = rows.binary_search_by_key(&value.id, |&(wrapper, _)| wrapper).ok()?;
                rows[entry].1
            }
            K::Read { binding } => {
                let [bind] = self.predecessors.get(value.id.0)?.as_slice() else { return None; };
                let bind_at = self.cfg.points.get(bind.0)?;
                if *bind >= value.id || bind_at.scope != value.scope
                    || binding.kind != crate::scalar::ReferenceBindingKind::Declared
                    || !matches!(&bind_at.kind, K::Bind { binding: initialized } if initialized == binding)
                    || bind_at.possible_origins != value.possible_origins
                { return None; }
                let rows = &self.facts.checked_binding_initializers;
                let entry = rows.binary_search_by_key(bind, |&(bind, _)| bind).ok()?;
                let input = rows[entry].1;
                let [previous] = self.predecessors.get(bind.0)?.as_slice() else { return None; };
                let input_at = self.cfg.points.get(input.0)?;
                if input_at.scope != value.scope { return None; }
                if *previous == input {
                    if matches!(input_at.kind, K::Read { .. })
                        && (mode != crate::scalar::ScalarReferenceMutability::Shared
                            || self.facts.checked_shared_copy_installs.binary_search(bind).is_err())
                    { return None; }
                } else {
                    let previous_at = self.cfg.points.get(previous.0)?;
                    let K::Read { binding: moved } = &input_at.kind else { return None; };
                    if !(input < *previous && *previous < *bind)
                        || previous_at.scope != value.scope
                        || self.predecessors.get(previous.0)?.as_slice() != [input]
                        || !matches!(&previous_at.kind, K::Move { owner, place, ty }
                            if owner == moved && place.binding == *moved && place.projections.is_empty()
                                && matches!(ty, ScalarType::CheckedReference { mutability, .. } if *mutability == mode)
                                && mode == crate::scalar::ScalarReferenceMutability::Mutable)
                    { return None; }
                }
                input
            }
            _ => return None,
        };
        let from = self.cfg.points.get(input.0)?;
        (input < value.id && from.possible_origins == value.possible_origins).then_some(input)
    }

    // The join identifies value alternatives, while the CFG verifies that
    // exactly one leaf actually executed on every normal return. Neither a
    // type-compatible but unrelated loan nor an unvisited arm is evidence.
    fn authenticated_checked_return_leaves(
        &self, ordinal: OccurrenceOrdinal, mut choice: impl FnMut(CfgPointId),
        relay: impl Fn(&ReferenceFlowPoint) -> Option<CfgPointId>,
        mut terminal: impl FnMut(&ReferenceFlowPoint, &mut BTreeSet<crate::scalar::ReferenceOriginId>) -> Option<()>,
    ) -> Option<CfgPointId> {
        use CfgPointKind as K;
        let &root = self.facts.evaluations.get(&ordinal)?;
        let produced = self.cfg.points.get(root.0)?;
        let [output] = produced.successors.as_slice() else { return None; };
        let mut output = self.cfg.points.get(output.0)?;
        if let K::Move { owner, place, ty: ScalarType::CheckedReference { mutability: crate::scalar::ScalarReferenceMutability::Mutable, .. } } = &output.kind {
            let K::ReadPlace { candidates, reads_origin: true, pointer_point: None, .. } = &produced.kind else { return None; };
            let [read] = candidates.as_slice() else { return None; };
            if owner != &read.binding || place.binding != read.binding || place.projections != read.projections
                || self.predecessors.get(output.id.0)?.as_slice() != [root]
            { return None; }
            let [next] = output.successors.as_slice() else { return None; };
            output = self.cfg.points.get(next.0)?;
        }
        if !matches!(output.kind, K::ReturnOutput { output: 0, value_point, checked: true } if value_point == root)
            || output.possible_origins != produced.possible_origins
        { return None; }
        let mut selected = BTreeSet::new();
        let mut origins = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut work = vec![root];
        while let Some(point) = work.pop() {
            if !seen.insert(point) { continue; }
            let value = self.cfg.points.get(point.0)?;
            match value.kind {
                K::ConditionalOutput { then_point, else_point } if then_point < point && else_point < point => {
                    choice(point);
                    work.extend([then_point, else_point]);
                }
                K::Join => {
                    let entries = &self.facts.checked_join_values;
                    let index = entries.binary_search_by_key(&point, |&(join, _)| join).ok()?;
                    let [Some(then_point), Some(else_point)] = entries[index].1 else { return None; };
                    if then_point >= point || else_point >= point || then_point == else_point { return None; }
                    choice(point);
                    work.extend([then_point, else_point]);
                }
                K::ReturnOutput { output: 0, value_point, checked: true } if value_point < point => {
                    if self.cfg.points.get(value_point.0)?.possible_origins != value.possible_origins { return None; }
                    work.push(value_point);
                }
                _ => {
                    if let Some(from) = relay(value) {
                        work.push(from);
                        continue;
                    }
                    terminal(value, &mut origins)?;
                    selected.insert(point);
                }
            }
        }
        if produced.possible_origins.as_ref() != Some(&origins) || selected.is_empty()
            || !self.every_return_has_one_tree_producer(&selected)
        { return None; }
        Some(output.id)
    }

    fn every_return_has_one_tree_producer(&self, calls: &BTreeSet<CfgPointId>) -> bool {
        use CfgPointKind as K;
        const NONE: u8 = 1;
        const ONE: u8 = 2;
        const MULTIPLE: u8 = 4;
        let Some(entry) = self.cfg.points.first().filter(|entry| matches!(entry.kind, K::Entry))
            else { return false; };
        let mut incoming = vec![0_u8; self.cfg.points.len()];
        let mut pending = vec![entry.id];
        incoming[entry.id.0] = NONE;
        let mut normal_return = false;
        while let Some(at) = pending.pop() {
            let point = &self.cfg.points[at.0];
            let before = incoming[at.0];
            let after = if calls.contains(&at) {
                ((before & NONE) << 1) | if before & (ONE | MULTIPLE) != 0 { MULTIPLE } else { 0 }
            } else {
                before
            };
            if matches!(point.kind, K::Return) {
                normal_return = true;
                if after != ONE { return false; }
            }
            for &next in &point.successors {
                let known = &mut incoming[next.0];
                if after & !*known != 0 {
                    *known |= after;
                    pending.push(next);
                }
            }
        }
        normal_return
    }

    pub(in crate::scalar) fn indexed_tree_forward_points(
        &self, occurrence: OccurrenceOrdinal,
    ) -> Option<BTreeSet<CfgPointId>> {
        Some(self.indexed_tree_forward_path(occurrence)?.0)
    }

    pub(in crate::scalar) fn indexed_tree_forward(
        &self, result: OccurrenceOrdinal, target_element: &ScalarType,
        upstreams: &BTreeMap<usize, &super::projected_tree::IndexedTreeShape>,
    ) -> Option<ClosedProjectedOwner> {
        let (points, bindings) = self.indexed_tree_forward_path(result)?;
        if upstreams.len() != points.len() || upstreams.keys().any(|occurrence|
            self.cfg.primary_call_point(OccurrenceOrdinal(*occurrence)).is_none_or(|call| !points.contains(&call)))
        { return None; }
        let alternatives = upstreams.iter().map(|(&occurrence, &upstream)| {
            if target_element != &upstream.root_element { return None; }
            Some((occurrence, self.indexed_tree_forward_shape(OccurrenceOrdinal(occurrence), upstream)?))
        }).collect::<Option<Vec<_>>>()?;
        let (_, first) = alternatives.first()?;
        let (shape, branch_projections) = if alternatives.iter().all(|(_, shape)| shape == first) {
            (first.clone(), BTreeMap::new())
        } else {
            super::projected_tree::unify_receipt_alternatives(
                alternatives.iter().map(|(call, shape)| (*call, shape)),
            )?
        };
        Some(ClosedProjectedOwner { forwarded_tree: Some(super::projected_tree::IndexedTreeForward {
            result: result.0, calls: upstreams.keys().copied().collect(), bindings,
            shape, branch_projections, remaps: BTreeMap::new(),
        }), ..Default::default() })
    }

    fn indexed_tree_forward_shape(
        &self, occurrence: OccurrenceOrdinal, upstream: &super::projected_tree::IndexedTreeShape,
    ) -> Option<super::projected_tree::IndexedTreeShape> {
        use CfgPointKind as K;
        let call = self.cfg.primary_call_point(occurrence)?;
        let K::Call { output: 0, argument_points, .. } = &self.cfg.points.get(call.0)?.kind else { return None; };
        let wrapper_formals: HashMap<_, _> = self.facts.formals.iter().map(|(&slot, owner)| (owner, slot)).collect();
        let mut shape = upstream.clone();
        let old_formals = std::mem::take(&mut shape.formal_rows);
        let mut mapped = BTreeMap::new();
        for node in &mut shape.nodes {
            let IndexedOwnerRow::Stable(source) = &node.row else { continue; };
            if let Some(row) = mapped.get(source) {
                node.row = IndexedOwnerRow::clone(row);
                continue;
            }
            let mapped_row = old_formals.get(source).and_then(|&formal| {
                match &self.cfg.points.get(argument_points.get(formal)?.0)?.kind {
                    K::Read { binding } => {
                        shape.formal_rows.insert(binding.clone(), *wrapper_formals.get(binding)?);
                        Some(IndexedOwnerRow::Stable(binding.clone()))
                    }
                    K::Evaluate(ScalarExpression::Integer { value, .. }) =>
                        Some(IndexedOwnerRow::Literal(u64::try_from(value).ok()?)),
                    _ => None,
                }
            });
            // Unknown wrapper scalar evaluation never acquires an equality
            // with a receiver's row; its original allocation can still drop.
            let mapped_row = mapped_row.unwrap_or_else(|| IndexedOwnerRow::Stable(source.clone()));
            mapped.insert(source.clone(), mapped_row.clone());
            node.row = mapped_row;
        }
        Some(shape)
    }

    pub(in crate::scalar) fn indexed_handoff_shapes(
        &self, handoff: &super::projected_tree::IndexedTreeHandoff, callee: &ProjectedExtents<'_>,
    ) -> Option<BTreeMap<usize, super::projected_tree::IndexedTreeShape>> {
        use CfgPointKind as K;
        let K::Call { output: 0, argument_points, .. } = &self.cfg.points.get(handoff.point.0)?.kind
            else { return None; };
        let actual_scalar_formals: BTreeMap<_, _> = argument_points.iter().enumerate().filter_map(|(slot, point)|
            match &self.cfg.points.get(point.0)?.kind {
                K::Read { binding } => Some((binding, callee.facts.formals.get(&slot)?)),
                _ => None,
            }).collect();
        let mut shapes = BTreeMap::new();
        for (&formal, lane) in &handoff.lanes {
            let callee_owner = callee.facts.formals.get(&formal)?;
            let (slot, ty) = callee.facts.indexed_tree_formals.get(callee_owner)?;
            if *slot != formal || !matches!(ty, ScalarType::RuntimeArray { element, .. }
                if element.as_ref() == &lane.input.shape.root_element)
            { return None; }
            let mut shape = lane.forwarded_shape();
            let mut opaque = BTreeMap::new();
            let width = shape.nodes.len();
            for (slot, node) in shape.nodes.iter_mut().enumerate() {
                let IndexedOwnerRow::Stable(source) = &node.row else { continue; };
                let mut unresolved_row = callee_owner.clone();
                unresolved_row.kind = crate::scalar::ReferenceBindingKind::ProjectedTreeFormalLane {
                    formal, lane: width.checked_add(slot)?.checked_add(1)?,
                };
                node.row = IndexedOwnerRow::Stable(actual_scalar_formals.get(source).map(|&binding| binding.clone())
                    .unwrap_or_else(|| opaque.entry(source.clone()).or_insert(unresolved_row).clone()));
            }
            shapes.insert(formal, shape);
        }
        Some(shapes)
    }

    pub(in crate::scalar) fn nominates_indexed_tree_handoff(cfg: &ScalarReferenceCfg, facts: &CallablePointFacts, point: CfgPointId) -> bool {
        use CfgPointKind as K;
        let Some(K::Call { argument_points, output: 0, .. }) = cfg.points.get(point.0).map(|entry| &entry.kind)
            else { return false; };
        argument_points.iter().any(|argument| {
            let Some(K::Read { binding }) = cfg.points.get(argument.0).map(|entry| &entry.kind)
                else { return false; };
            point_of_exact_move(cfg, *argument).is_some()
                && (facts.indexed_tree_call_receivers.contains_key(binding)
                    || facts.indexed_tree_formals.contains_key(binding)
                    || facts.indexed_owner_moves.get(binding).is_some_and(|receipt|
                        facts.indexed_tree_call_receivers.contains_key(&receipt.root)
                            || facts.indexed_tree_formals.contains_key(&receipt.root)))
        })
    }

    // Follow the exact authored CFG from the first owned binding. On
    // a departing path at most one certified call consumes it. Preserve
    // whether any predecessor retains the root for lexical cleanup.
    // Track pre/post-consumption separately: a merge must not inherit the
    // proof from only one predecessor.
    fn indexed_tree_handoff_coverage(&self, start: CfgPointId, handoffs: &BTreeSet<CfgPointId>,
        owner: &ReferenceBindingId,
    ) -> Option<bool> {
        let leaving = self.facts.scope_exit_bindings.as_ref()?;
        let leaves_owner = |cursor| leaving.get(&cursor).is_some_and(|bindings| bindings.contains(owner));
        let mut pending = vec![(start, false)];
        let mut seen = BTreeSet::new();
        let mut observed = BTreeSet::new();
        let mut retained = false;
        while let Some((cursor, mut transferred)) = pending.pop() {
            if !seen.insert((cursor, transferred)) { continue; }
            if handoffs.contains(&cursor) {
                if transferred { return None; }
                observed.insert(cursor);
                transferred = true;
            }
            let point = self.cfg.points.get(cursor.0)?;
            if leaves_owner(cursor) || point.successors.is_empty() {
                retained |= !transferred;
            } else {
                pending.extend(point.successors.iter().map(|&next| (next, transferred)));
            }
        }
        (&observed == handoffs).then_some(retained)
    }

    pub(in crate::scalar) fn indexed_tree_receiver<'table>(
        &self, selected: &BTreeMap<usize, &super::projected_tree::IndexedTreeShape>,
        formals: &BTreeMap<usize, super::projected_tree::IndexedTreeShape>,
        root_block: usize, handoffs: &BTreeMap<usize, CfgPointId>,
        table_operations: impl IntoIterator<Item = &'table usize>,
        checked_output: Option<(OccurrenceOrdinal, &ScalarType, crate::scalar::ScalarReferenceMutability)>, checked_forward: Option<(BTreeSet<usize>, CfgPointId)>,
        checked_uses: &BTreeSet<CfgPointId>, independent_checked_calls: &BTreeMap<usize, CfgPointId>,
        independent_alias_effects: &BTreeSet<CfgPointId>,
        has_inline_checked_branch: bool,
    ) -> Option<ClosedProjectedOwner> {
        use CfgPointKind as K;
        use super::projected_tree::{IndexedTreeHandoff, IndexedTreeHandoffLane, IndexedTreeInput, IndexedTreeInputKey, IndexedTreeInputOrigin};
        let mut received_trees = BTreeMap::new();
        let mut formal_trees = BTreeMap::new();
        let mut conditional_children = BTreeMap::new();
        let mut indexed_plain_releases = BTreeMap::new();
        let mut call_points: BTreeSet<_> = independent_checked_calls.values().copied()
            .chain(independent_alias_effects.iter().copied()).collect();
        let mut by_owner = BTreeMap::new();
        let mut owner_start = BTreeMap::new();
        for (owner, (call, occurrence, ty)) in &self.facts.indexed_tree_call_receivers {
            let shape = *selected.get(&occurrence.0)?;
            if self.cfg.primary_call_point(*occurrence) != Some(*call)
                || !matches!(ty, ScalarType::RuntimeArray { element, .. } if element.as_ref() == &shape.root_element)
            { return None; }
            let at = self.cfg.points.get(call.0)?;
            let K::Call { argument_points, .. } = &at.kind else { return None; };
            let [bind] = at.successors.as_slice() else { return None; };
            if !matches!(&self.cfg.points.get(bind.0)?.kind, K::Bind { binding } if binding == owner)
                || self.initialized.get(bind).copied().flatten() != Some(*call)
                || !call_points.insert(*call) || by_owner.insert(owner, IndexedTreeInputKey::Call(occurrence.0)).is_some()
            { return None; }
            owner_start.insert(owner, *bind);
            let mut input = super::projected_tree::IndexedTreeInput {
                owner: owner.clone(), origin: super::projected_tree::IndexedTreeInputOrigin::Call(*call), shape: shape.clone(),
            };
            let formal_rows = std::mem::take(&mut input.shape.formal_rows);
            let mut remapped_rows = BTreeMap::new();
            for (slot, node) in input.shape.nodes.iter_mut().enumerate() {
                if let IndexedOwnerRow::Stable(binding) = &node.row {
                    if let Some(actual) = remapped_rows.get(binding) {
                        node.row = IndexedOwnerRow::clone(actual);
                    } else {
                        let actual = if let Some(&formal) = formal_rows.get(binding) {
                            match &self.cfg.points.get(argument_points.get(formal)?.0)?.kind {
                                K::Read { binding } => IndexedOwnerRow::Stable(binding.clone()),
                                K::Evaluate(ScalarExpression::Integer { value, .. }) =>
                                    IndexedOwnerRow::Literal(u64::try_from(value).ok()?),
                                _ => return None,
                            }
                        } else {
                            // An internal stable row can be retired without
                            // introducing a false caller lexical equality.
                            let mut opaque = owner.clone();
                            opaque.kind = crate::scalar::ReferenceBindingKind::CallOutput {
                                point: *call, output: shape.nodes.len().checked_add(slot)?.checked_add(1)?,
                            };
                            IndexedOwnerRow::Stable(opaque)
                        };
                        remapped_rows.insert(binding.clone(), actual.clone());
                        node.row = actual;
                    }
                }
            }
            for (slot, node) in input.shape.nodes.iter().enumerate() {
                let parent = match node.parent {
                    Some(parent) if parent < slot => input.subtree_identity(parent)?,
                    Some(_) => return None,
                    None => owner.clone(),
                };
                if node.presence == IndexedChildPresence::Conditional {
                    let key = (parent, node.row.clone(), node.field.clone());
                    if conditional_children.insert(key, node.presence).is_some() { return None; }
                }
            }
            indexed_plain_releases.insert(owner.clone(), shape.root_element.clone());
            received_trees.insert(occurrence.0, input);
        }
        if received_trees.len() != selected.len() { return None; }
        if !formals.is_empty() {
            let entry = self.cfg.points.first().filter(|point| matches!(point.kind, K::Entry))?.id;
            for (&formal, shape) in formals {
                let owner = self.facts.formals.get(&formal)?;
                let (slot, ty) = self.facts.indexed_tree_formals.get(owner)?;
                if *slot != formal || !matches!(ty, ScalarType::RuntimeArray { element, .. } if element.as_ref() == &shape.root_element)
                    || by_owner.insert(owner, IndexedTreeInputKey::Formal(formal)).is_some()
                    || owner_start.insert(owner, entry).is_some()
                    || indexed_plain_releases.insert(owner.clone(), shape.root_element.clone()).is_some()
                { return None; }
                let input = IndexedTreeInput { owner: owner.clone(), origin: IndexedTreeInputOrigin::Formal(formal), shape: shape.clone() };
                for (slot, node) in input.shape.nodes.iter().enumerate() {
                    let parent = match node.parent {
                        Some(parent) if parent < slot => input.subtree_identity(parent)?,
                        Some(_) => return None,
                        None => owner.clone(),
                    };
                    if node.presence == IndexedChildPresence::Conditional
                        && conditional_children.insert((parent, node.row.clone(), node.field.clone()), node.presence).is_some()
                    { return None; }
                }
                formal_trees.insert(formal, input);
            }
        }
        let inputs: BTreeMap<_, _> = received_trees.iter().map(|(&key, input)| (IndexedTreeInputKey::Call(key), input))
            .chain(formal_trees.iter().map(|(&key, input)| (IndexedTreeInputKey::Formal(key), input))).collect();
        if inputs.is_empty() { return None; }
        let positions: BTreeMap<_, _> = self.facts.definitions.iter().filter_map(|(&(block, item, lane), definition)|
            match *definition {
                BindingDefinition::Initialized { bind, value } => Some((bind, (block.0, item, lane, value))),
                _ => None,
            }).collect();
        let mut events = HashMap::new();
        let mut indexed_move_roots = BTreeMap::new();
        let mut owner_end = BTreeMap::new();
        let mut moved = BTreeSet::new();
        let mut transfer_reads = BTreeSet::new();
        let mut candidates: Vec<_> = self.facts.indexed_owner_moves.iter().collect();
        candidates.sort_unstable_by_key(|(_, receipt)| receipt.moved);
        for (destination, receipt) in candidates {
            let Some(&occurrence) = by_owner.get(&receipt.source) else { continue; };
            let input = inputs.get(&occurrence)?;
            let &(block, item, lane, value) = positions.get(&receipt.bind)?;
            if input.owner != receipt.root || input.shape.root_element != receipt.element || lane != 0
                || destination.block_span != receipt.source.block_span
                || value != receipt.value || *owner_start.get(&receipt.source)? >= receipt.value
                || self.facts.evaluations.get(&receipt.rhs) != Some(&receipt.value)
                || point_of_exact_move(self.cfg, receipt.value) != Some(receipt.moved)
                || owner_end.insert(&receipt.source, receipt.moved).is_some()
                || by_owner.insert(destination, occurrence).is_some()
                || owner_start.insert(destination, receipt.bind).is_some()
                || !moved.insert(receipt.moved) || !transfer_reads.insert(receipt.value)
                || indexed_plain_releases.remove(&receipt.source).is_none()
                || indexed_plain_releases.insert(destination.clone(), receipt.element.clone()).is_some()
                || indexed_move_roots.insert(destination.clone(), receipt.root.clone()).is_some()
                || events.insert((block, item, lane), vec![EmittableProjectedBindingEvent {
                    owner: destination.clone(), element: receipt.element.clone(),
                    kind: EmittableProjectedBinding::IndexedMove { source: receipt.source.clone(), rhs: receipt.rhs.0 },
                }]).is_some()
            { return None; }
        }
        let mut tree_handoffs = BTreeMap::new();
        let mut inputs_moved = BTreeSet::new();
        let mut conditional_handoff_inputs = BTreeMap::new();
        let mut handoff_paths = BTreeMap::<IndexedTreeInputKey, (&ReferenceBindingId, BTreeSet<CfgPointId>)>::new();
        let mut handoff_ends = BTreeMap::<&ReferenceBindingId, BTreeSet<CfgPointId>>::new();
        // A finite forward graph proves its mandatory points in one scan.
        // A live predecessor skipping a point or an earlier exit disproves it.
        let forward_mandatory = (!handoffs.is_empty() && self.cfg.points.iter().all(|point|
            point.successors.iter().all(|next| *next > point.id))).then(|| {
            let mut farthest = CfgPointId(0);
            let mut reachable = vec![false; self.cfg.points.len()];
            if let Some(entry) = reachable.first_mut() { *entry = true; }
            let mut mandatory = BTreeSet::new();
            for point in &self.cfg.points {
                if !reachable[point.id.0] { continue; }
                if farthest <= point.id { mandatory.insert(point.id); }
                if point.successors.is_empty() { break; }
                for &next in &point.successors {
                    reachable[next.0] = true;
                    farthest = farthest.max(next);
                }
            }
            mandatory
        });
        for (&occurrence, &point) in handoffs {
            if self.cfg.primary_call_point(OccurrenceOrdinal(occurrence)) != Some(point)
                || !call_points.insert(point)
            { return None; }
            let K::Call { output: 0, argument_points, .. } = &self.cfg.points.get(point.0)?.kind
                else { return None; };
            let [_] = self.cfg.points.get(point.0)?.successors.as_slice() else { return None; };
            let mut lanes = BTreeMap::new();
            for (formal, &argument) in argument_points.iter().enumerate() {
                let K::Read { binding: owner } = &self.cfg.points.get(argument.0)?.kind else { continue; };
                let Some(&key) = by_owner.get(owner) else { continue; };
                let input = *inputs.get(&key)?;
                let transfer = point_of_exact_move(self.cfg, argument)?;
                let K::Move { ty: ScalarType::RuntimeArray { element, .. }, .. } = &self.cfg.points.get(transfer.0)?.kind
                    else { return None; };
                if element.as_ref() != &input.shape.root_element || point <= transfer
                    || *owner_start.get(owner)? >= argument
                    || !transfer_reads.insert(argument) || !moved.insert(transfer)
                    || owner_end.contains_key(owner)
                    || !handoff_ends.entry(owner).or_default().insert(transfer)
                { return None; }
                let actual = handoff_paths.entry(key).or_insert_with(|| (owner, BTreeSet::new()));
                if actual.0 != owner || !actual.1.insert(point) { return None; }
                lanes.insert(formal, IndexedTreeHandoffLane {
                    receipt: key, owner: owner.clone(), input: input.clone(), retired: BTreeSet::new(),
                    cohort_conditions: BTreeSet::new(),
                    cohort_projection: None,
                });
            }
            if lanes.is_empty() || tree_handoffs.insert(occurrence,
                IndexedTreeHandoff { call: occurrence, point, lanes }).is_some()
            { return None; }
        }
        for (key, (owner, calls)) in handoff_paths {
            let source = *inputs.get(&key)?;
            let all_paths = calls.len() == 1 && forward_mandatory.as_ref().is_some_and(|points|
                points.contains(calls.first().expect("collected call")));
            let may_retain = !all_paths
                && self.indexed_tree_handoff_coverage(*owner_start.get(&source.owner)?, &calls, &source.owner)?;
            if may_retain {
                if !indexed_plain_releases.contains_key(owner)
                    || conditional_handoff_inputs.insert(source.owner.clone(), key).is_some()
                { return None; }
            } else if indexed_plain_releases.remove(owner).is_none() { return None; }
            if !inputs_moved.insert(key) { return None; }
        }
        let forward_graph = self.cfg.points.iter().all(|point| point.successors.iter().all(|next| *next > point.id));
        let mut mandatory = BTreeSet::new();
        if !self.facts.indexed_owner_root_releases.is_empty() || !self.facts.indexed_owner_releases.is_empty() {
            // In the forward authored graph, an edge skipping a point
            // witnesses an execution not taking that retirement.
            if !forward_graph { return None; }
            let mut farthest = CfgPointId(0);
            for point in &self.cfg.points {
                if point.successors.is_empty() && point.id != self.cfg.points.last()?.id { return None; }
                if farthest <= point.id { mandatory.insert(point.id); }
                if let Some(next) = point.successors.iter().max() { farthest = farthest.max(*next); }
            }
        }
        // Reuse one traversal workspace. Retaining every retirement's
        // full suffix would need quadratic memory on a long CFG.
        let mut seen = std::collections::HashSet::new();
        let mut pending = Vec::new();
        let mut has_reachable = |start, last, finds: &mut dyn FnMut(CfgPointId) -> bool| -> bool {
            seen.clear();
            pending.clear();
            pending.push(start);
            while let Some(next) = pending.pop() {
                if (forward_graph && next > last) || !seen.insert(next) { continue; }
                if finds(next) { return true; }
                pending.extend(self.cfg.points[next.0].successors.iter().copied());
            }
            false
        };
        let mut indexed_root_releases = HashMap::new();
        let mut conditional_root_releases = conditional_handoff_inputs.keys().cloned().collect::<BTreeSet<_>>();
        let mut root_retirements = BTreeMap::<_, BTreeSet<_>>::new();
        let mut release_points = BTreeSet::new();
        let mut release_addresses = BTreeSet::new();
        for (&invocation, event) in &self.facts.indexed_owner_root_releases {
            let occurrence = *by_owner.get(&event.owner)?;
            let input = inputs.get(&occurrence)?;
            let issued = self.cfg.points.get(event.address.0)?;
            let retired = self.cfg.points.get(event.release.0)?;
            let invoked = self.cfg.points.get(invocation.0)?;
            let K::Borrow { place, loan } = &issued.kind else { return None; };
            let K::Release { target: crate::scalar::ReleaseTarget::Checked { address_point, candidates, .. } } =
                &retired.kind else { return None; };
            if event.element != input.shape.root_element
                || issued.scope != retired.scope || invoked.scope != retired.scope
                || place.binding != event.owner || !place.projections.is_empty() || loan.parent.is_some()
                || loan.origin_place != *place || loan.mode != event.mode
                || *address_point != event.address
                || !matches!(candidates.as_slice(), [candidate] if candidate.origin == event.origin
                    && candidate.place == *place && candidate.loan == *loan)
                || issued.successors.as_slice() != [event.release] || retired.successors.as_slice() != [invocation]
                || self.facts.evaluations.get(&event.address_ordinal) != Some(&event.address)
                || self.cfg.primary_call_point(event.call) != Some(invocation)
                || !matches!(&invoked.kind, K::Call {
                    target: crate::scalar::ResolvedCallTarget::Core(crate::scalar::CoreOperationId::Free),
                    output: 0, argument_points, ..
                } if argument_points.as_slice() == [event.address])
                || !call_points.insert(invocation) || !release_addresses.insert(event.address)
                || !release_points.insert(event.release) || !indexed_plain_releases.contains_key(&event.owner)
                || *owner_start.get(&event.owner)? >= event.address
                || owner_end.contains_key(&event.owner)
                || handoff_ends.get(&event.owner).is_some_and(|ends| ends.iter().any(|&end|
                    has_reachable(end, event.address, &mut |next| next == event.address)
                        || has_reachable(event.address, end, &mut |next| next == end)))
            { return None; }
            if mandatory.contains(&event.release) {
                indexed_plain_releases.remove(&event.owner)?;
            } else {
                conditional_root_releases.insert(input.owner.clone());
            }
            root_retirements.entry(&event.owner).or_default().insert(event.address);
            let mut children = BTreeMap::new();
            for (slot, node) in input.shape.nodes.iter().enumerate() {
                let parent = match node.parent {
                    Some(parent) if parent < slot => input.subtree_identity(parent)?,
                    Some(_) => return None,
                    None => input.owner.clone(),
                };
                if children.insert((parent, node.row.clone(), node.field.clone()), node.presence).is_some() {
                    return None;
                }
            }
            if indexed_root_releases.insert(event.call.0, EmittableIndexedRootRelease {
                owner: event.owner.clone(), element: event.element.clone(), address: event.address_ordinal.0,
                place: event.place.0, mode: event.mode, children,
            }).is_some() { return None; }
        }
        for retirements in root_retirements.values() {
            for &start in retirements {
                let &last = retirements.last()?;
                if last > start && has_reachable(start, last, &mut |next| next != start && retirements.contains(&next))
                { return None; }
            }
        }
        let mut routes = BTreeMap::new();
        for (&occurrence, input) in &inputs {
            let mut paths = BTreeMap::new();
            for (slot, node) in input.shape.nodes.iter().enumerate() {
                if paths.insert((node.parent, &node.row, &node.field), (slot, node)).is_some() { return None; }
            }
            routes.insert(occurrence, paths);
        }
        let mut consumed = BTreeSet::new();
        let mut indexed_releases = HashMap::new();
        let mut indexed_release_points = BTreeSet::new();
        let mut child_events = BTreeMap::<_, BTreeSet<_>>::new();
        let mut child_effect_points = BTreeMap::new();
        let mut retired_at = BTreeMap::<_, BTreeSet<_>>::new();
        let mut indexed_children = BTreeMap::<IndexedTreeInputKey, Vec<(Option<usize>, Option<usize>)>>::new();
        for (&invocation, event) in &self.facts.indexed_owner_releases {
            let receipt = self.facts.indexed_owner_borrows.get(&event.address)?;
            let occurrence = *by_owner.get(&receipt.owner)?;
            let input = inputs.get(&occurrence)?;
            let paths = routes.get(&occurrence)?;
            let mut parent = None;
            for step in &receipt.prefix {
                let &(slot, node) = paths.get(&(parent, &step.row, &step.field))?;
                if node.element != step.element || node.presence != IndexedChildPresence::Live { return None; }
                parent = Some(slot);
            }
            let &(slot, node) = paths.get(&(parent, &receipt.row, &receipt.field))?;
            if node.element != receipt.element || node.presence != IndexedChildPresence::Live { return None; }
            let issued = self.cfg.points.get(event.address.0)?;
            let retired = self.cfg.points.get(event.release.0)?;
            let called = self.cfg.points.get(invocation.0)?;
            let K::Borrow { place, loan } = &issued.kind else { return None; };
            let K::Release { target: crate::scalar::ReleaseTarget::Checked { address_point, candidates, .. } } =
                &retired.kind else { return None; };
            if place.binding != receipt.owner || loan.mode != receipt.mode
                || !matches!(candidates.as_slice(), [candidate]
                    if candidate.origin == receipt.origin && candidate.place == *place && candidate.loan == *loan)
                || *address_point != event.address || issued.scope != retired.scope || called.scope != retired.scope
                || issued.successors.as_slice() != [event.release] || retired.successors.as_slice() != [invocation]
                || self.cfg.primary_call_point(event.call) != Some(invocation)
                || !matches!(&called.kind, K::Call {
                    target: crate::scalar::ResolvedCallTarget::Core(crate::scalar::CoreOperationId::Free),
                    output: 0, argument_points, ..
                } if argument_points.as_slice() == [event.address])
                || *owner_start.get(&receipt.owner)? >= event.address
                || owner_end.get(&receipt.owner).into_iter().copied()
                    .chain(handoff_ends.get(&receipt.owner).into_iter().flatten().copied())
                    .any(|end| has_reachable(end, event.address, &mut |next| next == event.address))
                || !call_points.insert(invocation) || !release_addresses.insert(event.address)
                || !consumed.insert(event.address) || !indexed_release_points.insert(event.release)
                || child_effect_points.insert(event.call.0, event.release).is_some()
            { return None; }
            if root_retirements.get(&receipt.owner).is_some_and(|earlier| earlier.range(..event.address)
                .any(|&start| has_reachable(start, event.address, &mut |next| next == event.address)))
            { return None; }
            child_events.entry((occurrence, slot)).or_default().insert(event.address);
            let identity = match parent {
                Some(parent) => input.subtree_identity(parent)?,
                None => input.owner.clone(),
            };
            let children = match indexed_children.entry(occurrence) {
                std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    // One first-child/next-sibling index per actual input. A
                    // release does not rescan unrelated siblings or allocate
                    // a per-candidate set to rediscover its own descendants.
                    let mut links = vec![(None, None); input.shape.nodes.len()];
                    for (child, node) in input.shape.nodes.iter().enumerate().rev() {
                        let Some(parent) = node.parent else { continue; };
                        if parent >= child { return None; }
                        links[child].1 = links[parent].0.replace(child);
                    }
                    entry.insert(links)
                }
            };
            let mut descendants = BTreeMap::new();
            let mut next = children.get(slot)?.0;
            while let Some(child_slot) = next {
                let child = input.shape.nodes.get(child_slot)?;
                descendants.insert((input.subtree_identity(child.parent?)?, child.row.clone(), child.field.clone()), child.presence);
                if let Some(first) = children.get(child_slot)?.0 {
                    next = Some(first);
                    continue;
                }
                let mut ancestor = child_slot;
                loop {
                    if ancestor == slot { next = None; break; }
                    if let Some(sibling) = children.get(ancestor)?.1 { next = Some(sibling); break; }
                    ancestor = input.shape.nodes.get(ancestor)?.parent?;
                }
            }
            let key = (identity, node.row.clone(), node.field.clone());
            retired_at.entry(key.clone()).or_default().insert(event.release);
            conditional_children.insert(key, IndexedChildPresence::Conditional);
            if indexed_releases.insert(event.call.0, EmittableIndexedOwnerRelease {
                    owner: receipt.owner.clone(), prefix: receipt.prefix.clone(), field: receipt.field.clone(),
                    element: receipt.element.clone(), row: receipt.row.clone(), address: receipt.address.0,
                    place: receipt.issuance.0, selector: receipt.selector.0, mode: receipt.mode, descendants,
                }).is_some()
            { return None; }
        }
        let mut retirement_cone = Vec::new();
        for handoff in tree_handoffs.values_mut().filter(|_| !child_events.is_empty()) {
            // Only addresses from this handoff's actual input receipts can
            // affect its inventory. A forward CFG cannot reach a point
            // before the earliest of those addresses from any of them.
            let entry = handoff.point.0;
            let Some(first) = handoff.lanes.values().flat_map(|lane| {
                child_events.range((lane.receipt, 0)..=(lane.receipt, usize::MAX))
                    .filter_map(|(_, addresses)| addresses.first().map(|point| point.0))
            }).filter(|&point| point < entry).min() else { continue; };
            retirement_cone.clear();
            retirement_cone.resize(entry.checked_sub(first)?.checked_add(1)?, false);
            *retirement_cone.last_mut()? = true;
            for point in self.cfg.points.get(first..entry)?.iter().rev() {
                retirement_cone[point.id.0 - first] = point.successors.iter().any(|next|
                    next.0.checked_sub(first).and_then(|offset| retirement_cone.get(offset)) == Some(&true));
            }
            for lane in handoff.lanes.values_mut() {
                let key = lane.receipt;
                for (&(_, slot), addresses) in child_events.range((key, 0)..=(key, usize::MAX)) {
                    if addresses.iter().any(|address| address.0.checked_sub(first)
                        .and_then(|offset| retirement_cone.get(offset)) == Some(&true))
                    {
                        lane.retired.insert(slot);
                    }
                }
            }
        }
        let overlaps = |occurrence, mut first: usize, second| -> Option<bool> {
            let nodes = &inputs.get(&occurrence)?.shape.nodes;
            loop {
                if first == second { return Some(true); }
                let Some(parent) = nodes.get(first)?.parent else { return Some(false); };
                first = parent;
            }
        };
        for (&(occurrence, slot), addresses) in &child_events {
            let input = inputs.get(&occurrence)?;
            for &address in addresses {
                let mut cursor = Some(slot);
                while let Some(ancestor) = cursor {
                    if child_events.get(&(occurrence, ancestor)).is_some_and(|earlier| earlier.range(..address)
                        .any(|&start| has_reachable(start, address, &mut |next| next == address)))
                    { return None; }
                    cursor = input.shape.nodes.get(ancestor)?.parent;
                }
            }
        }
        // Explicit retirement of a descendant may precede retirement of
        // an ancestor. The original allocation index is still the same,
        // but the previous event's exact flag now governs its custody.
        let presence_at = |inventory: &mut BTreeMap<IndexedChildKey, IndexedChildPresence>, at| {
            for (key, presence) in inventory {
                let Some(retired) = retired_at.get(key) else { continue; };
                let mut earlier = retired.range(..at).peekable();
                if earlier.peek().is_none() { continue; }
                *presence = if earlier.any(|point| mandatory.contains(point)) { IndexedChildPresence::Released }
                else { IndexedChildPresence::Conditional };
            }
        };
        for (&call, release) in &mut indexed_releases {
            presence_at(&mut release.descendants, *child_effect_points.get(&call)?);
        }
        for event in self.facts.indexed_owner_root_releases.values() {
            presence_at(&mut indexed_root_releases.get_mut(&event.call.0)?.children, event.release);
        }
        // The result is a checked loan of the exact surviving child. It
        // transfers that child's physical allocation, never the incoming
        // root, a sibling or the interior address used to access it.
        if let Some((calls, _)) = &checked_forward {
            if calls.is_empty() || checked_output.is_none() { return None; }
            for &call in calls {
                let handoff = tree_handoffs.get(&call)?;
                if formal_trees.is_empty() {
                    if !has_inline_checked_branch || handoff.lanes.is_empty() || !handoff.lanes.values().all(|lane|
                        matches!(lane.receipt, IndexedTreeInputKey::Call(_))) { return None; }
                    continue;
                }
                let passed = handoff.lanes.values().map(|lane| match lane.receipt {
                    IndexedTreeInputKey::Formal(slot) => Some(slot),
                    IndexedTreeInputKey::Call(_) => None,
                }).collect::<Option<BTreeSet<_>>>()?;
                if passed.len() != handoff.lanes.len() || !passed.iter().eq(formal_trees.keys()) { return None; }
            }
        }
        let subtree_parents: BTreeMap<_, BTreeSet<_>> = if checked_output.is_some() && checked_forward.is_none() {
            inputs.iter().map(|(&key, input)| (key, input.shape.nodes.iter().filter_map(|node| node.parent).collect())).collect()
        } else { BTreeMap::new() };
        let mut validate_backing = |issue, indexed: &EmittableIndexedCheckedResult| {
            let source = &indexed.backing.owner;
            if *owner_start.get(source)? >= issue
                || !indexed_plain_releases.contains_key(source)
                || owner_end.get(source).into_iter().copied()
                    .chain(handoff_ends.get(source).into_iter().flatten().copied())
                    .chain(root_retirements.get(source).into_iter().flatten().copied())
                    .any(|end| has_reachable(end, issue, &mut |point| point == issue))
            { return None; }
            let occurrence = *by_owner.get(source)?;
            let paths = routes.get(&occurrence)?;
            let mut parent = None;
            for step in &indexed.backing.prefix {
                let &(slot, node) = paths.get(&(parent, &step.row, &step.field))?;
                if node.element != step.element || node.presence != IndexedChildPresence::Live { return None; }
                parent = Some(slot);
            }
            let &(slot, node) = paths.get(&(parent, &indexed.backing.row, &indexed.backing.field))?;
            if node.element != indexed.backing.element || node.presence != IndexedChildPresence::Live
                || subtree_parents.get(&occurrence)?.contains(&slot)
            { return None; }
            // A result exports one leaf allocation, so only its own slot or
            // an ancestor can retire its backing. Don't revisit sibling or
            // unrelated formal receipts with their own retirement histories.
            let nodes = &inputs.get(&occurrence)?.shape.nodes;
            let mut covering = Some(slot);
            while let Some(child) = covering {
                if child_events.get(&(occurrence, child)).is_some_and(|retirements|
                    retirements.iter().any(|&end| (!forward_graph || end <= issue)
                        && has_reachable(end, issue, &mut |point| point == issue)))
                { return None; }
                let parent = nodes.get(child)?.parent;
                if parent.is_some_and(|parent| parent >= child) { return None; }
                covering = parent;
            }
            let input = inputs.get(&occurrence)?;
            let holder = match parent {
                Some(parent) => input.subtree_identity(parent)?,
                None => input.owner.clone(),
            };
            Some((holder, node.row.clone(), node.field.clone()))
        };
        let mut checked_indexed_alternatives = None;
        let returning = if let Some((ordinal, pointee, mode)) = checked_output.filter(|_| checked_forward.is_none()) {
            if let Some((issue, output, source, field)) = self.checked_returned_backing(ordinal) {
                let indexed = self.indexed_checked_result(issue)?;
                if &indexed.backing.owner != source || &indexed.backing.field != field || &indexed.pointee != pointee
                    || indexed.backing.mode != mode {
                    return None;
                }
                validate_backing(issue, &indexed)?;
                Some(EmittableProjectedReturn {
                    owner: source.clone(), source: source.clone(), field: field.clone(),
                    ordinal: ordinal.0, checked_reference: true, indexed: Some(indexed), read: issue, moved: output, output,
                })
            } else {
                let choice = self.indexed_checked_alternatives(ordinal, pointee, mode)?;
                for (&issue, indexed) in &choice.arms {
                    let key = validate_backing(issue, indexed)?;
                    conditional_children.insert(key, IndexedChildPresence::Conditional);
                }
                checked_indexed_alternatives = Some(choice);
                None
            }
        } else { None };
        let loans = self.indexed_loans(&consumed, &HashMap::new())?;
        let mut crosses_end = |end, region: &BTreeSet<CfgPointId>| -> bool {
            region.last().is_some_and(|&last| (!forward_graph || last >= end)
                && has_reachable(end, last, &mut |point| region.contains(&point)))
        };
        for (&issue, region) in &loans.region {
            let loan = loans.borrows.get(loans.issuances.get(&issue)?)?;
            // The exact selected child leaves this receipt at its authored
            // return address. No live alias of either kind can remain in
            // the consumer's ownership frame at that transfer.
            let reaches_single = returning.as_ref().is_some_and(|output|
                region.contains(&output.read) && output.indexed.as_ref().is_some_and(|indexed| loan.overlaps(&indexed.backing)));
            let reaches_alternative = checked_indexed_alternatives.as_ref().is_some_and(|choice| {
                if region.len() <= choice.arms.len() {
                    region.iter().filter_map(|at| choice.arms.get(at)).any(|indexed| loan.overlaps(&indexed.backing))
                } else {
                    choice.arms.iter().any(|(at, indexed)| region.contains(at) && loan.overlaps(&indexed.backing))
                }
            });
            if reaches_single || reaches_alternative { return None; }
            let occurrence = *by_owner.get(&loan.owner)?;
            let paths = routes.get(&occurrence)?;
            let mut parent = None;
            for step in &loan.prefix {
                let &(slot, node) = paths.get(&(parent, &step.row, &step.field))?;
                if node.element != step.element || node.presence != IndexedChildPresence::Live { return None; }
                parent = Some(slot);
            }
            let &(slot, node) = paths.get(&(parent, &loan.row, &loan.field))?;
            if node.element != loan.element || node.presence != IndexedChildPresence::Live { return None; }
            for (&(root, child), retirements) in child_events.range((occurrence, 0)..=(occurrence, usize::MAX)) {
                if (overlaps(root, slot, child)? || overlaps(root, child, slot)?)
                    && retirements.iter().any(|&retired| crosses_end(retired, region))
                { return None; }
            }
        }
        // Each region is computed from actual uses of one issued loan.
        // A different compatible borrow can coexist only when its typed
        // subtree does not overlap or neither loan is exclusive.
        for (&issue, region) in &loans.region {
            let loan = loans.borrows.get(loans.issuances.get(&issue)?)?;
            if *owner_start.get(&loan.owner)? >= issue
                || owner_end.get(&loan.owner).into_iter().copied()
                    .chain(handoff_ends.get(&loan.owner).into_iter().flatten().copied())
                    .any(|end| crosses_end(end, region))
                || root_retirements.get(&loan.owner).is_some_and(|ends| ends.iter().any(|&end| crosses_end(end, region)))
            { return None; }
            for &point in region {
                if point == issue { continue; }
                let Some(other) = loans.issuances.get(&point).and_then(|address| loans.borrows.get(address))
                else { continue; };
                if loan.overlaps(other) && (loan.mode == crate::scalar::ScalarReferenceMutability::Mutable
                    || other.mode == crate::scalar::ScalarReferenceMutability::Mutable)
                { return None; }
            }
        }
        let read_points: BTreeSet<_> = loans.reads.values().map(|read| read.point).collect();
        let writes: BTreeSet<_> = loans.reads.values().filter_map(|access| {
            self.facts.indexed_owner_accesses.get(&access.point)
                .filter(|site| site.write).map(|_| access.point)
        }).collect();
        let table_points: BTreeSet<_> = table_operations.into_iter().filter_map(|&ordinal|
            self.facts.evaluations.get(&OccurrenceOrdinal(ordinal)).copied()).collect();
        if self.cfg.points.iter().any(|point| match &point.kind {
            K::Call { .. } => !call_points.contains(&point.id),
            K::Borrow { .. } => !loans.issuances.contains_key(&point.id) && !release_addresses.contains(&point.id)
                && !returning.as_ref().is_some_and(|output| output.read == point.id)
                && !checked_indexed_alternatives.as_ref().is_some_and(|choice| choice.arms.contains_key(&point.id)),
            K::ReadPlace { candidates, .. } => (!candidates.is_empty() || opaque_empty_place_read(point))
                && !read_points.contains(&point.id) && !table_points.contains(&point.id)
                && !checked_uses.contains(&point.id),
            K::AssignThrough { .. } => !writes.contains(&point.id),
            K::Move { .. } => !moved.contains(&point.id),
            K::Release { .. } => !release_points.contains(&point.id) && !indexed_release_points.contains(&point.id),
            K::Assign { .. } | K::MoveThrough { .. }
            | K::DeferredMove { .. } | K::DeferredMoveThrough { .. } | K::DeferredArrayElement { .. }
            | K::Invalidate { .. } | K::ReborrowThrough { .. } => true,
            K::Read { binding } => by_owner.contains_key(binding) && !transfer_reads.contains(&point.id),
            K::ReturnOutput { checked, .. } => *checked
                && !returning.as_ref().is_some_and(|output| output.output == point.id)
                && !checked_indexed_alternatives.as_ref().is_some_and(|choice| choice.output == point.id)
                && !checked_forward.as_ref().is_some_and(|(_, output)| *output == point.id),
            K::Evaluate(ScalarExpression::AnonymousCallable { .. }) => !table_points.contains(&point.id),
            K::Evaluate(ScalarExpression::RawAddress { .. } | ScalarExpression::GeneratedArray { .. }
                | ScalarExpression::IndexedInvoke { .. }) => true,
            _ => false,
        }) { return None; }
        let leaving = self.facts.scope_exit_bindings.as_ref()?;
        let mut owner_scopes = BTreeMap::new();
        for (&exit, bindings) in leaving {
            for owner in bindings.iter() {
                let Some(&start) = owner_start.get(owner) else { continue; };
                let boundary = self.cfg.points.get(exit.0)?;
                let scope = self.cfg.points.get(start.0)?.scope;
                let block = if self.facts.indexed_tree_formals.contains_key(owner)
                    && matches!(by_owner[owner], IndexedTreeInputKey::Formal(_))
                { root_block } else { positions.get(&start)?.0 };
                if boundary.scope != scope || !matches!(&boundary.kind, K::ScopeExit)
                    || exit <= start || owner_scopes.insert(owner, block).is_some()
                { return None; }
            }
        }
        if owner_scopes.len() != by_owner.len() { return None; }
        let mut received_block_releases = BTreeMap::<_, Vec<_>>::new();
        for (owner, element) in indexed_plain_releases {
            received_block_releases.entry(*owner_scopes.get(&owner)?).or_default().push((owner, element));
        }
        Some(ClosedProjectedOwner {
            bindings: events, received_trees, formal_trees, tree_handoffs, tree_handoff_inputs: inputs_moved, conditional_handoff_inputs, conditional_children, indexed_move_roots,
            received_block_releases, returning, checked_indexed_alternatives, forwarded_checked: checked_forward.map(|(calls, _)| calls).unwrap_or_default(),
            forwarded_other_checked: independent_checked_calls.keys().copied().collect(),
            indexed_borrows: loans.borrows, indexed_accesses: loans.reads,
            indexed_root_releases, indexed_root_release_points: release_points, conditional_root_releases,
            indexed_releases, indexed_release_points,
            ..Default::default()
        })
    }

    fn indexed_checked_result(&self, issue: CfgPointId) -> Option<EmittableIndexedCheckedResult> {
        self.facts.indexed_checked_result_addresses.get(&issue)
            .map(|(receipt, place)| EmittableIndexedCheckedResult {
                backing: EmittableIndexedOwnerBorrow {
                    owner: receipt.owner.clone(), prefix: receipt.prefix.clone(), field: receipt.field.clone(),
                    element: receipt.element.clone(), row: receipt.row.clone(), address: receipt.address.0,
                    place: receipt.issuance.0, selector: receipt.selector.0, mode: receipt.mode,
                },
                element_place: place.element.0, element_selector: place.selector.0,
                member: place.member.as_ref().map(|(ordinal, field)| (ordinal.0, field.clone())),
                pointee: place.pointee.clone(),
            })
    }

    pub(in crate::scalar) fn closed_checked_returned_owner(
        &self, lanes: &BTreeMap<ScalarStructFieldId, ScalarType>, ordinal: OccurrenceOrdinal,
    ) -> Option<ClosedProjectedOwner> {
        let (read, output, source, field) = self.checked_returned_backing(ordinal)?;
        if !lanes.contains_key(field) { return None; }
        let indexed = self.indexed_checked_result(read);
        let owner = if indexed.is_some() { source } else { &self.facts.projected_array_accesses.get(&read)?.owner };
        self.closed_owners_with_return(lanes, HashMap::new(), Some(EmittableProjectedReturn {
            owner: owner.clone(), source: source.clone(), field: field.clone(),
            ordinal: ordinal.0, checked_reference: true, indexed, read, moved: output, output,
        }), None, None, None, None, &BTreeSet::new())
    }

    fn indexed_checked_alternatives(
        &self, ordinal: OccurrenceOrdinal, pointee: &ScalarType, mode: crate::scalar::ScalarReferenceMutability,
    ) -> Option<CheckedIndexedAlternatives> {
        let mut arms = BTreeMap::new();
        let mut places = BTreeMap::new();
        let mut addresses = BTreeSet::new();
        let mut nulls = BTreeSet::new();
        let mut choices = BTreeSet::new();
        let output = self.authenticated_checked_return_leaves(ordinal, |at| { choices.insert(at); }, |_| None, |point, origins| {
            if let Some(null) = self.facts.indexed_result_nulls.get(&point.id) {
                let possible = point.possible_origins.as_ref()?;
                let &origin = possible.first()?;
                if possible.len() != 1 || self.facts.evaluations.get(null) != Some(&point.id)
                    || !matches!(&point.kind, CfgPointKind::Evaluate(ScalarExpression::Name { name, .. }) if name == "null")
                    || !matches!(self.cfg.facts.get(origin.0), Some(crate::scalar::ReferenceOrigin::Null { span })
                        if *span == point.source_span.range)
                    || !nulls.insert(null.0)
                { return None; }
                origins.insert(origin);
                return Some(());
            }
            let (receipt, _) = self.facts.indexed_checked_result_addresses.get(&point.id)?;
            if self.facts.evaluations.get(&receipt.address) != Some(&point.id) { return None; }
            let (origin, owner, field) = self.checked_backing_origin(point.id, receipt.address)?;
            let indexed = self.indexed_checked_result(point.id)?;
            if &indexed.pointee != pointee || &indexed.backing.owner != owner || &indexed.backing.field != field
                || indexed.backing.mode != mode
                || places.insert(indexed.element_place, point.id).is_some() || !addresses.insert(receipt.address.0)
                || arms.insert(point.id, indexed).is_some()
            { return None; }
            origins.insert(origin);
            Some(())
        })?;
        if arms.is_empty() || (arms.len() == 1 && nulls.is_empty()) { return None; }
        // A nested choice is a view of a selected child as well. Owning
        // arrays built in its containing block still retire at that exact
        // lexical end; they do not escape with the checked address.
        let enclosing_choices = self.facts.evaluations.iter().filter_map(|(occurrence, point)|
            choices.contains(point).then_some(occurrence.0)).collect();
        Some(CheckedIndexedAlternatives { ordinal: ordinal.0, output, arms, places, addresses, enclosing_choices, nulls })
    }

    pub(in crate::scalar) fn closed_indexed_checked_alternatives_for_mode(
        &self, project: &crate::scalar::ScalarProject, ordinal: OccurrenceOrdinal, pointee: &ScalarType,
        mode: crate::scalar::ScalarReferenceMutability,
    ) -> Option<ClosedProjectedOwner> {
        let choice = self.indexed_checked_alternatives(ordinal, pointee, mode)?;
        let mut lane_structures = BTreeSet::new();
        let mut lanes = BTreeMap::new();
        for indexed in choice.arms.values() {
            let field = &indexed.backing.field;
            // An arm may use another struct, but never a different
            // interpretation of the same nominal allocation field.
            if lane_structures.insert(&field.structure) {
                for (field, element) in crate::scalar::static_calls::projected_fields(project, field)? {
                    if lanes.insert(field, element).is_some() { return None; }
                }
            }
        }
        self.closed_owners_with_return(&lanes, HashMap::new(), None, None, Some(choice), None, None, &BTreeSet::new())
    }

    // The caller has matched an ordinary non-owning scalar output against
    // the resolved signature. Certify its exact marker and final cleanup;
    // other forms (including reference/aggregate output) take their own path.
    pub(in crate::scalar) fn closed_plain_scalar_owner(
        &self, lanes: &BTreeMap<ScalarStructFieldId, ScalarType>,
        scalar_calls: &BTreeSet<CfgPointId>,
    ) -> Option<ClosedProjectedOwner> {
        self.closed_plain_scalar_owner_with_borrows(lanes, scalar_calls, HashMap::new())
    }

    pub(in crate::scalar) fn closed_plain_scalar_owner_with_borrows(
        &self, lanes: &BTreeMap<ScalarStructFieldId, ScalarType>,
        scalar_calls: &BTreeSet<CfgPointId>, borrows: HashMap<usize, EmittableProjectedBorrow>,
    ) -> Option<ClosedProjectedOwner> {
        use CfgPointKind as K;
        let [.., output, exit, end] = self.cfg.points.as_slice() else { return None; };
        if !matches!(output.kind, K::ReturnOutput { output: 0, checked: false, value_point }
                if value_point < output.id)
            || output.successors.as_slice() != [exit.id]
            || exit.successors.as_slice() != [end.id]
            || !matches!(end.kind, K::Return)
            || !end.successors.is_empty()
        { return None; }
        self.closed_owners_with_return(lanes, borrows, None, None, None, Some((output.id, exit.id)), None, scalar_calls)
    }

    pub(in crate::scalar) fn indexed_call_reborrow(
        &self, issue: CfgPointId, pointer_ordinal: OccurrenceOrdinal,
    ) -> Option<(EmittableIndexedCallReborrow, EmittableIndexedOwnerBorrow)> {
        use CfgPointKind as K;
        use super::super::{ReferenceOrigin, ScalarPlace};
        let child = self.cfg.points.get(issue.0)?;
        let K::Borrow { place, loan } = &child.kind else { return None; };
        let ScalarPlace::Dereference { pointer, .. } = &place.place else { return None; };
        let ScalarExpression::Name { span, .. } = pointer.as_ref() else { return None; };
        let [ReferencePlaceProjection::Dereference(projected)] = place.projections.as_slice() else { return None; };
        let parent_loan = loan.parent.as_deref()?;
        if projected.as_ref() != parent_loan || loan.origin_place != *place
            || place.binding != parent_loan.origin_place.binding || parent_loan.parent.is_some()
            || (loan.mode == crate::scalar::ScalarReferenceMutability::Mutable && parent_loan.mode != loan.mode)
        { return None; }
        let [read] = self.predecessors.get(issue.0)?.as_slice() else { return None; };
        let read = self.cfg.points.get(read.0)?;
        let K::Read { binding: holder } = &read.kind else { return None; };
        if self.facts.evaluations.get(&pointer_ordinal) != Some(&read.id) || read.source_span.range != *span
            || read.scope != child.scope || read.successors.as_slice() != [issue]
        { return None; }
        let parent_origin = read.possible_origins.as_ref()?.first()?;
        let child_origin = child.possible_origins.as_ref()?.first()?;
        if read.possible_origins.as_ref()?.len() != 1 || child.possible_origins.as_ref()?.len() != 1 {
            return None;
        }
        let ReferenceOrigin::Fresh { allocation, loan: origin_loan } = self.cfg.facts.get(parent_origin.0)?
        else { return None; };
        if origin_loan != parent_loan || !matches!(self.cfg.facts.get(child_origin.0)?,
            ReferenceOrigin::Fresh { allocation: same, loan: issued } if allocation == same && issued == loan)
        { return None; }
        let mut origins = self.facts.indexed_owner_borrows.iter()
            .filter(|(_, receipt)| &receipt.origin == parent_origin);
        let (&parent, source) = origins.next()?;
        if origins.next().is_some() || source.owner != place.binding || source.mode != parent_loan.mode {
            return None;
        }
        Some((EmittableIndexedCallReborrow { parent, holder_read: read.id, holder: holder.clone(),
            pointer: pointer_ordinal.0 },
            EmittableIndexedOwnerBorrow { owner: source.owner.clone(), prefix: source.prefix.clone(),
                field: source.field.clone(), element: source.element.clone(), row: source.row.clone(),
                place: source.issuance.0, address: source.address.0, selector: source.selector.0, mode: source.mode }))
    }

    fn indexed_loans(
        &self, consumed: &BTreeSet<CfgPointId>, transient: &HashMap<usize, EmittableProjectedBorrow>,
    ) -> Option<IndexedLoans> {
        use CfgPointKind as K;
        let mut loans = IndexedLoans::default();
        let mut origins = HashMap::new();
        let mut handles = BTreeMap::new();
        let mut used_holders = BTreeSet::new();
        let direct: BTreeMap<_, _> = transient.values().filter(|borrow| borrow.reborrow.is_none()).filter_map(|borrow|
            borrow.indexed.as_ref().map(|indexed| (borrow.issuance, (borrow, indexed)))).collect();
        for (&issue, receipt) in &self.facts.indexed_owner_borrows {
            if let Some(&(borrow, indexed)) = direct.get(&issue) {
                if consumed.contains(&issue)
                    || borrow.result_reads.last().copied().unwrap_or(borrow.invocation) != borrow.retirement
                    || indexed.owner != receipt.owner || indexed.prefix != receipt.prefix || indexed.field != receipt.field
                    || indexed.element != receipt.element || indexed.row != receipt.row || indexed.mode != receipt.mode
                    || indexed.address != receipt.address.0 || indexed.place != receipt.issuance.0 || indexed.selector != receipt.selector.0
                    || loans.issuances.insert(issue, receipt.address.0).is_some()
                    || loans.borrows.insert(receipt.address.0, indexed.clone()).is_some()
                    || loans.uses.insert(borrow.invocation, issue).is_some()
                { return None; }
                let region = loans.region.entry(issue).or_default();
                // The checked call enrollment ensures each remaining
                // argument is a neutral scalar on this unique forward path.
                let mut cursor = issue;
                while cursor < borrow.invocation {
                    if !region.insert(cursor) { return None; }
                    let [next] = self.cfg.points.get(cursor.0)?.successors.as_slice() else { return None; };
                    if *next <= cursor { return None; }
                    cursor = *next;
                }
                if cursor != borrow.invocation || !region.insert(cursor) { return None; }
                // A returned Copy-row child is still borrowed from this
                // exact allocation at each sealed scalar read, not merely
                // until the invocation that constructs the reference.
                let mut work = Vec::new();
                for &read in &borrow.result_reads {
                    if read <= borrow.invocation || !matches!(self.cfg.points.get(read.0)?.kind, K::ReadPlace { .. })
                        || loans.uses.insert(read, issue).is_some()
                    { return None; }
                    work.push(read);
                }
                while let Some(point) = work.pop() {
                    if point < borrow.invocation { return None; }
                    if !region.insert(point) { continue; }
                    let incoming = self.predecessors.get(point.0)?;
                    if incoming.is_empty() || incoming.iter().any(|edge| *edge >= point) { return None; }
                    work.extend(incoming);
                }
                continue;
            }
            if consumed.contains(&issue) { continue; }
            let point = self.cfg.points.get(issue.0)?;
            let [bind] = point.successors.as_slice() else { return None; };
            let K::Borrow { place, loan } = &point.kind else { return None; };
            let K::Bind { binding } = &self.cfg.points.get(bind.0)?.kind else { return None; };
            if place.binding != receipt.owner || loan.mode != receipt.mode
                || self.initialized.get(bind).copied().flatten() != Some(issue)
                || handles.insert(binding, issue).is_some()
                || origins.insert(receipt.origin, (issue, receipt)).is_some()
                || loans.issuances.insert(issue, receipt.address.0).is_some()
                || loans.borrows.insert(receipt.address.0, EmittableIndexedOwnerBorrow {
                    owner: receipt.owner.clone(), prefix: receipt.prefix.clone(), field: receipt.field.clone(), element: receipt.element.clone(),
                    row: receipt.row.clone(), address: receipt.address.0,
                    place: receipt.issuance.0, selector: receipt.selector.0, mode: receipt.mode,
                }).is_some()
            { return None; }
        }
        if direct.keys().any(|issue| !loans.issuances.contains_key(issue)) { return None; }
        // A copy can extend a shared loan, not create one. Only the
        // ordinary checked direct-copy receipt identifies eligible binds.
        for &bind in &self.facts.checked_shared_copy_installs {
            let Some(value) = self.initialized.get(&bind).copied().flatten() else { continue; };
            let Some((source, destination)) = crate::scalar::reference::checked_shared_copy_edge(&self.cfg.points, bind, value)
                else { continue; };
            let Some(&issue) = handles.get(source) else { continue; };
            let receipt = self.facts.indexed_owner_borrows.get(&issue)?;
            let point = self.cfg.points.get(value.0)?;
            if receipt.mode != crate::scalar::ScalarReferenceMutability::Shared
                || !point.possible_origins.as_ref().is_some_and(|origins|
                    origins.len() == 1 && origins.contains(&receipt.origin))
                || handles.insert(destination, issue).is_some()
                || !used_holders.insert(value)
            { return None; }
        }
        for borrow in transient.values().filter(|borrow| borrow.reborrow.is_some()) {
            let reborrow = borrow.reborrow.as_ref()?;
            let original = borrow.indexed.as_ref()?;
            if borrow.result_reads.last().copied().unwrap_or(borrow.invocation) != borrow.retirement
                || handles.get(&reborrow.holder) != Some(&reborrow.parent)
                || loans.issuances.get(&reborrow.parent) != Some(&original.address)
                || !used_holders.insert(reborrow.holder_read)
                // Retain the parent through both issuing and consuming the
                // temporary loan; each point is an authenticated use.
                || loans.uses.insert(borrow.issuance, reborrow.parent).is_some()
                || loans.uses.insert(borrow.invocation, reborrow.parent).is_some()
            { return None; }
            let needed = loans.region.entry(reborrow.parent).or_default();
            let mut work = vec![borrow.invocation];
            // The returned reference remains a child of this exact loan.
            // Treat every authenticated read as a use of the same backing,
            // so retirement cannot cross a reaching path to a later read.
            for &read in &borrow.result_reads {
                if read <= borrow.invocation || !matches!(self.cfg.points.get(read.0)?.kind, K::ReadPlace { .. })
                    || loans.uses.insert(read, reborrow.parent).is_some()
                { return None; }
                work.push(read);
            }
            while let Some(edge) = work.pop() {
                if edge < reborrow.parent { return None; }
                if !needed.insert(edge) || edge == reborrow.parent { continue; }
                let incoming = self.predecessors.get(edge.0)?;
                if incoming.is_empty() || incoming.iter().any(|prior| *prior >= edge) { return None; }
                work.extend(incoming);
            }
        }
        for (&point, read) in &self.facts.indexed_owner_accesses {
            let candidate = self.cfg.points.get(point.0)?;
            let pointer = match (&candidate.kind, read.write) {
                (K::ReadPlace { pointer_point: Some(pointer), reads_origin: false, .. }, false)
                | (K::AssignThrough { pointer_point: pointer, .. }, true) => *pointer,
                _ => return None,
            };
            let holder = self.cfg.points.get(pointer.0)?;
            let possible = if read.write { holder.possible_origins.as_ref() }
                else { candidate.possible_origins.as_ref().filter(|origins| !origins.is_empty())
                    .or(holder.possible_origins.as_ref()) };
            let Some(possible) = possible else { continue; };
            let mut from_indexed = possible.iter().filter_map(|origin| origins.get(origin));
            let Some(&(issue, receipt)) = from_indexed.next() else { continue; };
            let K::Read { binding: handle } = &holder.kind else { return None; };
            if possible.len() != 1 || (read.write && receipt.mode != crate::scalar::ScalarReferenceMutability::Mutable)
                || handles.get(handle) != Some(&issue)
                || self.facts.evaluations.get(&read.handle) != Some(&pointer)
                || read.field.as_ref().is_some_and(|(_, field)|
                    !matches!(&receipt.element, ScalarType::Struct(row) if row == &field.structure)
                    || !matches!(&candidate.kind, K::ReadPlace { place: crate::ScalarPlace::Field {
                        field: crate::scalar::ScalarFieldReference::Resolved(actual), .. }, .. }
                        | K::AssignThrough { place: crate::ScalarPlace::Field {
                            field: crate::scalar::ScalarFieldReference::Resolved(actual), .. }, .. }
                        if actual == field))
                || !used_holders.insert(pointer)
                || loans.uses.insert(point, issue).is_some()
                || loans.reads.insert(read.access.0, EmittableIndexedOwnerAccess {
                    address: receipt.address.0, handle: read.handle.0, binding: handle.clone(), selector: read.selector.0, point, field: read.field.clone(),
                }).is_some()
            { return None; }
            let needed = loans.region.entry(issue).or_default();
            let mut work = vec![point];
            while let Some(edge) = work.pop() {
                if edge < issue { return None; }
                if !needed.insert(edge) || edge == issue { continue; }
                let incoming = self.predecessors.get(edge.0)?;
                if incoming.is_empty() || incoming.iter().any(|prior| *prior >= edge) { return None; }
                work.extend(incoming);
            }
        }
        if loans.issuances.keys().any(|issue| !loans.region.get(issue).is_some_and(|edges| edges.contains(issue)))
            || self.cfg.points.iter().any(|point| match &point.kind {
                K::Read { binding } if handles.contains_key(binding) => !used_holders.contains(&point.id),
                K::Assign { target, .. } | K::Move { place: target, .. } | K::Borrow { place: target, .. }
                    if handles.contains_key(&target.binding) => true,
                _ => false,
            })
        { return None; }
        Some(loans)
    }

    fn indexed_root<'b>(&'b self, owner: &'b ReferenceBindingId) -> &'b ReferenceBindingId {
        self.facts.indexed_owner_moves.get(owner).map(|receipt| &receipt.root)
            .or_else(|| self.facts.indexed_detached_roots.get(owner)).unwrap_or(owner)
    }

    fn closed_owners_with_return(
        &self, lanes: &BTreeMap<ScalarStructFieldId, ScalarType>,
        borrows: HashMap<usize, EmittableProjectedBorrow>, returning: Option<EmittableProjectedReturn>,
        tree_output: Option<IndexedTreeOutput>, checked_indexed_alternatives: Option<CheckedIndexedAlternatives>, plain_scalar_tail: Option<(CfgPointId, CfgPointId)>,
        returning_record: Option<EmittableProjectedRecordReturn>,
        scalar_calls: &BTreeSet<CfgPointId>,
    ) -> Option<ClosedProjectedOwner> {
        use CfgPointKind as K;
        use ProjectedOwnerTransition as T;
        let exit = if let Some(output) = returning.as_ref().map(|returned| returned.output)
            .or(returning_record.as_ref().map(|returned| returned.output))
            .or(tree_output.as_ref().map(|returned| returned.output))
            .or(checked_indexed_alternatives.as_ref().map(|returned| returned.output)) {
            let [exit] = self.cfg.points.get(output.0)?.successors.as_slice() else { return None; };
            let last = self.cfg.points.last()?;
            if !matches!(last.kind, K::Return) || self.cfg.points.get(exit.0)?.successors.as_slice() != [last.id] {
                return None;
            }
            *exit
        } else if let Some((_, exit)) = plain_scalar_tail { exit }
        else { self.cfg.points.last()?.id };
        if !matches!(self.cfg.points.get(exit.0)?.kind, K::ScopeExit) { return None; }
        let mut neutral = BTreeSet::new();
        if let Some((output, _)) = plain_scalar_tail { neutral.insert(output); }
        let mut scalar_members = BTreeSet::new();
        for (&point, (owner, field, ordinal)) in &self.facts.carrier_scalar_members {
            if lanes.contains_key(field) { return None; }
            let matches_place = |place: &ReferencePlaceId| place.binding == *owner
                && matches!(place.projections.as_slice(), [ReferencePlaceProjection::Field(crate::scalar::ScalarFieldReference::Resolved(actual))]
                    if actual == field);
            let exact = match &self.cfg.points.get(point.0)?.kind {
                K::ReadPlace { candidates, pointer_point: None, reads_origin: false, .. } =>
                    matches!(candidates.as_slice(), [place] if matches_place(place)),
                K::Assign { target, rhs_point, .. } => matches_place(target)
                    && self.facts.installs.get(ordinal) == Some(&FrozenInstall { rhs: *rhs_point, install: point })
                    && self.installed.get(&point).copied().flatten().map(|(_, rhs)| rhs) == Some(*rhs_point),
                _ => false,
            };
            if !exact { return None; }
            scalar_members.insert(point);
        }
        let mut typed_effects = scalar_calls.clone();
        if let Some(record) = &returning_record {
            typed_effects.extend(record.movements.iter().filter_map(|movement| movement.formal_call));
        }
        typed_effects.extend(self.record_inputs.values().map(|receipt| receipt.caller));
        for point in &self.cfg.points {
            // The intrinsic has no arguments, exposes no owner or loan,
            // and terminates execution rather than unwinding this scope.
            if matches!(&point.kind, K::Call { output: 0, argument_points,
                target: ResolvedCallTarget::Core(CoreOperationId::SystemPanic), .. }
                if argument_points.is_empty())
            {
                typed_effects.insert(point.id);
                continue;
            }
            let K::Call { target: ResolvedCallTarget::Core(CoreOperationId::ArrayLen), argument_points, .. } =
                &point.kind else { continue; };
            let [argument] = argument_points.as_slice() else { continue; };
            let Some(issued) = self.cfg.points.get(argument.0) else { continue; };
            let K::Borrow { place, loan } = &issued.kind else { continue; };
            if issued.successors.as_slice() == [point.id] && place.projections.is_empty()
                && loan.origin_place == *place
                && (self.facts.indexed_owner_moves.contains_key(&place.binding)
                    || self.facts.detached_projected_arrays.contains_key(&place.binding))
            {
                typed_effects.extend([*argument, point.id]);
            }
        }
        let mut accesses = HashMap::new();
        for &point in self.facts.projected_array_accesses.keys() {
            let access = self.checked_access_shape(point)?;
            if !lanes.contains_key(&access.field) { return None; }
            if access.store_rhs.is_some() { neutral.insert(point); }
            if self.facts.projected_checked_result_addresses.contains_key(&point)
                && (!returning.as_ref().is_some_and(|output| output.checked_reference && output.read == point)
                    || !typed_effects.insert(point))
            { return None; }
            if accesses.insert(access.place.0, EmittableProjectedAccess {
                owner: access.owner.clone(), selector: access.index.0, field: access.field.clone(),
                detached: access.detached_from.is_some(),
            }).is_some() { return None; }
        }
        for &point in self.facts.indexed_checked_result_addresses.keys() {
            if !(returning.as_ref().is_some_and(|output| output.read == point && output.indexed.is_some())
                || checked_indexed_alternatives.as_ref().is_some_and(|selected| selected.arms.contains_key(&point)))
                || !typed_effects.insert(point)
            { return None; }
        }
        for (&call, borrow) in &borrows {
            if borrow.indexed.is_some() {
                if call != borrow.call || !matches!(&self.cfg.points.get(borrow.invocation.0)?.kind,
                    K::Call { output: 0, argument_points, .. } if argument_points.first() == Some(&borrow.issuance))
                { return None; }
                continue;
            }
            if call != borrow.call || !lanes.contains_key(&borrow.field) || borrow.issuance >= borrow.invocation
                || borrow.invocation > borrow.retirement
                || !matches!(&self.cfg.points.get(borrow.issuance.0)?.kind, K::Borrow { place, loan }
                    if place.binding == borrow.owner && loan.origin_place == *place
                        && matches!(place.projections.as_slice(),
                            [ReferencePlaceProjection::Field(crate::scalar::ScalarFieldReference::Resolved(actual))]
                            if *actual == borrow.field))
                || !matches!(&self.cfg.points.get(borrow.invocation.0)?.kind,
                    K::Call { output: 0, argument_points, .. }
                        if argument_points.first() == Some(&borrow.issuance))
                || !typed_effects.insert(borrow.issuance) || !typed_effects.insert(borrow.invocation)
            { return None; }
            if borrow.result_reads.last().copied().unwrap_or(borrow.invocation) != borrow.retirement {
                return None;
            }
            // The bound shared child remains live until its last recorded
            // read. The exact source-use certificate owns every load here.
            for &read in &borrow.result_reads {
                if read <= borrow.invocation || !matches!(self.cfg.points.get(read.0)?.kind, K::ReadPlace { .. })
                    || !typed_effects.insert(read)
                { return None; }
            }
        }
        let stable_rows = self.facts.indexed_owner_installs.values().map(|receipt| &receipt.index)
            .chain(self.facts.indexed_owner_borrows.values().flat_map(|receipt|
                std::iter::once(&receipt.row).chain(receipt.prefix.iter().map(|step| &step.row))))
            .filter_map(|row| match row { IndexedOwnerRow::Stable(binding) => Some(binding), _ => None })
            .collect::<BTreeSet<_>>();
        // Runtime selector equality is authorized by the immutable
        // checked binding, not by an equal spelling or a runtime guard.
        if !stable_rows.is_empty() && self.cfg.points.iter().any(|point| match &point.kind {
            K::Assign { target, .. } | K::Move { place: target, .. }
            | K::DeferredMove { place: target, .. } => stable_rows.contains(&target.binding),
            K::Borrow { place, loan } => stable_rows.contains(&place.binding)
                && loan.mode == crate::scalar::ScalarReferenceMutability::Mutable,
            _ => false,
        }) { return None; }
        let mut index_release_at = BTreeMap::new();
        let mut indexed_releases = HashMap::new();
        let mut consumed = BTreeSet::new();
        for (&invocation, event) in &self.facts.indexed_owner_releases {
            let issued = self.cfg.points.get(event.address.0)?;
            let receipt = self.facts.indexed_owner_borrows.get(&event.address)?;
            let K::Borrow { place, loan } = &issued.kind else { return None; };
            let retirement = self.cfg.points.get(event.release.0)?;
            let K::Release { target: crate::scalar::ReleaseTarget::Checked { address_point, candidates, .. } } =
                &retirement.kind else { return None; };
            if !matches!(candidates.as_slice(), [candidate]
                    if candidate.origin == receipt.origin && candidate.place == *place && candidate.loan == *loan)
                || issued.successors.as_slice() != [event.release] || retirement.successors.as_slice() != [invocation]
                || *address_point != event.address
                || !matches!(&self.cfg.points.get(invocation.0)?.kind,
                    K::Call { target: crate::scalar::ResolvedCallTarget::Core(crate::scalar::CoreOperationId::Free),
                        argument_points, output: 0, .. } if argument_points.as_slice() == [event.address])
                || !consumed.insert(event.address) || !typed_effects.insert(event.address)
                || !typed_effects.insert(event.release) || !typed_effects.insert(invocation)
                || index_release_at.insert(event.release, event.call.0).is_some()
                || indexed_releases.insert(event.call.0, EmittableIndexedOwnerRelease {
                    owner: receipt.owner.clone(), prefix: receipt.prefix.clone(), field: receipt.field.clone(), element: receipt.element.clone(),
                    row: receipt.row.clone(), address: receipt.address.0, place: receipt.issuance.0,
                    selector: receipt.selector.0, mode: receipt.mode, descendants: BTreeMap::new(),
                }).is_some()
            { return None; }
        }
        let mut root_release_at = BTreeMap::new();
        let mut indexed_root_releases = HashMap::new();
        for (&invocation, event) in &self.facts.indexed_owner_root_releases {
            let issued = self.cfg.points.get(event.address.0)?;
            let K::Borrow { place, loan } = &issued.kind else { return None; };
            let retirement = self.cfg.points.get(event.release.0)?;
            let K::Release { target: crate::scalar::ReleaseTarget::Checked { address_point, candidates, .. } } =
                &retirement.kind else { return None; };
            if event.owner != place.binding || loan.mode != event.mode || !place.projections.is_empty()
                || self.facts.evaluations.get(&event.address_ordinal) != Some(&event.address)
                || !matches!(candidates.as_slice(), [candidate] if candidate.origin == event.origin
                    && candidate.place == *place && candidate.loan == *loan)
                || issued.successors.as_slice() != [event.release] || retirement.successors.as_slice() != [invocation]
                || *address_point != event.address
                || !matches!(&self.cfg.points.get(invocation.0)?.kind,
                    K::Call { target: crate::scalar::ResolvedCallTarget::Core(crate::scalar::CoreOperationId::Free),
                        argument_points, output: 0, .. } if argument_points.as_slice() == [event.address])
                || !typed_effects.insert(event.address) || !typed_effects.insert(event.release) || !typed_effects.insert(invocation)
                || root_release_at.insert(event.release, event.call.0).is_some()
                || indexed_root_releases.insert(event.call.0, EmittableIndexedRootRelease {
                    owner: event.owner.clone(), element: event.element.clone(),
                    address: event.address_ordinal.0,
                    place: event.place.0, mode: event.mode, children: BTreeMap::new(),
                }).is_some()
            { return None; }
        }
        let indexed_loans = self.indexed_loans(&consumed, &borrows)?;
        for &issue in indexed_loans.issuances.keys() {
            if !typed_effects.insert(issue) { return None; }
        }
        for &read in indexed_loans.uses.keys() {
            if !typed_effects.insert(read) { return None; }
        }
        neutral.extend(&typed_effects);
        let mut bindings: HashMap<_, Vec<EmittableProjectedBindingEvent>> = HashMap::new();
        let mut replacements = HashMap::new();
        let mut releases = Vec::new();
        let mut record_block_releases = BTreeMap::<usize, Vec<ProjectedFieldLane>>::new();
        let mut local_record_exits = BTreeMap::<CfgPointId, Vec<ProjectedFieldLane>>::new();
        let mut owners = BTreeSet::new();
        let mut transfers = BTreeSet::new();
        let mut installs = BTreeSet::new();
        let mut assign = BTreeSet::new();
        let mut births = BTreeSet::new();
        let mut crossed_births = BTreeSet::new();
        let mut crossed_detaches = BTreeSet::new();
        let mut exact_detaches = BTreeSet::new();
        let mut indexed_installs = HashMap::new();
        let mut indexed_plain_releases = BTreeMap::new();
        let mut successor = BTreeMap::new();
        let mut terminal_cache = BTreeMap::new();
        let wrapped: BTreeSet<_> = self.facts.indexed_carrier_roots.values()
            .chain(self.facts.indexed_carrier_installs.values().filter_map(|(_, root)| root.as_ref()))
            .chain(self.facts.indexed_owner_installs.values().filter(|receipt| receipt.populated_child)
                .map(|receipt| self.indexed_root(&receipt.child))).collect();
        for (destination, receipt) in &self.facts.indexed_owner_moves {
            successor.entry(&receipt.source).and_modify(|entry| *entry = None).or_insert(Some(destination));
        }
        for receipt in self.facts.indexed_root_replacements.values() {
            successor.entry(&receipt.source).and_modify(|entry| *entry = None)
                .or_insert(Some(&receipt.destination));
        }
        for (&point, receipt) in &self.facts.indexed_owner_installs {
            if receipt.carrier.as_ref().is_some_and(|(_, field)| !lanes.contains_key(field))
                || !neutral.insert(point) || !assign.insert(point) || !transfers.insert(receipt.transfer)
                || indexed_installs.insert(receipt.receiver.0, EmittableIndexedOwnerInstall {
                    owner: receipt.owner.clone(), field: receipt.child_field.clone(),
                    child: receipt.child.clone(), subtree: None, element: receipt.element.clone(),
                    rhs: receipt.value.0, selector: receipt.selector.0, index: receipt.index.clone(), previous: IndexedChildPresence::Released,
                }).is_some()
            { return None; }
            if receipt.carrier.is_none() && !wrapped.contains(self.indexed_root(&receipt.owner)) {
                let row = ScalarType::Struct(receipt.child_field.structure.clone());
                let mut terminal = &receipt.owner;
                let mut seen = BTreeSet::new();
                while let Some(next) = successor.get(terminal) {
                    if let Some(&known) = terminal_cache.get(terminal) {
                        terminal = known;
                        break;
                    }
                    if !seen.insert(terminal) { return None; }
                    terminal = (*next)?;
                }
                terminal_cache.extend(seen.into_iter().map(|prior| (prior, terminal)));
                if indexed_plain_releases.insert(terminal.clone(), row.clone()).is_some_and(|prior| prior != row) {
                    return None;
                }
            }
        }
        let anchors = self.facts.projected_array_accesses.values()
            .map(|access| (&access.field.structure, access.detached_from.as_ref().unwrap_or(&access.owner)))
            .chain(borrows.values().filter(|loan| loan.indexed.is_none())
                .map(|loan| (&loan.field.structure, &loan.owner)))
            .chain(self.facts.indexed_owner_installs.values().filter_map(|receipt|
                receipt.carrier.as_ref().map(|(owner, field)| (&field.structure, owner))))
            .chain(self.facts.indexed_carrier_roots.keys().map(|(owner, field)| (&field.structure, owner)))
            .chain(self.facts.indexed_carrier_installs.values().map(|((owner, field), _)| (&field.structure, owner)))
            .chain(self.record_inputs.values().flat_map(|receipt|
                receipt.fields.keys().map(move |field| (&field.structure, &receipt.destination))))
            .chain(returning.as_ref().map(|output| (&output.field.structure, &output.source)))
            .chain(returning_record.iter().flat_map(|record| record.movements.iter().flat_map(|movement|
                record.fields.iter().map(move |field| (&field.structure, &movement.owner)))))
            .collect::<BTreeSet<_>>();
        let returned_scope_exits = returning_record.iter().flat_map(|record| record.movements.iter())
            .filter_map(|movement| {
                let end = movement.scope_exit?;
                self.facts.scope_exit_bindings.as_ref()?.get(&end)?.contains(&movement.owner)
                    .then_some((&movement.owner, end))
            }).collect::<BTreeMap<_, _>>();
        let terminals = if !anchors.is_empty() { self.retirement_owners(exit, anchors, &returned_scope_exits)? }
            else if !indexed_plain_releases.is_empty() { BTreeSet::new() }
            else { return None; };
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for field in lanes.keys() {
            groups.entry(&field.structure).or_default().push(field);
        }
        let mut roots = Vec::new();
        for (&point, access) in &self.facts.projected_array_accesses {
            let requested = if access.detached_from.is_some() { &[][..] }
                else { std::slice::from_ref(&access.field) };
            roots.push(Probe::Before(point, &access.owner, requested));
        }
        for (&point, receipt) in &self.facts.indexed_owner_installs {
            roots.push(Probe::Before(point, &receipt.owner, &[]));
            roots.push(Probe::Before(receipt.rhs, &receipt.child, &[]));
        }
        let installed_children = self.facts.indexed_owner_installs.values()
            .map(|receipt| &receipt.child)
            .chain(self.facts.projected_array_inputs.values().flatten().filter_map(|input| {
                if !lanes.contains_key(&input.field)
                    || input.transfer? != point_of_exact_move(self.cfg, input.value)?
                { return None; }
                let K::Read { binding } = &self.cfg.points.get(input.value.0)?.kind else { return None; };
                Some(binding)
            }))
            .collect::<BTreeSet<_>>();
        let mut local_accesses = BTreeMap::new();
        for (&point, access) in &self.facts.local_indexed_scalar_accesses {
            if !installed_children.contains(&access.owner) { continue; }
            let target = match (&self.cfg.points.get(point.0)?.kind, access.store_rhs) {
                (K::Assign { target, rhs_point, .. }, Some(rhs)) if *rhs_point == rhs
                    && self.facts.installs.get(&access.place) == Some(&FrozenInstall { rhs, install: point })
                    && self.installed.get(&point).copied().flatten().map(|(_, rhs)| rhs) == Some(rhs) =>
                {
                    self.install_corridor(rhs, access.evaluated_index, &[])?;
                    if !neutral.insert(point) || !assign.insert(point) { return None; }
                    target
                }
                (K::ReadPlace { candidates, pointer_point: None, reads_origin: false, .. }, None) => {
                    let [place] = candidates.as_slice() else { return None; };
                    if !typed_effects.insert(point) { return None; }
                    place
                }
                _ => return None,
            };
            let exact = match (&access.field, target.projections.as_slice()) {
                (None, [ReferencePlaceProjection::Index(_)]) => true,
                (Some(field), [ReferencePlaceProjection::Index(_),
                    ReferencePlaceProjection::Field(crate::scalar::ScalarFieldReference::Resolved(actual))]) => field == actual,
                _ => false,
            };
            if target.binding != access.owner || !exact
                || self.facts.evaluations.get(&access.index) != Some(&access.evaluated_index)
            { return None; }
            self.install_corridor(access.evaluated_index, point, &[])?;
            roots.push(Probe::Before(point, &access.owner, &[]));
            local_accesses.insert(point, &access.owner);
        }
        // A local result arm can create an exclusively owned tree that
        // does not exist in the other paths at all. Its exact lexical exit
        // must close the remaining inventory before that arm joins.
        let mut branch_endpoints = BTreeMap::new();
        let mut indexed_branch_releases: BTreeMap<usize, Vec<(ReferenceBindingId, ScalarType)>> = BTreeMap::new();
        let mut branch_roots = BTreeSet::new();
        if checked_indexed_alternatives.is_some() {
            let exits = self.facts.scope_exit_bindings.as_ref()?;
            let mut named_endpoints = BTreeMap::new();
            for (&end, leaving) in exits {
                for owner in leaving.iter().filter(|owner| indexed_plain_releases.contains_key(*owner)) {
                    if named_endpoints.insert(owner, end).is_some() { return None; }
                }
            }
            for (&(block, _, _), definition) in &self.facts.definitions {
                let bind = match *definition { BindingDefinition::Allocation { bind } | BindingDefinition::Initialized { bind, .. } => bind };
                let point = self.cfg.points.get(bind.0)?;
                let K::Bind { binding: owner } = &point.kind else { continue; };
                if !indexed_plain_releases.contains_key(owner) { continue; }
                let &end = named_endpoints.get(owner)?;
                if end == exit { continue; }
                let endpoint = self.cfg.points.get(end.0)?;
                if end <= bind || endpoint.scope != point.scope || !matches!(endpoint.kind, K::ScopeExit)
                    || branch_endpoints.insert(owner, end).is_some()
                { return None; }
                indexed_branch_releases.entry(block.0).or_default().push((owner.clone(), indexed_plain_releases.get(owner)?.clone()));
                branch_roots.insert(owner.clone());
            }
        }
        let mut indexed_branch_exits = BTreeMap::<CfgPointId, Vec<&ReferenceBindingId>>::new();
        for (&owner, &end) in &branch_endpoints {
            indexed_branch_exits.entry(end).or_default().push(owner);
        }
        let mut scoped_inventory = BTreeMap::new();
        if !branch_endpoints.is_empty() {
            let binding_scopes: BTreeMap<_, _> = self.cfg.points.iter().filter_map(|point| {
                let K::Bind { binding } = &point.kind else { return None; };
                Some((binding, point.scope))
            }).collect();
            let mut parents = BTreeMap::<_, Option<_>>::new();
            let mut direct = BTreeMap::<_, BTreeSet<_>>::new();
            for site in self.facts.indexed_owner_installs.values().filter(|receipt| receipt.populated_child) {
                let parent = self.indexed_root(&site.owner);
                let child = self.indexed_root(&site.child);
                let candidate = parents.entry(child).or_insert(Some(parent));
                if *candidate != Some(parent) { *candidate = None; }
                direct.entry(parent).or_default().insert(child);
            }
            let mut work: Vec<_> = branch_endpoints.iter().map(|(&owner, &end)|
                self.cfg.points.get(end.0).map(|point| (self.indexed_root(owner), point.scope)))
                .collect::<Option<_>>()?;
            while let Some((root, scope)) = work.pop() {
                if scoped_inventory.insert(root, scope).is_some_and(|prior| prior != scope) { return None; }
                for &child in direct.get(root).into_iter().flatten() {
                    if parents.get(child) == Some(&Some(root)) && binding_scopes.get(child) == Some(&scope)
                        && !scoped_inventory.contains_key(child)
                    { work.push((child, scope)); }
                }
            }
        }
        for owner in indexed_plain_releases.keys() {
            if let Some(output) = tree_output.as_ref().filter(|output| &output.owner == owner) {
                roots.push(Probe::Before(output.read, owner, &[]));
                transfers.insert(output.moved);
            } else {
                roots.push(Probe::Before(branch_endpoints.get(owner).copied().unwrap_or(exit), owner, &[]));
            }
        }
        if tree_output.as_ref().is_some_and(|output| !transfers.contains(&output.moved)) { return None; }
        for (&issue, receipt) in &self.facts.indexed_owner_borrows {
            if wrapped.contains(self.indexed_root(&receipt.owner)) {
                roots.push(Probe::Before(issue, &receipt.owner, &[]));
            }
        }
        for loan in borrows.values().filter(|loan| loan.indexed.is_none()) {
            roots.push(Probe::Before(loan.issuance, &loan.owner, std::slice::from_ref(&loan.field)));
        }
        for input in self.record_inputs.values() {
            if let RecordInputOrigin::Formal(receipt) = &input.origin {
                let K::Call { argument_points, .. } = &self.cfg.points.get(receipt.call.0)?.kind else { return None; };
                let [read] = argument_points.as_slice() else { return None; };
                if !transfers.insert(receipt.moved) { return None; }
                for field in input.fields.keys() {
                    roots.push(Probe::Before(*read, &receipt.source, std::slice::from_ref(field)));
                }
            }
        }
        for (structure, terminal) in terminals {
            for &field in groups.get(structure)? {
                let path = std::slice::from_ref(field);
                let mut moved_here = false;
                for movement in returning_record.iter().filter(|record| record.fields.contains(field))
                    .flat_map(|record| record.movements.iter()).filter(|movement| terminal == &movement.owner)
                {
                    roots.push(Probe::Before(movement.read, terminal, path));
                    transfers.insert(movement.moved);
                    moved_here = true;
                }
                if moved_here { continue; }
                if let Some(output) = returning.as_ref().filter(|output| &output.field == field && terminal == &output.source) {
                    if !output.checked_reference {
                        roots.push(Probe::Before(output.read, &output.owner, &[]));
                        transfers.insert(output.moved);
                    }
                } else {
                    let lane = (terminal.clone(), field.clone());
                    let leaves_callable = self.facts.scope_exit_bindings.as_ref()?.get(&exit)?.contains(terminal);
                    if leaves_callable {
                        roots.push(Probe::Before(exit, terminal, path));
                        releases.push(lane);
                    } else {
                        let (endpoint, block) = self.ordinary_owner_exit(terminal)?;
                        roots.push(Probe::Before(endpoint, terminal, path));
                        local_record_exits.entry(endpoint).or_default().push(lane.clone());
                        record_block_releases.entry(block).or_default().push(lane);
                    }
                }
            }
        }
        if returning.as_ref().is_some_and(|output| !output.checked_reference && !transfers.contains(&output.moved)) { return None; }
        roots.sort_unstable();
        // Recovery belongs only to a standard birth that is itself
        // the unique backing feeding the outgoing pair. Other allocations
        // in this frame keep ordinary allocation and failure semantics.
        let recovery_birth = returning.as_ref().filter(|output| !output.checked_reference).and_then(|output| {
            let lineage = self.closed_lineage(vec![Probe::Before(output.read, &output.owner, &[])],
                &neutral, &mut BTreeSet::new(), &mut BTreeSet::new())?;
            let mut births = lineage.values().flatten().filter(|transition|
                matches!(transition, T::Construction { .. } | T::Standard { .. }));
            match (births.next()?, births.next()) {
                (T::Standard { birth, .. }, None) if birth.no_prior_owned_locals => Some(birth.bind),
                _ => None,
            }
        });
        let transitions = self.closed_lineage(roots, &neutral, &mut crossed_births, &mut crossed_detaches)?;
        let mut carrier_flow = IndexedCarrierFlow::default();
        let (retirements, indexed_replacements, detached_releases, vacant_releases, conditional_children, branch_children,
            absent_join_points, explicit_roots, conditional_root_releases) = self.verify_closed_owner_flow(&transitions, exit, &releases, &local_record_exits, &indexed_plain_releases, &borrows, &indexed_loans, (&index_release_at, &indexed_releases),
                (&root_release_at, &mut indexed_root_releases), returning.as_ref(), returning_record.as_ref(), tree_output.as_ref(), checked_indexed_alternatives.as_ref(), &indexed_branch_exits, &branch_roots, &scoped_inventory, &local_accesses, &mut carrier_flow)?;
        // These are compile-time inventory keys for mutually exclusive
        // physical roots, never an authority to use a second lexical owner.
        let mut subtree_choices = BTreeMap::<ReferenceBindingId, ReferenceBindingId>::new();
        for alternate in carrier_flow.subtree_choices.keys() {
            let mut root = alternate;
            let mut cached = None;
            let mut traversed = BTreeSet::new();
            while let Some(next) = carrier_flow.subtree_choices.get(root) {
                if let Some(representative) = subtree_choices.get(root) {
                    cached = Some(representative.clone());
                    break;
                }
                if !traversed.insert(root) { return None; }
                root = next;
            }
            let root = cached.unwrap_or_else(|| root.clone());
            subtree_choices.extend(traversed.into_iter().map(|source| (source.clone(), root.clone())));
        }
        let logical_key = |(root, row, field): IndexedChildKey|
            (subtree_choices.get(&root).cloned().unwrap_or(root), row, field);
        let logical_presence = |table: BTreeMap<IndexedChildKey, IndexedChildPresence>| {
            let mut merged = BTreeMap::new();
            for (key, presence) in table {
                let provisional = subtree_choices.contains_key(&key.0);
                let key = logical_key(key);
                if provisional { merged.entry(key).or_insert(presence); }
                else { merged.insert(key, presence); }
            }
            merged
        };
        let mut optional_subtrees = HashMap::new();
        if !carrier_flow.optional_subtrees.is_empty() {
            let mut occurrences = BTreeMap::new();
            for (&ordinal, &point) in &self.facts.evaluations {
                if carrier_flow.optional_subtrees.contains_key(&point)
                    && occurrences.insert(point, ordinal).is_some()
                { return None; }
            }
            for (point, choices) in carrier_flow.optional_subtrees {
                let mut selected = BTreeMap::new();
                for (key, root) in choices {
                    let root = subtree_choices.get(&root).cloned().unwrap_or(root);
                    if selected.insert(logical_key(key), root.clone()).is_some_and(|prior| prior != root) {
                        return None;
                    }
                }
                optional_subtrees.insert(occurrences.get(&point)?.0, selected);
            }
        }
        for (call, descendants) in carrier_flow.explicit_indexed_descendants {
            indexed_releases.get_mut(&call)?.descendants = descendants;
        }
        for receipts in indexed_releases.values_mut().map(|release| &mut release.descendants)
            .chain(indexed_root_releases.values_mut().map(|release| &mut release.children))
        {
            let mut normalized = BTreeMap::new();
            for (key, status) in std::mem::take(receipts) {
                if normalized.insert(logical_key(key), status).is_some_and(|prior| prior != status) {
                    return None;
                }
            }
            *receipts = normalized;
        }
        let conditional_children = logical_presence(conditional_children);
        let branch_children = logical_presence(branch_children);
        // Hold each absence grant against the exact authored conditional,
        // not against another join involving the same lexical child.
        let mut absent_child_joins = HashMap::new();
        let mut initially_absent_children = BTreeSet::new();
        if !absent_join_points.is_empty() {
            let mut occurrences = BTreeMap::new();
            for (&expression, &point) in &self.facts.evaluations {
                if absent_join_points.contains_key(&point) && occurrences.insert(point, expression).is_some() {
                    return None;
                }
            }
            for (point, keys) in absent_join_points {
                let keys: BTreeSet<_> = keys.into_iter().map(logical_key).collect();
                initially_absent_children.extend(keys.iter().cloned());
                absent_child_joins.insert(occurrences.get(&point)?.0, keys);
            }
        }
        for (&point, receipt) in &self.facts.indexed_owner_installs {
            let install = indexed_installs.get_mut(&receipt.receiver.0)?;
            install.previous = *indexed_replacements.get(&point)?;
            install.subtree = carrier_flow.nested_installs.remove(&point);
        }
        let mut plain_types = HashMap::new();
        let mut indexed_move_roots = BTreeMap::new();
        plain_types.extend(indexed_plain_releases.iter());
        for receipt in self.facts.indexed_owner_installs.values() {
            if plain_types.insert(&receipt.child, &receipt.element).is_some_and(|prior| prior != &receipt.element) {
                return None;
            }
        }
        for transition in transitions.values().flatten() {
            let (binding, moved) = match transition {
                T::IndexedMove { owner, source, element, transfer, .. } => {
                    if !transfers.insert(*transfer)
                        || plain_types.insert(*source, *element).is_some_and(|prior| prior != *element)
                        || plain_types.insert(*owner, *element).is_some_and(|prior| prior != *element)
                    { return None; }
                    indexed_move_roots.insert((*owner).clone(), carrier_flow.aliases.get(owner)
                        .unwrap_or_else(|| self.indexed_root(owner)).clone());
                    continue;
                }
                T::FieldFromLiteral { source, transfer, .. }
                | T::FieldReplacement { source, transfer, source_field: None, .. } => (*source, *transfer),
                T::RootReplacement { receipt, .. } => {
                    if plain_types.insert(&receipt.destination, &receipt.element).is_some_and(|prior| prior != &receipt.element) {
                        return None;
                    }
                    (&receipt.source, receipt.transfer)
                }
                T::FieldReplacement { source, transfer, field, source_field: Some(source_field), .. } => {
                    let K::Move { owner, place, ty: ScalarType::RuntimeArray { element, .. }, .. } =
                        &self.cfg.points.get(transfer.0)?.kind else { return None; };
                    if owner != *source || lanes.get(*source_field) != Some(element.as_ref())
                        || lanes.get(*field) != Some(element.as_ref())
                        || !matches!(place.projections.as_slice(),
                            [ReferencePlaceProjection::Field(crate::scalar::ScalarFieldReference::Resolved(actual))]
                                if actual == *source_field)
                    { return None; }
                    continue;
                }
                _ => continue,
            };
            let K::Move { owner, place, ty: ScalarType::RuntimeArray { element, .. }, .. } =
                &self.cfg.points.get(moved.0)?.kind else { return None; };
            if owner != binding || !place.projections.is_empty()
                || plain_types.insert(binding, element.as_ref()).is_some_and(|prior| prior != element.as_ref())
            { return None; }
        }
        let recover_standard_origin = recovery_birth.is_some();
        let mut planned_bind_events = 0;
        let mut received_record_fields = BTreeMap::new();
        for (&(block, item, position), definition) in &self.facts.definitions {
            let bind = match *definition {
                BindingDefinition::Allocation { bind } | BindingDefinition::Initialized { bind, .. } => bind,
            };
            let Some(transitions) = transitions.get(&bind) else { continue; };
            if let Some(receipt) = self.record_inputs.get(&bind) {
                let owner = &receipt.destination;
                let fields = &receipt.fields;
                let proved = transitions.iter().map(|transition| match transition {
                    T::RecordInput { owner: actual, field, call: actual_call, incoming }
                        if *actual == owner && actual_call == &receipt.ordinal && incoming == &receipt.caller => Some(*field),
                    _ => None,
                }).collect::<Option<BTreeSet<_>>>()?;
                if proved.len() != transitions.len() || !proved.into_iter().eq(fields.keys())
                    || received_record_fields.insert((block.0, item, position),
                        (owner.clone(), receipt.ordinal.0, fields.clone())).is_some()
                    || !installs.insert(bind)
                { return None; }
                planned_bind_events += transitions.len();
                owners.insert(owner);
                continue;
            }
            let events = bindings.entry((block.0, item, position)).or_default();
            for transition in transitions {
                let (owner, element, kind) = match transition {
                    T::Construction { owner, pair } => {
                        let element = *plain_types.get(owner)?;
                        // A factory could create obligations inside an
                        // aggregate row. The field-only transport does
                        // not own or retire any such row inhabitants.
                        if matches!(element, ScalarType::Struct(_)) || !births.insert(pair.construction) { return None; }
                        (*owner, element, EmittableProjectedBinding::Generated { construction: pair.extent.construction.0 })
                    }
                    T::Standard { owner, birth } => {
                        if !births.insert(birth.placeholder) { return None; }
                        (*owner, *plain_types.get(owner)?, EmittableProjectedBinding::Standard {
                            count: birth.count.0, recover: recovery_birth == Some(birth.bind),
                        })
                    }
                    T::IndexedMove { owner, source, element, rhs, .. } =>
                        (*owner, *element, EmittableProjectedBinding::IndexedMove { source: (*source).clone(), rhs: rhs.0 }),
                    T::FieldFromLiteral { owner, field, source, rhs, transfer } => {
                        if !transfers.insert(*transfer) { return None; }
                        (*owner, lanes.get(field)?, EmittableProjectedBinding::Literal {
                            field: (*field).clone(), source: (*source).clone(), rhs: rhs.0,
                        })
                    }
                    T::WholeMove { owner, field, source, transfer, arm_moves } => {
                        transfers.insert(*transfer);
                        if let Some(arms) = arm_moves { transfers.extend(arms.iter().map(|(move_point, _)| *move_point)); }
                        (*owner, lanes.get(field)?, EmittableProjectedBinding::Move { field: (*field).clone(), source: (*source).clone(),
                            choice: arm_moves.map(|arms| arms.map(|(_, ordinal)| ordinal)) })
                    }
                    T::SelectRecord { owner, field, arms, .. } => {
                        transfers.extend(arms.iter().map(|arm| arm.moved));
                        let cleanup_block = if arms.iter().any(|arm| !arm.local) {
                            let (endpoint, block) = self.ordinary_owner_exit(owner)?;
                            (endpoint != exit).then_some(block)
                        } else { None };
                        (*owner, lanes.get(field)?, EmittableProjectedBinding::SelectRecord {
                            field: (*field).clone(), arms: arms.map(|arm| (arm.owner.clone(), arm.ordinal, arm.local)),
                            cleanup_block,
                        })
                    }
                    T::DetachField { owner, field, source, transfer, rhs } => {
                        if !transfers.insert(*transfer) || !exact_detaches.insert(*transfer) { return None; }
                        if self.facts.indexed_detached_roots.contains_key(owner) {
                            let root = carrier_flow.aliases.get(owner)?;
                            indexed_move_roots.insert((*owner).clone(), root.clone());
                        }
                        (*owner, lanes.get(field)?, EmittableProjectedBinding::Detach {
                            field: (*field).clone(), source: (*source).clone(), rhs: rhs.0,
                        })
                    }
                    T::FieldReplacement { .. } | T::RootReplacement { .. } | T::RecordInput { .. } => return None,
                };
                if events.first().is_some_and(|prior: &EmittableProjectedBindingEvent| prior.owner != *owner
                    || std::mem::discriminant(&prior.kind) != std::mem::discriminant(&kind))
                { return None; }
                events.push(EmittableProjectedBindingEvent { owner: owner.clone(), kind, element: element.clone() });
                owners.insert(owner);
                planned_bind_events += 1;
            }
            if !installs.insert(bind) { return None; }
        }
        let mut planned_assign_events = 0;
        let mut root_replacements = HashMap::new();
        for (&point, transitions) in &transitions {
            for transition in transitions {
                if let T::RootReplacement { receipt, .. } = transition {
                    let (root, retired) = carrier_flow.replacement.remove(&point)?;
                    if root != receipt.destination || !assign.insert(point) || !transfers.insert(receipt.transfer)
                        || root_replacements.insert(receipt.destination_place.0, EmittableRootReplacement {
                            owner: receipt.destination.clone(), source: receipt.source.clone(),
                            rhs: receipt.source_value.0, element: receipt.element.clone(), retired,
                        }).is_some()
                    { return None; }
                    owners.insert(&receipt.destination);
                    planned_assign_events += 1;
                    continue;
                }
                let T::FieldReplacement { owner, field, destination, source, source_field, source_occurrence, transfer, .. } = transition else { continue; };
                if !assign.insert(point) || !transfers.insert(*transfer)
                    || (source_field.is_some() && !exact_detaches.insert(*transfer))
                    || replacements.insert(destination.0, EmittableProjectedReplacement {
                        owner: (*owner).clone(), field: (*field).clone(), source: (*source).clone(),
                        source_field: source_field.cloned(), source_occurrence: source_occurrence.map(|occurrence| occurrence.0),
                        retire_previous: *retirements.get(&point)?,
                        indexed_retirement: carrier_flow.replacement.remove(&point),
                    }).is_some()
                { return None; }
                owners.insert(*owner);
                planned_assign_events += 1;
            }
        }
        if planned_bind_events + planned_assign_events != transitions.values().map(Vec::len).sum::<usize>()
            || !crossed_births.is_subset(&births) || !crossed_detaches.is_subset(&exact_detaches)
        { return None; }
        for events in bindings.values() {
            let planned: BTreeSet<_> = events.iter().filter_map(|event| match &event.kind {
                EmittableProjectedBinding::Literal { field, .. } | EmittableProjectedBinding::Move { field, .. }
                | EmittableProjectedBinding::SelectRecord { field, .. } => Some(field),
                EmittableProjectedBinding::Generated { .. } | EmittableProjectedBinding::Standard { .. }
                    | EmittableProjectedBinding::Detach { .. } | EmittableProjectedBinding::IndexedMove { .. }
                    | EmittableProjectedBinding::FixedArray { .. } | EmittableProjectedBinding::FixedArrayMove { .. } => None,
            }).collect();
            if planned.is_empty() {
                if events.len() != 1 { return None; }
            } else {
                let expected = groups.get(&planned.first()?.structure)?;
                if planned.len() != events.len() || planned.len() != expected.len()
                    || !expected.iter().all(|field| planned.contains(field))
                { return None; }
            }
        }
        // All lanes validate their own source and retirement. The shared census
        // rejects uses outside that union, including opaque sibling operations.
        for point in &self.cfg.points {
            match &point.kind {
                K::Read { binding } if owners.contains(binding) =>
                    if !point_of_exact_move(self.cfg, point.id).is_some_and(|moved| transfers.contains(&moved)) {
                        return None;
                    },
                K::Move { owner, .. } if owners.contains(owner) =>
                    if !transfers.contains(&point.id) { return None; },
                K::Bind { binding } if owners.contains(binding) =>
                    if !installs.contains(&point.id) { return None; },
                K::Assign { target, .. } if owners.contains(&target.binding) =>
                    if !assign.contains(&point.id) && !self.facts.projected_array_accesses.contains_key(&point.id)
                        && !scalar_members.contains(&point.id) {
                        return None;
                    },
                K::ReadPlace { candidates, .. } if opaque_empty_place_read(point)
                    || candidates.iter().any(|place| owners.contains(&place.binding)) =>
                    if !self.facts.projected_array_accesses.contains_key(&point.id)
                        && !scalar_members.contains(&point.id) && !typed_effects.contains(&point.id)
                        && !point_of_exact_move(self.cfg, point.id).is_some_and(|moved| exact_detaches.contains(&moved))
                    { return None; },
                K::ReturnOutput { .. } if returning.as_ref().is_some_and(|result| result.output == point.id) => {},
                K::ReturnOutput { .. } if returning_record.as_ref().is_some_and(|result| result.output == point.id) => {},
                K::ReturnOutput { .. } if tree_output.as_ref().is_some_and(|result| result.output == point.id) => {},
                K::ReturnOutput { .. } if checked_indexed_alternatives.as_ref().is_some_and(|result| result.output == point.id) => {},
                K::ReturnOutput { .. } if plain_scalar_tail.is_some_and(|(output, _)| output == point.id) => {},
                K::Return if (returning.is_some() || returning_record.is_some() || tree_output.is_some() || checked_indexed_alternatives.is_some() || plain_scalar_tail.is_some()) && point.successors.is_empty() => {},
                K::Call { .. } | K::Borrow { .. } | K::Release { .. } | K::AssignThrough { .. } if typed_effects.contains(&point.id) => {},
                K::Call { .. } | K::AssignThrough { .. } | K::MoveThrough { .. }
                | K::DeferredMoveThrough { .. } | K::DeferredArrayElement { .. }
                | K::DeferredMove { .. } | K::Borrow { .. } | K::ReborrowThrough { .. }
                | K::Invalidate { .. } | K::Release { .. } | K::Return | K::ReturnOutput { .. }
                | K::Evaluate(ScalarExpression::RawAddress { .. } | ScalarExpression::IndexedInvoke { .. }
                    | ScalarExpression::Call { .. } | ScalarExpression::AnonymousCallable { .. }) => return None,
                _ => {}
            }
        }
        for (owner, former) in carrier_flow.standalone {
            if indexed_plain_releases.insert(owner, lanes.get(&former)?.clone()).is_some() { return None; }
        }
        indexed_plain_releases.retain(|owner, _| !explicit_roots.contains(owner));
        for owner in branch_roots { indexed_plain_releases.remove(&owner)?; }
        let returning_tree = if let Some(output) = tree_output {
            indexed_plain_releases.remove(&output.owner)?;
            Some((output.owner, output.ordinal, carrier_flow.returned_tree.take()?))
        } else { None };
        Some(ClosedProjectedOwner { bindings, fixed_array_releases: BTreeSet::new(), indexed_installs, indexed_move_roots, subtree_choices, optional_subtrees,
            indexed_carrier_roots: carrier_flow.terminal, indexed_releases, indexed_root_releases,
            indexed_root_release_points: root_release_at.into_keys().collect(), conditional_root_releases, conditional_children, branch_children, initially_absent_children, absent_child_joins,
            indexed_release_points: index_release_at.into_keys().collect(), indexed_borrows: indexed_loans.borrows,
            indexed_accesses: indexed_loans.reads, replacements, root_replacements, accesses, borrows,
            elements: lanes.clone(), releases, record_block_releases, returning, returning_record, record_return_stamp: None, formal_record_calls: BTreeMap::new(), record_call_stamps: BTreeMap::new(), received_record_fields, returning_tree, inline_tree_abi: None, forwarded_tree: None, forwarded_checked: BTreeSet::new(), forwarded_other_checked: BTreeSet::new(), checked_indexed_alternatives, received_trees: BTreeMap::new(), formal_trees: BTreeMap::new(), tree_handoffs: BTreeMap::new(), tree_handoff_inputs: BTreeSet::new(), conditional_handoff_inputs: BTreeMap::new(), received_block_releases: BTreeMap::new(), indexed_branch_releases, recover_standard_origin, indexed_plain_releases, detached_releases, vacant_releases })
    }

    fn verify_closed_owner_flow<'b>(
        &'b self, transitions: &BTreeMap<CfgPointId, Vec<ProjectedOwnerTransition<'b>>>,
        release: CfgPointId, releases: &'b [ProjectedFieldLane],
        local_record_exits: &'b BTreeMap<CfgPointId, Vec<ProjectedFieldLane>>,
        indexed_plain_releases: &'b BTreeMap<ReferenceBindingId, ScalarType>,
        borrows: &'b HashMap<usize, EmittableProjectedBorrow>,
        indexed_loans: &'b IndexedLoans,
        indexed_releases: (&'b BTreeMap<CfgPointId, usize>, &'b HashMap<usize, EmittableIndexedOwnerRelease>),
        root_releases: (&BTreeMap<CfgPointId, usize>, &mut HashMap<usize, EmittableIndexedRootRelease>),
        returning: Option<&'b EmittableProjectedReturn>,
        returning_record: Option<&'b EmittableProjectedRecordReturn>,
        tree_output: Option<&'b IndexedTreeOutput>,
        checked_indexed_alternatives: Option<&'b CheckedIndexedAlternatives>,
        indexed_branch_exits: &'b BTreeMap<CfgPointId, Vec<&'b ReferenceBindingId>>,
        branch_roots: &BTreeSet<ReferenceBindingId>,
        scoped_inventory: &BTreeMap<&ReferenceBindingId, crate::scalar::ReferenceScopeId>,
        local_accesses: &BTreeMap<CfgPointId, &'b ReferenceBindingId>,
        carrier_flow: &mut IndexedCarrierFlow,
    ) -> Option<(BTreeMap<CfgPointId, bool>, BTreeMap<CfgPointId, IndexedChildPresence>, BTreeMap<ProjectedFieldLane, ReferenceBindingId>,
        BTreeSet<ProjectedFieldLane>, BTreeMap<IndexedChildKey, IndexedChildPresence>,
        BTreeMap<IndexedChildKey, IndexedChildPresence>, BTreeMap<CfgPointId, BTreeSet<IndexedChildKey>>,
        BTreeSet<ReferenceBindingId>, BTreeSet<ReferenceBindingId>)> {
        use CfgPointKind as K;
        use ProjectedOwnerTransition as T;
        type Owner<'a> = (&'a ReferenceBindingId, Option<&'a ScalarStructFieldId>);
        type ChildRows<'a> = BTreeMap<&'a ScalarStructFieldId, BTreeMap<&'a IndexedOwnerRow, IndexedChildPresence>>;
        type NestedRoots<'a> = BTreeMap<&'a ReferenceBindingId, BTreeMap<(&'a IndexedOwnerRow, &'a ScalarStructFieldId), &'a ReferenceBindingId>>;

        // Capture the exact live/retired state at this particular free,
        // independently of any later cleanup or branch.
        fn release_inventory<'a>(
            root: &'a ReferenceBindingId,
            children: &BTreeMap<&'a ReferenceBindingId, ChildRows<'a>>,
            nested: &NestedRoots<'a>,
        ) -> Option<BTreeMap<IndexedChildKey, IndexedChildPresence>> {
            let mut receipts = BTreeMap::new();
            let mut seen = BTreeSet::new();
            let mut pending = vec![(root, false)];
            while let Some((owner, retired)) = pending.pop() {
                if !seen.insert(owner) { return None; }
                let fields = children.get(owner)?;
                for (&field, rows) in fields {
                    for (&row, &presence) in rows {
                        let presence = if retired { IndexedChildPresence::Released } else { presence };
                        let key = (owner.clone(), row.clone(), field.clone());
                        if receipts.insert(key, presence).is_some() { return None; }
                        if let Some(&child) = nested.get(owner).and_then(|edges| edges.get(&(row, field))) {
                            pending.push((child, presence == IndexedChildPresence::Released));
                        }
                    }
                }
            }
            Some(receipts)
        }

        // Remove a tree of concrete typed owners. A root can be in only one
        // incoming edge; a repeated or missing allocation cannot be retired.
        fn drain<'a>(
            root: &'a ReferenceBindingId, children: &mut BTreeMap<&'a ReferenceBindingId, ChildRows<'a>>,
            nested: &mut NestedRoots<'a>, nested_owners: &mut BTreeSet<&'a ReferenceBindingId>,
        ) -> Option<Vec<(&'a ReferenceBindingId, ChildRows<'a>)>> {
            let mut result = Vec::new();
            let mut pending = vec![root];
            while let Some(owner) = pending.pop() {
                nested_owners.remove(owner);
                let owned = children.remove(owner)?;
                if let Some(descendants) = nested.remove(owner) {
                    for ((index, field), child) in descendants {
                        owned.get(field)?.get(index)?;
                        pending.push(child);
                    }
                }
                result.push((owner, owned));
            }
            Some(result)
        }

        #[derive(Default, Clone, PartialEq, Eq)]
        struct Live<'a> {
            owners: BTreeSet<Owner<'a>>,
            pending: BTreeSet<(CfgPointId, Option<&'a ScalarStructFieldId>)>,
            // Complementary live backing, with no usable source binding.
            selected_cleanup: BTreeSet<(CfgPointId, Option<&'a ScalarStructFieldId>)>,
            loans: BTreeMap<Owner<'a>, CfgPointId>,
            // A vacant lane remembers exactly which detached local owns the
            // allocation, if it is still local. Its surviving slot isn't live.
            vacant: BTreeMap<Owner<'a>, Option<&'a ReferenceBindingId>>,
            // Exact roots presently held by live carrier lanes, not their
            // original declaration roots. Must agree at ordinary CFG joins.
            carried: BTreeMap<Owner<'a>, &'a ReferenceBindingId>,
            aliases: BTreeMap<&'a ReferenceBindingId, &'a ReferenceBindingId>,
            // An old detached array can remain independently owned after
            // its former carrier is filled by another array.
            standalone: BTreeMap<&'a ReferenceBindingId, &'a ScalarStructFieldId>,


            // No dynamic alias or implicit release is assumed for rows:
            // reaching paths must agree on exactly which children they own.
            children: BTreeMap<&'a ReferenceBindingId, ChildRows<'a>>,
            nested: NestedRoots<'a>,
            nested_owners: BTreeSet<&'a ReferenceBindingId>,
            indexed_loans: BTreeSet<CfgPointId>,
            root_retired: BTreeSet<&'a ReferenceBindingId>,
            maybe_root_retired: BTreeSet<&'a ReferenceBindingId>,
            transferred_result: bool,
        }
        let root_of = |aliases: &BTreeMap<&'b ReferenceBindingId, &'b ReferenceBindingId>, owner: &'b ReferenceBindingId| {
            aliases.get(owner).copied().unwrap_or_else(|| self.indexed_root(owner))
        };
        #[derive(Clone, Copy)]
        enum Vacancy<'a> {
            Unchanged,
            IndexedMove,
            Detached(&'a ReferenceBindingId),
            Transferred,
        }
        let mut moves = BTreeMap::<_, Vec<(Owner<'b>, Option<&'b ScalarStructFieldId>, Vacancy<'b>)>>::new();
        let mut selected_record_moves = BTreeMap::<CfgPointId, Vec<(Owner<'b>, CfgPointId, Option<Owner<'b>>, bool)>>::new();
        let mut expected_selected_cleanup = BTreeMap::<CfgPointId, BTreeSet<(CfgPointId, Option<&'b ScalarStructFieldId>)>>::new();
        if let Some(record) = returning_record.filter(|record| record.movements.first()
            .is_some_and(|movement| record.complementary_cleanup(movement.ordinal).is_some()))
        {
            expected_selected_cleanup.entry(release).or_default()
                .extend(record.fields.iter().map(|field| (record.output, Some(field))));
        }
        let mut selected_record_exits = BTreeMap::<CfgPointId, BTreeSet<(CfgPointId, Option<&'b ScalarStructFieldId>)>>::new();
        let mut retirements = BTreeMap::new();
        let mut indexed_replacements = BTreeMap::new();
        let mut conditional_children = BTreeMap::new();
        let mut branch_children = BTreeMap::new();
        let mut absent_join_points = BTreeMap::<CfgPointId, BTreeSet<IndexedChildKey>>::new();
        let mut detached_releases = BTreeMap::new();
        let mut vacant_releases = BTreeSet::new();
        let mut explicit_roots = BTreeSet::new();
        let mut conditional_root_releases = BTreeSet::new();
        for (&assignment, transition) in transitions.iter().flat_map(|(point, events)| events.iter().map(move |event| (point, event))) {
            let (from, key, transfer, detached) = match transition {
                T::Construction { .. } | T::Standard { .. } | T::RecordInput { .. } => continue,
                T::IndexedMove { source, transfer, .. } =>
                    ((*source, None), None, *transfer, Vacancy::IndexedMove),
                T::RootReplacement { receipt, .. } =>
                    ((&receipt.source, None), None, receipt.transfer, Vacancy::IndexedMove),
                T::FieldFromLiteral { owner, field, source, transfer, .. } => {
                    let carried = self.facts.indexed_carrier_roots.get(&((*owner).clone(), (*field).clone()));
                    if carried.is_some_and(|root| root != self.indexed_root(source)) { return None; }
                    ((*source, None), None, *transfer,
                        if carried.is_some() { Vacancy::IndexedMove } else { Vacancy::Unchanged })
                }
                T::FieldReplacement { owner, field, source, transfer, source_field: None, .. } => {
                    let carried = self.facts.indexed_carrier_roots.get(&((*owner).clone(), (*field).clone()));
                    let indexed = self.facts.indexed_carrier_installs.get(&assignment).is_some_and(|(lane, root)|
                        &lane.0 == *owner && &lane.1 == *field
                        && root.as_ref().is_none_or(|root| root == self.indexed_root(source)));
                    if carried.is_some() && !indexed { return None; }
                    ((*source, None), None, *transfer, if indexed { Vacancy::IndexedMove } else { Vacancy::Unchanged })
                }
                T::FieldReplacement { source, transfer, source_field: Some(field), .. } =>
                    ((*source, Some(*field)), None, *transfer, Vacancy::Transferred),
                T::WholeMove { source, field, transfer, .. } =>
                    ((*source, Some(*field)), Some(*field), *transfer, Vacancy::Unchanged),
                T::SelectRecord { owner, field, join, arms } => {
                    let retain = arms.iter().any(|arm| !arm.local);
                    if retain {
                        let (end, _) = self.ordinary_owner_exit(owner)?;
                        if !expected_selected_cleanup.entry(end).or_default().insert((*join, Some(*field))) { return None; }
                    }
                    for (i, arm) in arms.iter().enumerate() {
                        let complement = (!arms[1 - i].local).then_some((arms[1 - i].owner, Some(*field)));
                        selected_record_moves.entry(arm.moved).or_default()
                            .push(((arm.owner, Some(*field)), *join, complement, retain));
                        selected_record_exits.entry(arm.end).or_default().insert((*join, Some(*field)));
                    }
                    continue;
                }
                T::DetachField { owner, source, field, transfer, .. } =>
                    ((*source, Some(*field)), Some(*field), *transfer, Vacancy::Detached(owner)),
            };
            let row = moves.entry(transfer).or_default();
            if row.iter().any(|(prior, _, _)| *prior == from) { return None; }
            row.push((from, key, detached));
        }
        for receipt in self.facts.indexed_owner_installs.values() {
            if moves.insert(receipt.transfer, vec![((&receipt.child, None), None,
                if receipt.populated_child { Vacancy::IndexedMove } else { Vacancy::Unchanged })]).is_some() {
                return None;
            }
        }
        let field_borrows = || borrows.values().filter(|loan| loan.indexed.is_none());
        let loan_starts: HashMap<_, _> = field_borrows().map(|loan| (loan.issuance, loan)).collect();
        if loan_starts.len() != field_borrows().count() { return None; }
        let mut loan_uses = HashMap::new();
        let mut loan_regions = HashMap::new();
        for loan in field_borrows() {
            let mut needed = BTreeSet::new();
            let mut work = loan.result_reads.clone();
            work.push(loan.invocation);
            for &point in &work {
                if loan_uses.insert(point, loan).is_some() { return None; }
            }
            while let Some(point) = work.pop() {
                if point < loan.issuance { return None; }
                if !needed.insert(point) || point == loan.issuance { continue; }
                let incoming = self.predecessors.get(point.0)?;
                if incoming.is_empty() || incoming.iter().any(|edge| *edge >= point) { return None; }
                work.extend(incoming);
            }
            if !needed.contains(&loan.issuance) { return None; }
            loan_regions.insert(loan.issuance, needed);
        }
        let mut record_results = BTreeMap::new();
        let mut formal_record_moves = BTreeMap::new();
        for receipt in self.record_inputs.values() {
            if record_results.insert(receipt.caller, receipt).is_some() { return None; }
            if let RecordInputOrigin::Formal(formal) = &receipt.origin {
                if formal_record_moves.insert(formal.moved, (formal, &receipt.fields)).is_some() { return None; }
            }
        }
        let mut entries = vec![None; self.cfg.points.len()];
        *entries.first_mut()? = Some(Live::default());
        for point in &self.cfg.points {
            let mut live = entries.get_mut(point.id.0)?.take()?;
            if let Some(&(formal, fields)) = formal_record_moves.get(&point.id) {
                if !live.loans.is_empty() || !live.indexed_loans.is_empty() || !live.pending.is_empty() {
                    return None;
                }
                for field in fields.keys() {
                    let lane = (&formal.source, Some(field));
                    if live.carried.contains_key(&lane) || live.vacant.contains_key(&lane)
                        || !live.owners.remove(&lane) || !live.pending.insert((formal.moved, Some(field)))
                    { return None; }
                }
            }
            if let Some(receipt) = record_results.get(&point.id) {
                for field in receipt.fields.keys() {
                    if let RecordInputOrigin::Formal(formal) = &receipt.origin {
                        if !live.pending.remove(&(formal.moved, Some(field))) { return None; }
                    }
                    if !live.pending.insert((receipt.caller, Some(field))) { return None; }
                }
            }
            if let Some(&owner) = local_accesses.get(&point.id) {
                let lane = (owner, None);
                if !live.owners.contains(&lane) || live.loans.contains_key(&lane)
                    || live.indexed_loans.iter().any(|issue| {
                        let loan = &indexed_loans.borrows[&indexed_loans.issuances[issue]];
                        loan.owner == *owner
                    })
                { return None; }
            }
            if let Some(result) = tree_output.filter(|result| result.output == point.id) {
                let owner = &result.owner;
                let root = root_of(&live.aliases, owner);
                if !live.loans.is_empty() || !live.indexed_loans.is_empty() || !live.pending.is_empty()
                    || live.transferred_result || !live.owners.remove(&(owner, None))
                    || live.nested_owners.contains(root)
                { return None; }
                let mut elements = BTreeMap::new();
                for site in self.facts.indexed_owner_installs.values() {
                    if elements.insert(&site.child_field, &site.element).is_some_and(|prior| prior != &site.element) {
                        return None;
                    }
                }
                let element_for = |field: &ScalarStructFieldId| elements.get(field).map(|element| (*element).clone());
                let shape = super::projected_tree::exact_shape(
                    root, &result.element, &live.children, &live.nested, &self.facts.formals, element_for,
                )?;
                if carrier_flow.returned_tree.replace(shape).is_some() { return None; }
                drain(root, &mut live.children, &mut live.nested, &mut live.nested_owners)?;
                live.aliases.remove(owner);
                live.transferred_result = true;
            }
            if self.facts.indexed_result_nulls.get(&point.id).is_some_and(|null|
                checked_indexed_alternatives.is_some_and(|choice| choice.nulls.contains(&null.0)))
            {
                if !live.loans.is_empty() || !live.pending.is_empty() || !live.indexed_loans.is_empty() || live.transferred_result {
                    return None;
                }
                // An authored null transfers no allocation. All backed
                // children remain owned by the producer on this path.
                live.transferred_result = true;
            }
            if let Some(indexed) = checked_indexed_alternatives.and_then(|choice| choice.arms.get(&point.id)) {
                let backing = &indexed.backing;
                let root = root_of(&live.aliases, &backing.owner);
                if !live.loans.is_empty() || !live.pending.is_empty() || live.transferred_result
                    || !live.indexed_loans.is_empty() || !live.owners.contains(&(&backing.owner, None))
                { return None; }
                let mut parent = root;
                for step in &backing.prefix {
                    if live.children.get(parent)?.get(&step.field)?.get(&step.row) != Some(&IndexedChildPresence::Live) {
                        return None;
                    }
                    parent = *live.nested.get(parent)?.get(&(&step.row, &step.field))?;
                }
                if live.nested.get(parent).is_some_and(|children| children.contains_key(&(&backing.row, &backing.field))) {
                    return None;
                }
                let state = live.children.get_mut(parent)?.get_mut(&backing.field)?.get_mut(&backing.row)?;
                if *state != IndexedChildPresence::Live { return None; }
                *state = IndexedChildPresence::Released;
                conditional_children.insert((parent.clone(), backing.row.clone(), backing.field.clone()), IndexedChildPresence::Conditional);
                live.transferred_result = true;
            }
            if let Some((record, movement)) = returning_record.and_then(|record|
                Some((record, record.movements.iter().find(|movement| movement.moved == point.id)?)))
            {
                if !live.loans.is_empty() || !live.pending.is_empty() || live.transferred_result
                    || !live.indexed_loans.is_empty()
                { return None; }
                for field in &record.fields {
                    let key = (&movement.owner, Some(field));
                    if live.carried.contains_key(&key) || live.vacant.contains_key(&key)
                        || !live.owners.remove(&key)
                    { return None; }
                    if (record.movements.len() == 1 || movement.formal_call.is_some())
                        && !live.pending.insert((movement.moved, Some(field)))
                    { return None; }
                    if let Some((complement, _)) = record.complementary_cleanup(movement.ordinal) {
                        if let Some(owner) = complement {
                            let lane = (owner, Some(field));
                            if live.carried.contains_key(&lane) || live.vacant.contains_key(&lane)
                                || !live.owners.remove(&lane)
                            { return None; }
                        }
                        if !live.selected_cleanup.insert((record.output, Some(field))) { return None; }
                    }
                }
                // Conditional arms already carry the selected result through
                // their join. A direct move instead has an exact output edge.
                if record.movements.len() != 1 && movement.formal_call.is_none() {
                    live.transferred_result = true;
                }
            }
            if let Some(record) = returning_record {
                for movement in record.movements.iter().filter(|m| m.formal_call.is_some()) {
                    if movement.formal_call == Some(point.id) {
                        // Successful transport changes the pending key, not
                        // the number of obligations or their typed lanes.
                        let (source, moved, _) = self.exact_direct_formal_argument(point.id)?;
                        if source != &movement.owner || moved != movement.moved
                            || point.successors.as_slice() != [movement.scope_exit.unwrap_or(record.output)]
                            || live.transferred_result || live.pending.len() != record.fields.len()
                        { return None; }
                        for field in &record.fields {
                            if !live.pending.remove(&(movement.moved, Some(field)))
                                || !live.pending.insert((point.id, Some(field)))
                            { return None; }
                        }
                    }
                    if movement.scope_exit == Some(point.id) {
                        let custody = movement.formal_call?;
                        if live.transferred_result || live.pending.len() != record.fields.len() { return None; }
                        for field in &record.fields {
                            if !live.pending.remove(&(custody, Some(field))) { return None; }
                        }
                        live.transferred_result = true;
                    }
                }
                if let [movement] = record.movements.as_slice() {
                    if record.output == point.id {
                        let value = movement.formal_call.unwrap_or(movement.read);
                        let custody = movement.formal_call.unwrap_or(movement.moved);
                        self.exact_unchecked_root_output(record.output, value)?;
                        if live.transferred_result || live.pending.len() != record.fields.len() {
                            return None;
                        }
                        for field in &record.fields {
                            if !live.pending.remove(&(custody, Some(field))) { return None; }
                        }
                        live.transferred_result = true;
                    }
                }
            }
            if let Some(result) = returning.filter(|result| result.moved == point.id) {
                // The existing result descriptor transfers one allocation.
                // Independently owned indexed trees remain in this frame; a
                // tree attached to the result needs its own return inventory.
                let root = root_of(&live.aliases, &result.owner);
                if !live.loans.is_empty() || !live.pending.is_empty() || live.transferred_result
                    || !live.indexed_loans.is_empty()
                { return None; }
                let lane = (&result.source, Some(&result.field));
                if let Some(indexed) = &result.indexed {
                    let backing = &indexed.backing;
                    if !live.owners.contains(&(&result.owner, None)) { return None; }
                    let mut parent = root;
                    for step in &backing.prefix {
                        if live.children.get(parent)?.get(&step.field)?.get(&step.row) != Some(&IndexedChildPresence::Live) {
                            return None;
                        }
                        parent = *live.nested.get(parent)?.get(&(&step.row, &step.field))?;
                    }
                    if live.nested.get(parent).is_some_and(|children| children.contains_key(&(&backing.row, &backing.field)))
                        || live.children.get_mut(parent)?.get_mut(&backing.field)?.remove(&backing.row) != Some(IndexedChildPresence::Live)
                    { return None; }
                } else if live.children.contains_key(root) || live.nested_owners.contains(root) {
                    return None;
                } else if result.checked_reference && result.owner == result.source {
                    if live.carried.contains_key(&lane) || !live.owners.remove(&lane) { return None; }
                } else if !live.owners.remove(&(&result.owner, None))
                    || live.vacant.remove(&lane) != Some(Some(&result.owner))
                { return None; }
                live.transferred_result = true;
            }
            if let Some(selected) = selected_record_moves.get(&point.id) {
                for &(source, join, complement, retain) in selected {
                    if live.loans.contains_key(&source) || live.carried.contains_key(&source)
                        || live.vacant.contains_key(&source) || !live.owners.remove(&source)
                        || !live.pending.insert((join, source.1))
                    { return None; }
                    if let Some(other) = complement {
                        if live.loans.contains_key(&other) || live.carried.contains_key(&other)
                            || live.vacant.contains_key(&other) || !live.owners.remove(&other)
                        { return None; }
                    }
                    if retain && !live.selected_cleanup.insert((join, source.1)) { return None; }
                }
            }
            if let Some(moved) = moves.get(&point.id) {
                for &(source, key, detached) in moved {
                    let carrier_root = live.carried.get(&source).copied();
                    let root = carrier_root.unwrap_or_else(|| root_of(&live.aliases, source.0));
                    let indexed_transfer = carrier_root.is_some() || matches!(detached, Vacancy::IndexedMove);
                    if live.loans.contains_key(&source)
                        || (live.children.contains_key(root) && !indexed_transfer)
                        || (indexed_transfer && live.indexed_loans.iter().any(|issue|
                            root_of(&live.aliases, &indexed_loans.borrows[&indexed_loans.issuances[issue]].owner) == root))
                        || !live.owners.remove(&source) || !live.pending.insert((point.id, key))
                        || match detached {
                            Vacancy::Unchanged | Vacancy::IndexedMove => false,
                            Vacancy::Detached(owner) => live.vacant.insert(source, Some(owner)).is_some(),
                            Vacancy::Transferred => live.vacant.insert(source, None).is_some(),
                        }
                    { return None; }
                }
            }
            for transition in transitions.get(&point.id).into_iter().flatten() {
                match transition {
                    T::Construction { owner, .. } | T::Standard { owner, .. } =>
                        if !live.owners.insert((owner, None)) { return None; },
                    T::IndexedMove { owner, source, transfer, .. } => {
                        if !live.pending.remove(&(*transfer, None)) || !live.owners.insert((owner, None)) {
                            return None;
                        }
                        if let Some(root) = live.aliases.remove(source) {
                            if live.aliases.insert(owner, root).is_some()
                                || carrier_flow.aliases.insert((*owner).clone(), root.clone()).is_some() { return None; }
                        }
                        if let Some(field) = live.standalone.remove(source) {
                            if live.standalone.insert(owner, field).is_some() { return None; }
                        }
                        // A vacant carrier is not a second owner. Its
                        // cleanup obligation follows the one actual local
                        // owner after another complete array move.
                        for detached in live.vacant.values_mut() {
                            if *detached == Some(*source) { *detached = Some(*owner); }
                        }
                    }
                    T::RootReplacement { receipt, .. } => {
                        let owner = &receipt.destination;
                        let source = &receipt.source;
                        if !live.pending.remove(&(receipt.transfer, None))
                            || !live.owners.contains(&(owner, None))
                            || live.loans.contains_key(&(owner, None))
                            || live.aliases.contains_key(owner) || live.aliases.contains_key(source)
                            || self.indexed_root(owner) != owner || self.indexed_root(source) != source
                            || live.indexed_loans.iter().any(|issue|
                                root_of(&live.aliases, &indexed_loans.borrows[&indexed_loans.issuances[issue]].owner) == owner)
                        { return None; }
                        let mut retired = BTreeMap::new();
                        if live.children.contains_key(owner) {
                            let mut prior = drain(owner, &mut live.children, &mut live.nested, &mut live.nested_owners)?.into_iter();
                            let (_, old_children) = prior.next()?;
                            if prior.any(|(_, rows)| rows.values().any(|items|
                                items.values().any(|presence| *presence != IndexedChildPresence::Live)))
                            { return None; }
                            for (field, rows) in old_children {
                                for (row, presence) in rows { retired.insert((row.clone(), field.clone()), presence); }
                            }
                        } else if live.nested.contains_key(owner) || live.nested_owners.contains(owner) {
                            return None;
                        }
                        let incoming = live.children.remove(source)?;
                        // The lexical destination keeps its lookup key. The
                        // incoming child obligations belong to the new backing.
                        if live.children.insert(owner, incoming).is_some()
                            || carrier_flow.replacement.insert(point.id, (owner.clone(), retired)).is_some()
                        { return None; }
                        if let Some(children) = live.nested.remove(source) {
                            if live.nested.insert(owner, children).is_some() { return None; }
                        }
                    }
                    T::RecordInput { owner, field, incoming, .. } => {
                        if !live.pending.remove(&(*incoming, Some(*field)))
                            || !live.owners.insert((owner, Some(field)))
                        { return None; }
                    }
                    T::FieldFromLiteral { owner, field, source, transfer, .. } => {
                        if !live.pending.remove(&(*transfer, None)) || !live.owners.insert((owner, Some(field))) {
                            return None;
                        }
                        if self.facts.indexed_carrier_roots.contains_key(&((*owner).clone(), (*field).clone())) {
                            let root = live.aliases.remove(source).unwrap_or_else(|| self.indexed_root(source));
                            live.standalone.remove(source);
                            if live.carried.insert((owner, Some(field)), root).is_some() { return None; }
                        }
                    }
                    T::WholeMove { owner, source, field, transfer, .. } => {
                        if !live.pending.remove(&(*transfer, Some(*field))) || !live.owners.insert((owner, Some(field))) {
                            return None;
                        }
                        if let Some(root) = live.carried.remove(&(*source, Some(*field))) {
                            if live.carried.insert((owner, Some(field)), root).is_some() { return None; }
                        }
                    }
                    T::SelectRecord { owner, field, join, .. } => {
                        if !live.pending.remove(&(*join, Some(*field))) || !live.owners.insert((owner, Some(field))) {
                            return None;
                        }
                    }
                    T::DetachField { owner, field, source, transfer, .. } => {
                        if !live.pending.remove(&(*transfer, Some(field))) || !live.owners.insert((owner, None)) {
                            return None;
                        }
                        if let Some(root) = live.carried.remove(&(*source, Some(*field))) {
                            if !self.facts.indexed_detached_roots.contains_key(owner)
                                || live.aliases.insert(owner, root).is_some()
                                || carrier_flow.aliases.insert((*owner).clone(), root.clone()).is_some()
                            { return None; }
                        }
                    }
                    T::FieldReplacement { owner, field, source, source_field, transfer, .. } => {
                        let lane = (*owner, Some(*field));
                        if live.loans.contains_key(&lane) || !live.pending.remove(&(*transfer, None)) { return None; }
                        let retire = live.owners.contains(&lane);
                        if let Some((checked_lane, nominal)) = self.facts.indexed_carrier_installs.get(&point.id) {
                            if &checked_lane.0 != *owner || &checked_lane.1 != *field { return None; }
                            let incoming = if let Some(from_field) = source_field {
                                let from = (*source, Some(*from_field));
                                if from == lane || live.vacant.get(&from) != Some(&None) { return None; }
                                let actual = live.carried.remove(&from);
                                if actual.is_some() != nominal.is_some() { return None; }
                                actual
                            } else {
                                if nominal.as_ref().is_some_and(|root| root != self.indexed_root(source)) { return None; }
                                let alias = live.aliases.remove(source);
                                if nominal.is_none() && (alias.is_some() || live.children.contains_key(self.indexed_root(source))) {
                                    return None;
                                }
                                live.standalone.remove(source);
                                alias.or(nominal.as_ref())
                            };
                            if retire {
                                if let Some(old) = live.carried.remove(&lane) {
                                    if Some(old) == incoming || live.indexed_loans.iter().any(|issue|
                                        root_of(&live.aliases, &indexed_loans.borrows[&indexed_loans.issuances[issue]].owner) == old)
                                    { return None; }
                                    let mut prior = drain(old, &mut live.children, &mut live.nested, &mut live.nested_owners)?.into_iter();
                                    let (_, old_children) = prior.next()?;
                                    // Nested child drops at this early statement only use
                                    // receipts proven present throughout this subtree.
                                    if prior.any(|(_, rows)| rows.values().any(|items|
                                        items.values().any(|presence| *presence != IndexedChildPresence::Live)))
                                    { return None; }
                                    let mut inventory = BTreeMap::new();
                                    for (field, rows) in old_children {
                                        for (row, presence) in rows { inventory.insert((row.clone(), field.clone()), presence); }
                                    }
                                    if carrier_flow.replacement.insert(point.id, (old.clone(), inventory)).is_some() { return None; }
                                }
                            } else {
                                let previous = live.vacant.get(&lane).copied().flatten()?;
                                if source_field.is_some() || previous != *source {
                                    if !live.owners.contains(&(previous, None))
                                        || Some(root_of(&live.aliases, previous)) == incoming
                                        || live.standalone.insert(previous, field).is_some()
                                    { return None; }
                                }
                            }
                            if let Some(root) = incoming {
                                if live.carried.insert(lane, root).is_some() { return None; }
                            }
                        } else if live.carried.contains_key(&lane)
                            || source_field.is_some_and(|field| live.carried.contains_key(&(*source, Some(field))))
                        {
                            return None;
                        }
                        if !retire && (live.vacant.remove(&lane).is_none() || !live.owners.insert(lane)) {
                            return None;
                        }
                        retirements.insert(point.id, retire);
                    }
                }
            }
            if let Some(&call) = root_releases.0.get(&point.id) {
                let release = root_releases.1.get_mut(&call)?;
                let owner = indexed_plain_releases.get_key_value(&release.owner)?.0;
                let root = root_of(&live.aliases, owner);
                if !live.pending.is_empty() || !live.owners.remove(&(owner, None))
                    || !live.root_retired.insert(owner) || live.loans.contains_key(&(owner, None))
                    || live.indexed_loans.iter().any(|issue|
                        root_of(&live.aliases, &indexed_loans.borrows[&indexed_loans.issuances[issue]].owner) == root)
                { return None; }
                // Keep the pair inventory until the scope or the
                // complementary predecessor is sealed. Absence of the
                // live root lane forbids every child use here.
                release.children = release_inventory(root, &live.children, &live.nested)?;
            }
            if let Some(&call) = indexed_releases.0.get(&point.id) {
                let release = indexed_releases.1.get(&call)?;
                let mut root = root_of(&live.aliases, &release.owner);
                for step in &release.prefix {
                    if live.children.get(root)?.get(&step.field)?.get(&step.row) != Some(&IndexedChildPresence::Live) {
                        return None;
                    }
                    root = *live.nested.get(root)?.get(&(&step.row, &step.field))?;
                }
                let released = release.projection();
                let presence = live.children.get(root)?.get(&release.field)?.get(&release.row)?;
                if !live.pending.is_empty() || !live.owners.contains(&(&release.owner, None))
                    || live.indexed_loans.iter().any(|issue| {
                        let active = &indexed_loans.borrows[&indexed_loans.issuances[issue]];
                        active.overlaps(&released)
                    })
                    || *presence != IndexedChildPresence::Live
                { return None; }
                let key = (&release.row, &release.field);
                if let Some(subtree) = live.nested.get(root).and_then(|nested| nested.get(&key)).copied() {
                    // Keep the authored inventory available on alternate
                    // predecessors. Presence, not the sidecar's existence,
                    // says whether this path still owns a child.
                    let receipts = release_inventory(subtree, &live.children, &live.nested)?;
                    if carrier_flow.explicit_indexed_descendants.insert(call, receipts).is_some() { return None; }
                }
                *live.children.get_mut(root)?.get_mut(&release.field)?.get_mut(&release.row)? = IndexedChildPresence::Released;
            }
            if let Some(&address) = indexed_loans.issuances.get(&point.id) {
                let loan = indexed_loans.borrows.get(&address)?;
                let mut parent = root_of(&live.aliases, &loan.owner);
                for step in &loan.prefix {
                    if live.children.get(parent)?.get(&step.field)?.get(&step.row) != Some(&IndexedChildPresence::Live) {
                        return None;
                    }
                    parent = *live.nested.get(parent)?.get(&(&step.row, &step.field))?;
                }
                if !live.owners.contains(&(&loan.owner, None))
                    || live.children.get(parent).and_then(|children| children.get(&loan.field))
                        .and_then(|rows| rows.get(&loan.row)) != Some(&IndexedChildPresence::Live)
                    || live.indexed_loans.iter().any(|issue| {
                        let active = &indexed_loans.borrows[&indexed_loans.issuances[issue]];
                        active.overlaps(loan)
                            && (active.mode == crate::scalar::ScalarReferenceMutability::Mutable
                                || loan.mode == crate::scalar::ScalarReferenceMutability::Mutable)
                    })
                    || !live.indexed_loans.insert(point.id)
                { return None; }
            }
            if indexed_loans.uses.get(&point.id).is_some_and(|issue| !live.indexed_loans.contains(issue)) {
                return None;
            }
            if let Some(receipt) = self.facts.indexed_owner_installs.get(&point.id) {
                let lane = (&receipt.owner, None);
                if !live.owners.contains(&lane) || live.loans.contains_key(&lane)
                    || live.indexed_loans.iter().any(|issue| {
                        let loan = &indexed_loans.borrows[&indexed_loans.issuances[issue]];
                        loan.touches_child(&receipt.owner, &receipt.index, &receipt.child_field)
                    })
                    || !live.pending.remove(&(receipt.transfer, None))
                { return None; }
                let owner = root_of(&live.aliases, &receipt.owner);
                let child = root_of(&live.aliases, &receipt.child);
                if receipt.populated_child {
                    if child == owner || !live.children.contains_key(child)
                        || !live.nested_owners.insert(child)
                        || live.vacant.values().any(|alias| *alias == Some(&receipt.child))
                    { return None; }
                    if carrier_flow.nested_installs.insert(point.id, child.clone()).is_some() { return None; }
                }
                let rows = live.children.entry(owner).or_default().entry(&receipt.child_field).or_default();
                // A second name can select the same physical row. Only
                // distinct literal indexes guarantee disjointness today;
                // repeated uses of the same stable value are one owner.
                // The history retained for a join isn't ownership. A
                // definitely retired selection cannot alias a live install.
                let has_conflict = match &receipt.index {
                    IndexedOwnerRow::Stable(_) => rows.iter().any(|(&row, &presence)|
                        row != &receipt.index && presence != IndexedChildPresence::Released),
                    IndexedOwnerRow::Literal(_) => rows.iter().rev()
                        .take_while(|(&row, _)| matches!(row, IndexedOwnerRow::Stable(_)))
                        .any(|(_, &presence)| presence != IndexedChildPresence::Released),
                };
                if has_conflict { return None; }
                if point.scope != crate::scalar::ReferenceScopeId(0) && scoped_inventory.get(owner) != Some(&point.scope) {
                    // Only stores that cross the owning scope's join need
                    // a selected pair slot. Locally retired trees can use
                    // the exact dominating allocation directly.
                    // Each reaching branch must carry this exact key.
                    // LLVM stores into one slot even when no prior install
                    // dominates both branches.
                    branch_children.insert((root_of(&live.aliases, &receipt.owner).clone(), receipt.index.clone(), receipt.child_field.clone()),
                        IndexedChildPresence::Live);
                }
                let previous = rows.insert(&receipt.index, IndexedChildPresence::Live)
                    .unwrap_or(IndexedChildPresence::Released);
                indexed_replacements.insert(point.id, previous);
                let key = (&receipt.index, &receipt.child_field);
                let old = live.nested.get_mut(owner).and_then(|nested| nested.remove(&key));
                if let Some(old) = old {
                    if drain(old, &mut live.children, &mut live.nested, &mut live.nested_owners)?.into_iter()
                            .any(|(_, rows)| rows.values().any(|items| items.values().any(|p| *p != IndexedChildPresence::Live)))
                    { return None; }
                    if live.nested.get(owner).is_some_and(|nested| nested.is_empty()) { live.nested.remove(owner); }
                }
                if receipt.populated_child && live.nested.entry(owner).or_default().insert(key, child).is_some() { return None; }
            }
            if let Some(access) = self.facts.projected_array_accesses.get(&point.id) {
                let owner = (&access.owner, access.detached_from.is_none().then_some(&access.field));
                if live.loans.contains_key(&owner) || !live.owners.contains(&owner)
                    || (access.store_rhs.is_some() && live.children.contains_key(owner.0))
                { return None; }
            }
            if let Some(borrow) = loan_starts.get(&point.id) {
                let owner = (&borrow.owner, Some(&borrow.field));
                if !live.pending.is_empty() || !live.owners.contains(&owner)
                    || live.loans.insert(owner, borrow.issuance).is_some()
                { return None; }
            }
            if let Some(borrow) = loan_uses.get(&point.id) {
                if live.loans.get(&(&borrow.owner, Some(&borrow.field))) != Some(&borrow.issuance) { return None; }
            }
            if matches!(point.kind, K::ScopeExit) {
                let leaving = self.facts.scope_exit_bindings.as_ref()?.get(&point.id);
                let selected = selected_record_exits.get(&point.id);
                if live.pending.iter().any(|pending| !selected.is_some_and(|lanes| lanes.contains(pending)))
                    || leaving.is_some_and(|leaving| live.loans.keys().any(|(owner, _)| leaving.contains(owner)))
                { return None; }
                let mut retirement = |owner: &ReferenceBindingId, rows: ChildRows<'b>| {
                    for (field, indexes) in rows {
                        for (index, presence) in indexes {
                            let key = (owner.clone(), index.clone(), field.clone());
                            for table in [&mut conditional_children, &mut branch_children] {
                                if let Some(terminal) = table.get_mut(&key) {
                                    *terminal = presence;
                                }
                            }
                        }
                    }
                };
                if let Some(owners) = indexed_branch_exits.get(&point.id) {
                    let leaving = leaving?;
                    for &owner in owners {
                        let root = root_of(&live.aliases, owner);
                        if !leaving.contains(owner) || !live.owners.remove(&(owner, None))
                            || live.indexed_loans.iter().any(|issue| {
                                let loan = &indexed_loans.borrows[&indexed_loans.issuances[issue]];
                                root_of(&live.aliases, &loan.owner) == root
                            })
                        { return None; }
                        for (root, rows) in drain(root, &mut live.children, &mut live.nested, &mut live.nested_owners)? {
                            retirement(root, rows);
                        }
                        live.aliases.remove(owner);
                    }
                }
                if let Some(cleanup) = expected_selected_cleanup.get(&point.id) {
                    for owned in cleanup {
                        if !live.selected_cleanup.remove(owned) { return None; }
                    }
                }
                if point.id == release {
                    if (returning.is_some() || returning_record.is_some() || checked_indexed_alternatives.is_some()) && !live.transferred_result { return None; }
                    if !live.loans.is_empty() || !live.indexed_loans.is_empty()
                        || !live.selected_cleanup.is_empty()
                    { return None; }
                    let leaving = leaving?;
                    for (owner, former) in std::mem::take(&mut live.standalone) {
                        if !leaving.contains(owner) || !live.owners.remove(&(owner, None)) {
                            return None;
                        }
                        let root = live.aliases.remove(owner)?;
                        for (root, rows) in drain(root, &mut live.children, &mut live.nested, &mut live.nested_owners)? { retirement(root, rows); }
                        if carrier_flow.standalone.insert(owner.clone(), former.clone()).is_some() {
                            return None;
                        }
                    }
                    for owner in indexed_plain_releases.keys() {
                        if branch_roots.contains(owner) { continue; }
                        if tree_output.is_some_and(|result| &result.owner == owner) { continue; }
                        if !leaving.contains(owner) { return None; }
                        let root = root_of(&live.aliases, owner);
                        if live.root_retired.remove(owner) {
                            explicit_roots.insert(owner.clone());
                            for (root, rows) in drain(root, &mut live.children, &mut live.nested, &mut live.nested_owners)? {
                                retirement(root, rows);
                            }
                            continue;
                        }
                        if !live.owners.remove(&(owner, None)) && !live.maybe_root_retired.remove(owner) { return None; }
                        for (root, rows) in drain(root, &mut live.children, &mut live.nested, &mut live.nested_owners)? { retirement(root, rows); }
                    }
                }
                let record_releases = if point.id == release { Some(releases) }
                    else { local_record_exits.get(&point.id).map(Vec::as_slice) };
                if let Some(record_releases) = record_releases {
                    let leaving = leaving?;
                    for (owner, field) in record_releases {
                        let lane = (owner, Some(field));
                        if !leaving.contains(owner) || live.loans.contains_key(&lane) { return None; }
                        if live.owners.remove(&lane) {
                            if let Some(root) = live.carried.remove(&lane) {
                                carrier_flow.terminal.insert((owner.clone(), field.clone()), root.clone());
                                for (root, rows) in drain(root, &mut live.children, &mut live.nested, &mut live.nested_owners)? { retirement(root, rows); }
                            }
                            continue;
                        }
                        let detached = live.vacant.remove(&lane)?;
                        if let Some(detached) = detached.filter(|owner| live.owners.remove(&(*owner, None))) {
                            if !leaving.contains(detached) { return None; }
                            let root = live.aliases.remove(detached).unwrap_or_else(|| self.indexed_root(detached));
                            if live.children.contains_key(root) {
                                for (root, rows) in drain(root, &mut live.children, &mut live.nested, &mut live.nested_owners)? { retirement(root, rows); }
                            }
                            detached_releases.insert((owner.clone(), field.clone()), detached.clone());
                        } else {
                            vacant_releases.insert((owner.clone(), field.clone()));
                        }
                    }
                }
                if self.facts.scope_exit_bindings.as_ref()?.get(&point.id)
                    .is_some_and(|leaving| live.owners.iter().any(|(owner, _)| leaving.contains(owner)))
                { return None; }
            }
            if point.successors.is_empty() && (!live.owners.is_empty() || !live.pending.is_empty() || !live.selected_cleanup.is_empty()
                || !live.vacant.is_empty() || !live.carried.is_empty() || !live.aliases.is_empty() || !live.standalone.is_empty() || !live.children.is_empty() || !live.nested.is_empty() || !live.nested_owners.is_empty() || !live.root_retired.is_empty()
                || !live.maybe_root_retired.is_empty()) {
                return None;
            }
            let mut transfer = Some(live);
            for (index, &successor) in point.successors.iter().enumerate() {
                if successor <= point.id { return None; }
                let entry = entries.get_mut(successor.0)?;
                let mut flow = if index + 1 == point.successors.len() { transfer.take()? }
                    else { transfer.as_ref()?.clone() };
                // Keep a returned loan only on successors that can reach
                // one of its precise typed uses. A sibling branch with no
                // such use can move or reborrow the owner independently.
                flow.loans.retain(|_, issuance| loan_regions[&*issuance].contains(&successor));
                flow.indexed_loans.retain(|issue| indexed_loans.region[issue].contains(&successor));
                match entry {
                    Some(existing) => {
                        if !existing.root_retired.is_empty() || !existing.maybe_root_retired.is_empty()
                            || !flow.root_retired.is_empty() || !flow.maybe_root_retired.is_empty()
                        {
                            let affected: BTreeSet<_> = existing.root_retired.iter().chain(&existing.maybe_root_retired)
                                .chain(&flow.root_retired).chain(&flow.maybe_root_retired).copied().collect();
                            let presence = |entry: &Live<'b>, owner: &'b ReferenceBindingId| {
                                if entry.owners.contains(&(owner, None)) { Some(IndexedChildPresence::Live) }
                                else if entry.root_retired.contains(owner) { Some(IndexedChildPresence::Released) }
                                else if entry.maybe_root_retired.contains(owner) { Some(IndexedChildPresence::Conditional) }
                                else { None }
                            };
                            for owner in affected {
                                let prior = presence(existing, owner)?;
                                let next = presence(&flow, owner)?;
                                if prior != next {
                                    for entry in [&mut *existing, &mut flow] {
                                        entry.owners.remove(&(owner, None));
                                        entry.root_retired.remove(owner);
                                        entry.maybe_root_retired.insert(owner);
                                    }
                                    conditional_root_releases.insert(self.indexed_root(owner).clone());
                                }
                            }
                        }
                        if existing.nested != flow.nested || existing.carried != flow.carried {
                            if !matches!(self.cfg.points.get(successor.0)?.kind, K::Join | K::ConditionalOutput { .. }) {
                                return None;
                            }
                            let carrier_lanes: BTreeSet<_> = existing.carried.keys()
                                .chain(flow.carried.keys()).copied().collect();
                            let mut direct_pairs = BTreeSet::new();
                            for lane in carrier_lanes {
                                if !existing.owners.contains(&lane) || !flow.owners.contains(&lane) {
                                    return None;
                                }
                                // Both sides own this exact field's backing.
                                // If one physical backing has no indexed
                                // descendants, its side of the subsequent
                                // row merge contributes absence, not a pair.
                                let (left, right) = match (existing.carried.get(&lane).copied(), flow.carried.get(&lane).copied()) {
                                    (Some(left), Some(right)) => (left, right),
                                    (Some(left), None) => {
                                        flow.carried.insert(lane, left);
                                        (left, left)
                                    }
                                    (None, Some(right)) => {
                                        existing.carried.insert(lane, right);
                                        (right, right)
                                    }
                                    (None, None) => return None,
                                };
                                if !direct_pairs.insert((left, right)) { return None; }
                            }
                            let roots = |branch: &Live<'b>| {
                                let carried: BTreeSet<_> = branch.carried.values().copied().collect();
                                branch.nested.keys().filter(|root| !branch.nested_owners.contains(*root)
                                    && !carried.contains(*root)).copied().collect::<BTreeSet<_>>()
                            };
                            let left_roots = roots(existing);
                            let right_roots = roots(&flow);
                            let owns_root = |branch: &Live<'b>, root| branch.owners.iter().any(
                                |&(owner, field)| field.is_none() && root_of(&branch.aliases, owner) == root);
                            // No indexed descendant is needed to keep the shared
                            // outer allocation live on the simpler incoming arm.
                            if left_roots.difference(&right_roots).any(|&root| !owns_root(&flow, root))
                                || right_roots.difference(&left_roots).any(|&root| !owns_root(existing, root))
                            { return None; }
                            let mut work: Vec<_> = left_roots.union(&right_roots).map(|&root| (root, root))
                                .chain(direct_pairs.iter().copied()).collect();
                            let mut replacements = BTreeMap::new();
                            let mut seen = BTreeSet::new();
                            while let Some((left, right)) = work.pop() {
                                if !seen.insert((left, right)) { return None; }
                                if left != right {
                                    if !(direct_pairs.contains(&(left, right))
                                        || (existing.nested_owners.contains(left) && flow.nested_owners.contains(right)))
                                        || replacements.insert(right, left).is_some()
                                    { return None; }
                                    // Both branches constructed real typed
                                    // inventories, but event counts need not
                                    // agree. The join below gives absent
                                    // indexed lanes their exact flags.
                                    existing.children.get(left)?;
                                    flow.children.get(right)?;
                                }
                                let prior = existing.nested.get(left);
                                let next = flow.nested.get(right);
                                let keys: BTreeSet<_> = prior.into_iter().flat_map(|map| map.keys())
                                    .chain(next.into_iter().flat_map(|map| map.keys())).copied().collect();
                                for (row, field) in keys {
                                    let a = prior.and_then(|edges| edges.get(&(row, field)));
                                    let b = next.and_then(|edges| edges.get(&(row, field)));
                                    match (a, b) {
                                        (Some(a), Some(b)) => {
                                            if a != b && !branch_children.contains_key(&(left.clone(), row.clone(), field.clone()))
                                                && !branch_children.contains_key(&(right.clone(), row.clone(), field.clone()))
                                            { return None; }
                                            work.push((*a, *b));
                                        }
                                        (Some(root), None) | (None, Some(root)) => {
                                            let left_present = a.is_some();
                                            let left_key = (left.clone(), row.clone(), field.clone());
                                            let right_key = (right.clone(), row.clone(), field.clone());
                                            if !branch_children.contains_key(if left_present { &left_key } else { &right_key }) {
                                                return None;
                                            }
                                            let other = if left_present { flow.children.get(right) }
                                                else { existing.children.get(left) };
                                            match other.and_then(|fields| fields.get(field)).and_then(|rows| rows.get(row)) {
                                                Some(IndexedChildPresence::Conditional) => return None,
                                                Some(IndexedChildPresence::Live) => {
                                                    if !branch_children.contains_key(if left_present { &right_key } else { &left_key })
                                                        || carrier_flow.optional_subtrees.entry(successor).or_default().insert(left_key, (*root).clone())
                                                            .is_some_and(|prior| prior != **root)
                                                    { return None; }
                                                }
                                                _ => {}
                                            }
                                        }
                                        (None, None) => return None,
                                    }
                                }
                            }
                            let normalize = |root| replacements.get(root).copied().unwrap_or(root);
                            for (alternate, primary) in &replacements {
                                if carrier_flow.subtree_choices.insert((*alternate).clone(), (*primary).clone())
                                    .is_some_and(|prior| prior != **primary) { return None; }
                                for (&field, rows) in flow.children.get(alternate)? {
                                    for &row in rows.keys() {
                                        let old = ((*alternate).clone(), row.clone(), field.clone());
                                        if let Some(&presence) = branch_children.get(&old) {
                                            branch_children.entry(((*primary).clone(), row.clone(), field.clone()))
                                                .or_insert(presence);
                                        }
                                    }
                                }
                            }
                            for root in flow.carried.values_mut() { *root = normalize(*root); }
                            let mut rewritten = BTreeMap::new();
                            for (owner, contents) in std::mem::take(&mut flow.children) {
                                if rewritten.insert(normalize(owner), contents).is_some() { return None; }
                            }
                            flow.children = rewritten;
                            let mut nested = NestedRoots::new();
                            for (owner, contents) in std::mem::take(&mut flow.nested) {
                                if nested.insert(normalize(owner), contents.into_iter()
                                    .map(|(key, root)| (key, normalize(root))).collect()).is_some()
                                { return None; }
                            }
                            // The unmatched edges carry potential inventories
                            // only. The ordinary row join below installs exact
                            // presence flags for them and for their absent
                            // descendants; it grants no late read authority.
                            for (owner, contents) in nested {
                                let branches = existing.nested.entry(owner).or_default();
                                for (key, root) in contents {
                                    if branches.insert(key, root).is_some_and(|prior| prior != root) { return None; }
                                }
                            }
                            flow.nested = existing.nested.clone();
                            for owner in std::mem::take(&mut flow.nested_owners) {
                                existing.nested_owners.insert(normalize(owner));
                            }
                            flow.nested_owners = existing.nested_owners.clone();
                        }
                        let incoming_children = std::mem::take(&mut flow.children);
                        let mut combined = std::mem::take(&mut existing.children);
                        if existing != &flow { return None; }
                        for (&owner, fields) in &mut combined {
                            for (&field, rows) in fields {
                                for (&row, prior) in rows {
                                    let incoming = incoming_children.get(owner)
                                        .and_then(|fields| fields.get(field)).and_then(|rows| rows.get(row)).copied();
                                    if incoming != Some(*prior) {
                                        let key = (owner.clone(), row.clone(), field.clone());
                                        if incoming.is_none() {
                                            if !branch_children.contains_key(&key) || !matches!(
                                                self.cfg.points.get(successor.0)?.kind,
                                                K::Join | K::ConditionalOutput { .. }) { return None; }
                                            absent_join_points.entry(successor).or_default().insert(key.clone());
                                        }
                                        *prior = prior.join(incoming.unwrap_or(IndexedChildPresence::Released));
                                        if *prior == IndexedChildPresence::Conditional {
                                            conditional_children.insert(key, *prior);
                                        }
                                    }
                                }
                            }
                        }
                        for (owner, fields) in incoming_children {
                            let current = combined.entry(owner).or_default();
                            for (field, rows) in fields {
                                let combined_rows = current.entry(field).or_default();
                                for (row, presence) in rows {
                                    if let std::collections::btree_map::Entry::Vacant(entry) = combined_rows.entry(row) {
                                        let key = (owner.clone(), row.clone(), field.clone());
                                        if !branch_children.contains_key(&key) || !matches!(
                                            self.cfg.points.get(successor.0)?.kind,
                                            K::Join | K::ConditionalOutput { .. }) { return None; }
                                        absent_join_points.entry(successor).or_default().insert(key.clone());
                                        let joined = presence.join(IndexedChildPresence::Released);
                                        if joined == IndexedChildPresence::Conditional {
                                            conditional_children.insert(key, joined);
                                        }
                                        entry.insert(joined);
                                    }
                                }
                            }
                        }
                        existing.children = combined;
                    }
                    None => *entry = Some(flow),
                }
            }
        }
        Some((retirements, indexed_replacements, detached_releases, vacant_releases, conditional_children, branch_children, absent_join_points, explicit_roots, conditional_root_releases))
    }

    // Keep joins as predecessor edges, not a merged count or a copied
    // set of all prior counts. Every explored path must reach a typed
    // construction; exact transfer events are emitted only once per point.
    fn closed_lineage<'b>(
        &'b self, mut pending: Vec<Probe<'b>>, neutral_effects: &BTreeSet<CfgPointId>,
        crossed_births: &mut BTreeSet<CfgPointId>, crossed_detaches: &mut BTreeSet<CfgPointId>,
    ) -> Option<BTreeMap<CfgPointId, Vec<ProjectedOwnerTransition<'b>>>> {
        let mut seen = BTreeSet::new();
        let mut transitions = BTreeMap::<_, Vec<_>>::new();
        let mut scheduled = BTreeMap::new();
        while let Some(probe) = pending.pop() {
            if !seen.insert(probe) { continue; }
            if let Probe::After(point, owner, fields) = probe {
                if neutral_effects.contains(&point) {
                    pending.push(Probe::Before(point, owner, fields));
                    continue;
                }
                if let [field] = fields {
                    if matches!(&self.cfg.points.get(point.0)?.kind, CfgPointKind::Move { place, .. }
                        if &place.binding == owner && matches!(place.projections.as_slice(),
                            [ReferencePlaceProjection::Field(crate::scalar::ScalarFieldReference::Resolved(actual))]
                                if actual == field))
                    {
                        crossed_detaches.insert(point);
                        pending.push(Probe::Before(point, owner, fields));
                        continue;
                    }
                }
                if matches!(self.cfg.points.get(point.0)?.kind,
                    CfgPointKind::Evaluate(ScalarExpression::GeneratedArray { .. }))
                {
                    // The displaced field remains live while another exact,
                    // non-escaping owner is constructed. No other effects are
                    // skipped, and each crossed birth must be in this plan.
                    let Step::Extent(pair) = self.step(Probe::Value(point, &[]))? else { return None; };
                    crossed_births.insert(pair.construction);
                    pending.push(Probe::Before(point, owner, fields));
                    continue;
                }
            }
            if let Probe::After(point, owner, []) = probe {
                if let Some(birth) = self.facts.standard_projected_births.get(&point).copied() {
                    if matches!(&self.cfg.points.get(point.0)?.kind, CfgPointKind::Bind { binding } if binding == owner) {
                        if birth.bind != point || !self.cfg.allocations.contains(owner)
                            || self.predecessors.get(point.0)?.as_slice() != [birth.placeholder]
                            || self.cfg.points.get(birth.placeholder.0)?.successors.as_slice() != [point]
                        { return None; }
                        let event = ProjectedOwnerTransition::Standard { owner, birth };
                        let at = transitions.entry(point).or_default();
                        if !at.contains(&event) { at.push(event); }
                        continue;
                    }
                }
            }
            if let Probe::After(point, owner, [field]) = probe {
                if let Some(receipt) = self.record_inputs.get(&point)
                    .filter(|receipt| &receipt.destination == owner)
                {
                    if !receipt.fields.contains_key(field) { return None; }
                    let event = ProjectedOwnerTransition::RecordInput {
                        owner, field, call: receipt.ordinal, incoming: receipt.caller,
                    };
                    let at = transitions.entry(point).or_default();
                    if !at.contains(&event) { at.push(event); }
                    continue;
                }
            }
            if let Probe::After(bind, owner, fields @ [field]) = probe {
                if let Some((structure, arms, join)) = self.initialized.get(&bind).copied().flatten()
                    .and_then(|join| self.local_record_choice(join, bind)
                        .map(|(structure, arms)| (structure, arms, join)))
                {
                    let [left, right] = arms;
                    if structure != &field.structure || left.owner == owner || right.owner == owner
                        || !matches!(&self.cfg.points.get(bind.0)?.kind, CfgPointKind::Bind { binding } if binding == owner)
                    { return None; }
                    let event = if left.owner == right.owner {
                        ProjectedOwnerTransition::WholeMove { owner, field, source: left.owner, transfer: join,
                            arm_moves: Some(arms.map(|arm| (arm.moved, arm.ordinal))) }
                    } else {
                        ProjectedOwnerTransition::SelectRecord { owner, field, join, arms }
                    };
                    let at = transitions.entry(bind).or_default();
                    if !at.contains(&event) { at.push(event); }
                    for arm in arms { pending.push(Probe::Before(arm.read, arm.owner, fields)); }
                    continue;
                }
            }
            match self.step(probe)? {
                Step::Extent(_) => {},
                Step::Depends(dependencies) => pending.extend(dependencies.iter()),
            }
            let Probe::After(point, owner, fields) = probe else { continue; };
            let Some(transition) = self.projected_transition(point, owner, fields)? else { continue; };
            // A replacement owns both the new value and the obligation to
            // retire the exact old field. No later read of the first backing
            // is needed to discover its origin.
            if let ProjectedOwnerTransition::FieldReplacement { rhs, .. }
                | ProjectedOwnerTransition::RootReplacement { rhs, .. } = transition {
                pending.push(Probe::Before(rhs, owner, fields));
            }
            let identity = match &transition {
                ProjectedOwnerTransition::WholeMove { field, .. }
                | ProjectedOwnerTransition::FieldFromLiteral { field, .. } => (point, Some(*field)),
                _ => (point, None),
            };
            match scheduled.entry(identity) {
                std::collections::btree_map::Entry::Occupied(existing) => {
                    if transitions.get(&point)?.get(*existing.get())? != &transition { return None; }
                }
                std::collections::btree_map::Entry::Vacant(entry) => {
                    let at = transitions.entry(point).or_default();
                    entry.insert(at.len());
                    at.push(transition);
                }
            }
        }
        Some(transitions)
    }

    fn projected_transition<'b>(
        &'b self, point: CfgPointId, owner: &'b ReferenceBindingId,
        fields: &'b [ScalarStructFieldId],
    ) -> Option<Option<ProjectedOwnerTransition<'b>>> {
        use CfgPointKind as K;
        use ProjectedOwnerTransition as Transition;
        let checked_source = |value: CfgPointId| {
            let K::Read { binding } = &self.cfg.points.get(value.0)?.kind else { return None; };
            Some((binding, point_of_exact_move(self.cfg, value)?))
        };
        let kind = &self.cfg.points.get(point.0)?.kind;
        match kind {
            K::Bind { binding } if binding == owner => {
                let value = self.initialized.get(&point).copied().flatten()?;
                match fields {
                    [] => {
                        if let Some(receipt) = self.facts.indexed_owner_moves.get(binding) {
                            if receipt.bind != point || receipt.value != value
                                || self.facts.evaluations.get(&receipt.rhs) != Some(&value)
                                || point_of_exact_move(self.cfg, value) != Some(receipt.moved)
                                || receipt.root != *self.indexed_root(&receipt.source)
                            { return None; }
                            return Some(Some(Transition::IndexedMove { owner: binding, source: &receipt.source,
                                element: &receipt.element, transfer: receipt.moved, rhs: receipt.rhs }));
                        }
                        if self.facts.generated_array_bindings.get(&point) == Some(&value) {
                            let Step::Extent(pair) = self.step(Probe::Value(value, fields))? else { return None; };
                            return Some(Some(Transition::Construction { owner: binding, pair }));
                        }
                        let K::ReadPlace { candidates, pointer_point: None, .. } = &self.cfg.points.get(value.0)?.kind
                            else { return None; };
                        let [place] = candidates.as_slice() else { return None; };
                        let [ReferencePlaceProjection::Field(crate::scalar::ScalarFieldReference::Resolved(field))] =
                            place.projections.as_slice() else { return None; };
                        let rhs = self.expression_at.get(&value).copied().flatten()?;
                        if !self.facts.detached_projected_arrays.get(binding).is_some_and(|(owner, source_field)|
                            owner == &place.binding && source_field == field)
                        { return None; }
                        Some(Some(Transition::DetachField { owner: binding, field,
                            source: &place.binding, transfer: point_of_exact_move(self.cfg, value)?, rhs }))
                    },
                    [field] => {
                        if let Some(inputs) = self.facts.projected_array_inputs.get(&value) {
                            let input = inputs.iter().find(|input| &input.field == field)?;
                            let (source, transfer) = checked_source(input.value)?;
                            (Some(transfer) == input.transfer).then_some(Some(Transition::FieldFromLiteral {
                                owner: binding, field, rhs: input.expression, source, transfer,
                            }))
                        } else {
                            let (source, transfer) = checked_source(value)?;
                            Some(Some(Transition::WholeMove { owner: binding, field, source, transfer, arm_moves: None }))
                        }
                    }
                    _ => None,
                }
            }
            K::Assign { target, rhs_point, .. } if &target.binding == owner => {
                if below(target, fields)?.is_none() { return Some(None); }
                if fields.is_empty() && target.projections.is_empty() {
                    let receipt = self.facts.indexed_root_replacements.get(&point)?;
                    let (destination, rhs) = self.installed.get(&point).copied().flatten()?;
                    if &receipt.destination != owner || destination != receipt.destination_place || rhs != *rhs_point
                        || self.facts.evaluations.get(&receipt.source_value) != Some(&rhs)
                        || point_of_exact_move(self.cfg, rhs) != Some(receipt.transfer)
                    { return None; }
                    return Some(Some(Transition::RootReplacement { receipt, rhs }));
                }
                let &[ReferencePlaceProjection::Field(super::super::ScalarFieldReference::Resolved(ref field))] =
                    target.projections.as_slice() else { return None; };
                let (source, source_field) = match &self.cfg.points.get(rhs_point.0)?.kind {
                    K::Read { binding } => (binding, None),
                    K::ReadPlace { candidates, pointer_point: None, .. } => {
                        let [source] = candidates.as_slice() else { return None; };
                        let [ReferencePlaceProjection::Field(crate::scalar::ScalarFieldReference::Resolved(actual))] =
                            source.projections.as_slice() else { return None; };
                        (&source.binding, Some(actual))
                    }
                    _ => return None,
                };
                let (destination, rhs) = self.installed.get(&point).copied().flatten()?;
                if rhs != *rhs_point { return None; }
                let source_occurrence = if source_field.is_some() {
                    Some(self.expression_at.get(rhs_point).copied().flatten()?)
                } else { None };
                Some(Some(Transition::FieldReplacement { owner: &target.binding, field,
                    destination, rhs, source, source_field, source_occurrence,
                    transfer: point_of_exact_move(self.cfg, *rhs_point)?,
                }))
            }
            _ => Some(None),
        }
    }

    #[cfg(test)]
    fn resolve<'b>(
        &'b self, probe: Probe<'b>, memo: &mut BTreeMap<Probe<'b>, Option<PreparedExtent>>,
    ) -> Option<PreparedExtent> {
        enum Work<'a> { Expand(Probe<'a>), Finish(Probe<'a>, Dependencies<'a>) }
        let mut pending = vec![Work::Expand(probe)];
        while let Some(work) = pending.pop() {
            match work {
                Work::Expand(state) if !memo.contains_key(&state) => match self.step(state) {
                    Some(Step::Extent(extent)) => { memo.insert(state, Some(extent)); }
                    Some(Step::Depends(deps)) => {
                        pending.push(Work::Finish(state, deps));
                        for next in deps.iter() {
                            if !memo.contains_key(&next) { pending.push(Work::Expand(next)); }
                        }
                    }
                    None => { memo.insert(state, None); }
                },
                Work::Expand(_) => {}
                Work::Finish(state, deps) => {
                    let mut resolved = deps.iter().map(|next| memo.get(&next).copied().flatten());
                    let common = resolved.next().flatten().filter(|first|
                        resolved.all(|extent| extent == Some(*first)));
                    memo.insert(state, common);
                }
            }
        }
        memo.get(&probe).copied().flatten()
    }

    fn step<'b>(&'b self, probe: Probe<'b>) -> Option<Step<'b>> {
        use CfgPointKind as K;
        let one = |next| Some(Step::Depends(Dependencies::One(next)));
        match probe {
            Probe::Before(point, owner, fields) => {
                let incoming = self.predecessors.get(point.0)?;
                match incoming.as_slice() {
                    [] => None,
                    [edge] if *edge < point => one(Probe::After(*edge, owner, fields)),
                    edges if edges.iter().all(|&edge| edge < point)
                        && edges.windows(2).all(|pair| pair[0] < pair[1]) =>
                        Some(Step::Depends(Dependencies::Incoming(edges, owner, fields))),
                    _ => None,
                }
            }
            Probe::After(point, owner, fields) => {
                let kind = &self.cfg.points.get(point.0)?.kind;
                match kind {
                    K::Bind { binding } if binding == owner => {
                        let value = self.initialized.get(&point).copied().flatten()?;
                        self.install_corridor(value, point, &[])?;
                        return one(Probe::Value(value, fields));
                    }
                    K::Assign { target, rhs_point, .. } if &target.binding == owner => {
                        if let Some(rest) = below(target, fields)? {
                            if self.installed.get(&point).copied().flatten().map(|(_, rhs)| rhs) != Some(*rhs_point) {
                                return None;
                            }
                            self.install_corridor(*rhs_point, point, &[])?;
                            return one(Probe::Value(*rhs_point, rest));
                        }
                    }
                    K::Move { place, .. } | K::DeferredMove { place, .. } if &place.binding == owner => {
                        if below(place, fields)?.is_some() { return None; }
                    }
                    K::ScopeExit if self.facts.scope_exit_bindings.as_ref()?.get(&point)
                        .is_some_and(|exit| exit.contains(owner)) => return None,
                    K::AssignThrough { .. } | K::MoveThrough { .. } | K::DeferredMoveThrough { .. }
                    | K::DeferredArrayElement { .. } | K::Invalidate { .. } | K::Release { .. }
                    | K::Call { .. } | K::ReborrowThrough { .. }
                    | K::Evaluate(ScalarExpression::RawAddress { .. } | ScalarExpression::IndexedInvoke { .. }
                        | ScalarExpression::Call { .. } | ScalarExpression::GeneratedArray { .. }) => return None,
                    K::Borrow { place, .. } if &place.binding == owner => return None,
                    _ => {}
                }
                one(Probe::Before(point, owner, fields))
            }
            Probe::Value(value, fields) => {
                let point = self.cfg.points.get(value.0)?;
                if fields.is_empty() {
                    if let Some(&extent) = self.facts.generated_array_extents.get(&value) {
                        if !matches!(point.kind, K::Evaluate(ScalarExpression::GeneratedArray { .. }))
                            || self.facts.evaluations.get(&extent.construction) != Some(&value)
                            || self.facts.evaluations.get(&extent.count) != Some(&extent.evaluated_count)
                            || self.predecessors.get(value.0)?.as_slice() != [extent.evaluated_count]
                        { return None; }
                        return Some(Step::Extent(PreparedExtent { construction: value, extent }));
                    }
                } else if let Some(inputs) = self.facts.projected_array_inputs.get(&value) {
                    if !matches!(point.kind, K::Evaluate(ScalarExpression::StructLiteral { .. })) { return None; }
                    let mut matching = inputs.iter().filter(|input| input.field == fields[0]);
                    let input = matching.next()?;
                    if matching.next().is_some()
                        || self.facts.evaluations.get(&input.expression) != Some(&input.value)
                        || point_of_exact_move(self.cfg, input.value) != input.transfer
                    { return None; }
                    if input.value >= value { return None; }
                    self.install_corridor(input.value, value, inputs)?;
                    return one(Probe::Value(input.value, &fields[1..]));
                }
                match &point.kind {
                    K::Read { binding } if point_of_exact_move(self.cfg, value).is_some() =>
                        one(Probe::Before(value, binding, fields)),
                    K::ReadPlace { candidates, pointer_point: None, .. } => {
                        let [place] = candidates.as_slice() else { return None; };
                        point_of_exact_move(self.cfg, value)?;
                        let [ReferencePlaceProjection::Field(super::super::ScalarFieldReference::Resolved(field))] =
                            place.projections.as_slice() else { return None; };
                        if !fields.is_empty() { return None; }
                        one(Probe::Before(value, &place.binding, std::slice::from_ref(field)))
                    }
                    _ => None,
                }
            }
        }
    }

    // Only the selected value's move or a certified disjoint sibling move
    // may intervene; calls and unclassified points aren't skipped.
    fn install_corridor(
        &self, value: CfgPointId, install: CfgPointId, siblings: &[ProjectedArrayInput],
    ) -> Option<()> {
        use CfgPointKind as K;
        let own_move = point_of_exact_move(self.cfg, value);
        let own_binding = own_move.and_then(|point| match &self.cfg.points.get(point.0)?.kind {
            K::Move { owner, .. } => Some(owner), _ => None,
        });
        // Inputs were recorded in the literal's evaluation order. Consume
        // the later sibling transfers once while traversing the corridor.
        let mut later_siblings = siblings.iter()
            .filter_map(|input| input.transfer.filter(|&point| point > value && Some(point) != own_move)
                .map(|point| (point, input)));
        let mut cursor = value;
        while cursor < install {
            let [next] = self.cfg.points.get(cursor.0)?.successors.as_slice() else { return None; };
            if *next <= cursor || *next > install
                || self.predecessors.get(next.0)?.as_slice() != [cursor] { return None; }
            cursor = *next;
            if cursor == install { return later_siblings.next().is_none().then_some(()); }
            let kind = &self.cfg.points.get(cursor.0)?.kind;
            match kind {
                K::Read { .. } | K::Evaluate(ScalarExpression::Integer { .. } | ScalarExpression::Boolean { .. }) => {}
                K::Move { .. } if Some(cursor) == own_move => {}
                K::Move { owner, .. } if own_binding != Some(owner) => {
                    let (transfer, input) = later_siblings.next()?;
                    if transfer != cursor || self.facts.evaluations.get(&input.expression) != Some(&input.value)
                        || point_of_exact_move(self.cfg, input.value) != Some(cursor)
                    { return None; }
                }
                _ => return None,
            }
        }
        None
    }

}

pub(super) fn point_of_exact_move(cfg: &ScalarReferenceCfg, value: CfgPointId) -> Option<CfgPointId> {
    let point = cfg.points.get(value.0)?;
    let &[next] = point.successors.as_slice() else { return None; };
    if next <= value { return None; }
    let CfgPointKind::Move { place, owner, .. } = &cfg.points.get(next.0)?.kind else { return None; };
    if owner != &place.binding { return None; }
    match &point.kind {
        CfgPointKind::Read { binding } if *binding == place.binding && place.projections.is_empty() => Some(next),
        CfgPointKind::ReadPlace { candidates, pointer_point: None, .. }
            if matches!(candidates.as_slice(), [candidate] if candidate.binding == place.binding
                && candidate.projections == place.projections) => Some(next),
        _ => None,
    }
}

fn below<'a>(place: &ReferencePlaceId, fields: &'a [ScalarStructFieldId]) -> Option<Option<&'a [ScalarStructFieldId]>> {
    for (index, projection) in place.projections.iter().enumerate() {
        let ReferencePlaceProjection::Field(super::super::ScalarFieldReference::Resolved(projected)) = projection else {
            return None;
        };
        let requested = fields.get(index)?;
        if projected.structure != requested.structure { return None; }
        if projected.index != requested.index { return Some(None); }
    }
    Some(Some(&fields[place.projections.len()..]))
}
