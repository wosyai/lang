//! Persistent cell store and activation snapshots for one symbolic execution.
//! A new execution owns a new identity space; these IDs are not cache keys.

use std::{collections::{BTreeMap, BTreeSet}, sync::{Arc, Mutex}};
use num_bigint::BigUint;

use super::super::{SemanticExecutionAddress, SemanticExternLink, SemanticInstanceId, SemanticSymbolId, SemanticType, SemanticPrimitive};
use super::{ArrayIndex, ArrayInstance, PathCondition};

// Not serialized: the live execution authority is never a cross-process key.
#[derive(Clone, Debug)]
struct EvaluationScope(Arc<()>);

impl EvaluationScope {
    fn address(&self) -> usize { Arc::as_ptr(&self.0) as usize }
}
impl PartialEq for EvaluationScope {
    fn eq(&self, other: &Self) -> bool { Arc::ptr_eq(&self.0, &other.0) }
}
impl Eq for EvaluationScope {}
impl PartialOrd for EvaluationScope {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(other)) }
}
impl Ord for EvaluationScope {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering { self.address().cmp(&other.address()) }
}
impl std::hash::Hash for EvaluationScope {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) { state.write_usize(self.address()); }
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct GeneratedSymbol {
    scope: EvaluationScope,
    ordinal: BigUint,
}

/// Opaque proof/analysis evidence allocated within one live evaluation.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RefinementEvidence(GeneratedSymbol);

/// Snapshot of the current allocator position, valid only in this
/// evaluation. Not a persistent identity or an authored source position.
pub struct InputBoundary {
    scope: EvaluationScope,
    through: BigUint,
}

impl InputBoundary {
    pub(crate) fn includes(&self, symbol: &GeneratedSymbol) -> bool {
        symbol.scope == self.scope && symbol.ordinal > self.through
    }

    pub(crate) fn predates(&self, symbol: &GeneratedSymbol) -> bool {
        symbol.scope == self.scope && symbol.ordinal <= self.through
    }
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CellId(GeneratedSymbol);

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CellVersion(GeneratedSymbol);

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ActivationId(Arc<GeneratedSymbol>);

impl ActivationId {
    /// Use the actual entry ordinal from the live identity source, not a
    /// new clock reading taken after the candidate repeated corridor.
    pub(super) fn input_boundary(&self) -> InputBoundary {
        InputBoundary { scope: self.0.scope.clone(), through: self.0.ordinal.clone() }
    }
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct OperandObservationId(GeneratedSymbol);

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum InitialLeaf {
    Primitive(SemanticPrimitive),
    CheckedReference,
    RawPointer,
}

/// One fresh name space. Cloning a symbolic state does not clone this source.
#[derive(Debug)]
pub struct EvaluationIds {
    scope: EvaluationScope,
    sequence: EvaluationSequence,
    initial_symbols: Arc<Mutex<BTreeMap<(ArrayInstance, ArrayIndex, InitialLeaf), GeneratedSymbol>>>,
}

#[derive(Debug)]
enum EvaluationSequence {
    Local(BigUint),
    Shared(Arc<Mutex<BigUint>>),
}

impl Default for EvaluationIds {
    fn default() -> Self { Self { scope: EvaluationScope(Arc::new(())), sequence: EvaluationSequence::Local(BigUint::ZERO), initial_symbols: Default::default() } }
}

impl EvaluationIds {
    pub(super) fn owns_activation(&self, activation: &ActivationId) -> bool {
        self.scope == activation.0.scope
    }

    pub(crate) fn next(&mut self) -> GeneratedSymbol {
        let ordinal = match &mut self.sequence {
            EvaluationSequence::Local(sequence) => {
                *sequence += 1_u32;
                sequence.clone()
            }
            EvaluationSequence::Shared(shared) => {
                let mut sequence = shared.lock().expect("live identity source");
                *sequence += 1_u32;
                sequence.clone()
            }
        };
        GeneratedSymbol { scope: self.scope.clone(), ordinal }
    }

    /// Borrow the actual monotonic stream for a nested verification. This
    /// never duplicates a counter or creates a new generation namespace.
    pub fn share_source(&mut self) -> Self {
        let shared = match &mut self.sequence {
            EvaluationSequence::Local(local) => Arc::new(Mutex::new(std::mem::take(local))),
            EvaluationSequence::Shared(shared) => Arc::clone(shared),
        };
        self.sequence = EvaluationSequence::Shared(Arc::clone(&shared));
        Self { scope: self.scope.clone(), sequence: EvaluationSequence::Shared(shared),
            initial_symbols: Arc::clone(&self.initial_symbols) }
    }

    pub(super) fn operand_observation(&mut self) -> OperandObservationId { OperandObservationId(self.next()) }

    pub fn refinement_evidence(&mut self) -> RefinementEvidence {
        RefinementEvidence(self.next())
    }

    pub fn input_boundary(&self) -> InputBoundary {
        let through = match &self.sequence {
            EvaluationSequence::Local(local) => local.clone(),
            EvaluationSequence::Shared(shared) => shared.lock().expect("live identity source").clone(),
        };
        InputBoundary { scope: self.scope.clone(), through }
    }

    pub fn typed_input(
        &mut self, ty: &super::super::SemanticType, path: &PathCondition,
    ) -> Option<(PathCondition, super::Value)> {
        super::evaluate::fresh_typed(ty, path, self)
    }

    /// Structurally identical reads of the initial cell use the same
    /// identity across forks. This is not a distinctness test: each caller
    /// must still partition against possibly equal indices in its memo.
    pub(super) fn initial_scalar_symbol(&mut self, array: &ArrayInstance, index: &ArrayIndex,
        primitive: SemanticPrimitive) -> GeneratedSymbol
    {
        self.initial_leaf_symbol(array, index, InitialLeaf::Primitive(primitive))
    }

    pub(super) fn initial_checked_symbol(&mut self, array: &ArrayInstance, index: &ArrayIndex) -> GeneratedSymbol {
        self.initial_leaf_symbol(array, index, InitialLeaf::CheckedReference)
    }

    pub(super) fn initial_raw_pointer_symbol(&mut self, array: &ArrayInstance, index: &ArrayIndex) -> GeneratedSymbol {
        self.initial_leaf_symbol(array, index, InitialLeaf::RawPointer)
    }

    fn initial_leaf_symbol(&mut self, array: &ArrayInstance, index: &ArrayIndex, domain: InitialLeaf) -> GeneratedSymbol {
        let key = (array.clone(), index.clone(), domain);
        if let Some(symbol) = self.initial_symbols.lock().expect("live identity source").get(&key) {
            return symbol.clone();
        }
        let minted = self.next();
        self.initial_symbols.lock().expect("live identity source").entry(key).or_insert(minted).clone()
    }

    pub fn array_instance(&mut self) -> ArrayInstance { ArrayInstance(self.next()) }

    pub fn activation(&mut self) -> ActivationId { ActivationId(Arc::new(self.next())) }

    pub(crate) fn change(&mut self) -> CellVersion { CellVersion(self.next()) }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CellState<V> {
    /// Symbolic domain from the type; no value has yet been installed.
    Unwritten,
    Initialized(V),
    /// Disjoint from Unwritten: a released instance is no longer live.
    Released,
}

pub struct CellObservation<'a, V> {
    pub version: &'a CellVersion,
    pub state: &'a CellState<V>,
}

#[derive(Debug)]
struct Node<V> {
    id: CellId,
    version: CellVersion,
    state: Arc<CellState<V>>,
    left: Link<V>,
    right: Link<V>,
    height: usize,
}
type Link<V> = Option<Arc<Node<V>>>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MemoryChangeKind { Reserve, Write, Release }

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MemoryChange {
    pub cell: CellId,
    pub version: CellVersion,
    pub kind: MemoryChangeKind,
}

#[derive(Clone, Debug, Default)]
struct MemoryJournal(Option<Arc<MemoryEntry>>);

#[derive(Debug)]
struct MemoryEntry {
    before: Option<Arc<MemoryEntry>>,
    observed: MemoryChange,
}

impl MemoryJournal {
    fn append(&mut self, observed: MemoryChange) {
        self.0 = Some(Arc::new(MemoryEntry { before: self.0.take(), observed }));
    }

    fn any_newer_than(&self, older: &Self, mut predicate: impl FnMut(&MemoryChange) -> bool) -> Option<bool> {
        let mut cursor = self.0.as_deref();
        let mut matches = false;
        loop {
            match (cursor, older.0.as_deref()) {
                (None, None) => return Some(matches),
                (Some(entry), Some(prior)) if std::ptr::eq(entry, prior) => return Some(matches),
                (Some(entry), _) => {
                    if !matches { matches = predicate(&entry.observed); }
                    cursor = entry.before.as_deref();
                }
                (None, Some(_)) => return None,
            }
        }
    }

    fn newer_than<'a>(&'a self, older: &Self) -> Option<impl Iterator<Item = &'a MemoryChange>> {
        let mut newest = self.0.as_deref();
        let mut changes = Vec::new();
        loop {
            match (newest, older.0.as_deref()) {
                (None, None) => break,
                (Some(entry), Some(prior)) if std::ptr::eq(entry, prior) => break,
                (Some(entry), _) => {
                    changes.push(&entry.observed);
                    newest = entry.before.as_deref();
                }
                (None, Some(_)) => return None,
            }
        }
        Some(changes.into_iter().rev())
    }
}

impl Drop for MemoryJournal {
    fn drop(&mut self) {
        let mut tail = self.0.take();
        while let Some(entry) = tail.take() {
            if let Some(mut owned) = Arc::into_inner(entry) { tail = owned.before.take(); }
        }
    }
}

/// A region lookup is anchored to the actual allocator storage version,
/// not to callback identity, record equality, or a guessed raw address.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct RegionOrigin {
    pub(super) cell: CellId,
    pub(super) version: CellVersion,
    pub(super) backing: Option<(CellId, CellVersion)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RegionLifetime {
    origin: RegionOrigin,
    epoch: GeneratedSymbol,
}

#[derive(Clone, Debug)]
struct LiveRegion {
    lifetime: RegionLifetime,
    may_inline_cleanup: bool,
    closing: bool,
}

#[derive(Clone, Debug, Default)]
struct RegionLifetimes {
    live: BTreeMap<RegionOrigin, LiveRegion>,
    retired_allocations: BTreeSet<ArrayInstance>,
    unanchored: bool,
}

/// Cloning a snapshot is constant time and replacing one cell rewrites only
/// the balanced tree path. Values in older snapshots are not overwritten.
#[derive(Debug)]
pub struct Memory<V> {
    root: Link<V>,
    journal: MemoryJournal,
    regions: Arc<RegionLifetimes>,
}

impl<V> Clone for Memory<V> {
    fn clone(&self) -> Self { Self { root: self.root.clone(), journal: self.journal.clone(), regions: Arc::clone(&self.regions) } }
}
impl<V> Default for Memory<V> {
    fn default() -> Self { Self { root: None, journal: MemoryJournal::default(), regions: Default::default() } }
}

impl<V> Memory<V> {
    /// Capture values, not the chronological write-event log. Used
    /// only by authored reports which borrow an immutable backing view.
    pub(super) fn frozen_values(&self) -> Self {
        Self { root: self.root.clone(), journal: MemoryJournal::default(), regions: Arc::clone(&self.regions) }
    }

    /// Check identity of the exact persistent store, not equality of
    /// values under separately allocated/released cell versions.
    pub fn same_snapshot(&self, other: &Self) -> bool {
        if !Arc::ptr_eq(&self.regions, &other.regions)
            && (self.regions.unanchored || other.regions.unanchored
                || !self.regions.live.is_empty() || !other.regions.live.is_empty()
                || self.regions.retired_allocations != other.regions.retired_allocations)
        { return false; }
        match (&self.root, &other.root) {
            (None, None) => true,
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            _ => false,
        }
    }

    /// Exact chronological delta; snapshots from unrelated branches are
    /// not accepted as an effect history of one another.
    pub fn changes_since<'a>(&'a self, entry: &Self) -> Option<impl Iterator<Item = &'a MemoryChange>> {
        self.journal.newer_than(&entry.journal)
    }

    /// No input-visible storage was written or released during this
    /// derivation. Newly created private cells must separately be checked
    /// for escape, and non-memory effects require their own observation.
    pub fn preserves_entry_cells(&self, entry: &Self) -> bool {
        self.changed_existing_since(entry, entry) == Some(false)
    }

    /// Test effects relative to an immutable visibility snapshot, without
    /// copying the changes or relying on chronological transfer order.
    pub(super) fn changed_existing_since(&self, older: &Self, visible: &Self) -> Option<bool> {
        let changed = self.journal.any_newer_than(&older.journal, |event| visible.observe(&event.cell).is_some())?;
        let retirement = !Arc::ptr_eq(&self.regions, &older.regions)
            && visible.regions.live.values().any(|row|
                older.region_view_is_available(&row.lifetime) && !self.region_view_is_available(&row.lifetime));
        let individual = !Arc::ptr_eq(&self.regions, &older.regions)
            && self.regions.retired_allocations != older.regions.retired_allocations;
        Some(changed || retirement || individual)
    }

    pub(super) fn allocation_view_is_available(&self, generation: &ArrayInstance) -> bool {
        !self.regions.retired_allocations.contains(generation)
    }

    pub(super) fn retire_allocation_view(&mut self, generation: ArrayInstance) -> bool {
        if !self.allocation_view_is_available(&generation) { return false; }
        Arc::make_mut(&mut self.regions).retired_allocations.insert(generation)
    }

    pub(super) fn observe_region_member(&mut self, ids: &mut EvaluationIds, owner: Option<RegionOrigin>,
        may_inline_cleanup: bool,
    ) -> Option<RegionLifetime> {
        let Some(owner) = owner else {
            if !self.regions.unanchored { Arc::make_mut(&mut self.regions).unanchored = true; }
            return None;
        };
        if let Some(already) = self.regions.live.get(&owner) {
            if !may_inline_cleanup || already.may_inline_cleanup { return Some(already.lifetime.clone()); }
            let lifetime = already.lifetime.clone();
            Arc::make_mut(&mut self.regions).live.get_mut(&owner).expect("observed live region").may_inline_cleanup = true;
            return Some(lifetime);
        }
        let lifetime = RegionLifetime { origin: owner.clone(), epoch: ids.next() };
        Arc::make_mut(&mut self.regions).live.insert(owner, LiveRegion { lifetime: lifetime.clone(), may_inline_cleanup, closing: false });
        Some(lifetime)
    }

    pub(super) fn region_view_is_available(&self, lifetime: &RegionLifetime) -> bool {
        self.regions.live.get(&lifetime.origin).is_some_and(|row| row.lifetime == *lifetime && !row.closing)
    }

    /// The present direct-slot model does not authorize alias transfers or
    /// compiler-inserted cleanup. Keep those arrivals open, not effect-free.
    pub(super) fn prepare_region_close(&self, owner: Option<&RegionOrigin>) -> Option<Option<RegionLifetime>> {
        if self.regions.unanchored { return None; }
        if self.regions.live.is_empty() { return Some(None); }
        let owner = owner?;
        let row = self.regions.live.get(owner)?;
        // A different slot/version may be involved in an unobserved
        // transfer of this allocator. Equality of record contents cannot
        // decide that relation; a future resource receipt must separate it.
        if row.may_inline_cleanup || row.closing || self.regions.live.keys().any(|candidate| candidate != owner) {
            return None;
        }
        Some(Some(row.lifetime.clone()))
    }

    /// Descriptor reads in the callback cannot borrow the pre-cleanup
    /// snapshot: ordinary emission may clear member descriptors before
    /// calling FreeAll. Hide their typed authority rather than guessing
    /// a zero/null value. The raw backing still has its actual contents.
    pub(super) fn begin_region_close(&mut self, lifetime: &RegionLifetime) -> bool {
        if !self.region_view_is_available(lifetime) { return false; }
        Arc::make_mut(&mut self.regions).live.get_mut(&lifetime.origin).expect("live group").closing = true;
        true
    }

    /// Commits logical invalidation only after the actual callback
    /// returns. The underlying raw storage still follows its own effects.
    pub(super) fn finish_region_close(&mut self, lifetime: &RegionLifetime) -> bool {
        if !self.regions.live.get(&lifetime.origin).is_some_and(|row| row.lifetime == *lifetime && row.closing) {
            return false;
        }
        Arc::make_mut(&mut self.regions).live.remove(&lifetime.origin);
        true
    }

    pub fn reserve(&mut self, ids: &mut EvaluationIds) -> CellId {
        let id = CellId(ids.next());
        self.set(id.clone(), ids.change(), CellState::Unwritten);
        id
    }

    /// Snapshot observations expose the exact version without re-reading or
    /// writing the program's hypothetical state.
    pub fn observe(&self, id: &CellId) -> Option<CellObservation<'_, V>> {
        let mut node = self.root.as_deref();
        while let Some(found) = node {
            match id.cmp(&found.id) {
                std::cmp::Ordering::Less => node = found.left.as_deref(),
                std::cmp::Ordering::Greater => node = found.right.as_deref(),
                std::cmp::Ordering::Equal => return Some(CellObservation {
                    version: &found.version, state: found.state.as_ref(),
                }),
            }
        }
        None
    }

    pub fn write(&mut self, ids: &mut EvaluationIds, id: &CellId, value: V) -> bool {
        self.transition(ids, id, CellState::Initialized(value))
    }

    pub fn release(&mut self, ids: &mut EvaluationIds, id: &CellId) -> bool {
        self.transition(ids, id, CellState::Released)
    }

    fn transition(&mut self, ids: &mut EvaluationIds, id: &CellId, state: CellState<V>) -> bool {
        if id.0.scope != ids.scope { return false; }
        match self.observe(id) {
            Some(CellObservation { state: CellState::Unwritten | CellState::Initialized(_), .. }) => {
                self.set(id.clone(), ids.change(), state);
                true
            }
            None | Some(CellObservation { state: CellState::Released, .. }) => false,
        }
    }

    fn set(&mut self, id: CellId, version: CellVersion, state: CellState<V>) {
        let kind = match &state {
            CellState::Unwritten => MemoryChangeKind::Reserve,
            CellState::Initialized(_) => MemoryChangeKind::Write,
            CellState::Released => MemoryChangeKind::Release,
        };
        self.journal.append(MemoryChange { cell: id.clone(), version: version.clone(), kind });

        self.root = Some(insert(&self.root, id, version, Arc::new(state)));
    }
}

fn height<V>(link: &Link<V>) -> usize { link.as_ref().map_or(0, |node| node.height) }

fn build<V>(id: CellId, version: CellVersion, state: Arc<CellState<V>>, left: Link<V>, right: Link<V>)
    -> Arc<Node<V>>
{
    let height = height(&left).max(height(&right)) + 1;
    Arc::new(Node { id, version, state, left, right, height })
}
fn rebuild<V>(node: &Node<V>, left: Link<V>, right: Link<V>) -> Arc<Node<V>> {
    build(node.id.clone(), node.version.clone(), node.state.clone(), left, right)
}

fn left<V>(node: &Node<V>) -> Arc<Node<V>> {
    let pivot = node.right.as_ref().expect("right-heavy node");
    let lower = rebuild(node, node.left.clone(), pivot.left.clone());
    rebuild(pivot, Some(lower), pivot.right.clone())
}
fn right<V>(node: &Node<V>) -> Arc<Node<V>> {
    let pivot = node.left.as_ref().expect("left-heavy node");
    let lower = rebuild(node, pivot.right.clone(), node.right.clone());
    rebuild(pivot, pivot.left.clone(), Some(lower))
}

fn balance<V>(node: Arc<Node<V>>) -> Arc<Node<V>> {
    if height(&node.left) > height(&node.right) + 1 {
        let child = node.left.as_ref().expect("left-heavy node");
        if height(&child.right) > height(&child.left) {
            return right(&rebuild(&node, Some(left(child)), node.right.clone()));
        }
        return right(&node);
    }
    if height(&node.right) > height(&node.left) + 1 {
        let child = node.right.as_ref().expect("right-heavy node");
        if height(&child.left) > height(&child.right) {
            return left(&rebuild(&node, node.left.clone(), Some(right(child))));
        }
        return left(&node);
    }
    node
}

fn insert<V>(tree: &Link<V>, id: CellId, version: CellVersion, state: Arc<CellState<V>>) -> Arc<Node<V>> {
    use std::cmp::Ordering::*;
    let Some(node) = tree.as_ref() else { return build(id, version, state, None, None); };
    match id.cmp(&node.id) {
        Less => balance(rebuild(node, Some(insert(&node.left, id, version, state)), node.right.clone())),
        Greater => balance(rebuild(node, node.left.clone(), Some(insert(&node.right, id, version, state)))),
        Equal => build(id, version, state, node.left.clone(), node.right.clone()),
    }
}

/// Runtime selection of a prepared callable. A lexical construction has a
/// live environment and cannot be assigned a fake nominal function name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ActivationTarget {
    Nominal(SemanticInstanceId),
    /// The domain of an unused generic template, not a monomorphic call.
    /// Its binders are the template's opaque formal types, never guessed types.
    ParametricRoot { template: super::super::SemanticTemplateId, type_arguments: Arc<[SemanticType]> },
    /// Real authored invocation whose target remains parametrized in the
    /// surrounding root's type environment.
    ParametricCall { template: super::super::SemanticTemplateId, type_arguments: Arc<[SemanticType]> },
    External { symbol: SemanticSymbolId, link: SemanticExternLink },
    Lexical {
        root: SemanticExecutionAddress,
        type_arguments: Arc<[SemanticType]>,
        identity: ClosureId,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClosureId(GeneratedSymbol);

impl EvaluationIds {
    pub(crate) fn closure(&mut self) -> ClosureId { ClosureId(self.next()) }
}

impl From<SemanticInstanceId> for ActivationTarget {
    fn from(instance: SemanticInstanceId) -> Self { Self::Nominal(instance) }
}

impl ActivationTarget {
    pub fn nominal(&self) -> Option<&SemanticInstanceId> {
        match self { Self::Nominal(instance) => Some(instance), Self::ParametricRoot { .. } | Self::ParametricCall { .. } | Self::External { .. } | Self::Lexical { .. } => None }
    }

    pub fn root(&self) -> SemanticExecutionAddress {
        match self {
            Self::Nominal(instance) => instance.template.clone().into(),
            Self::ParametricRoot { template, .. } | Self::ParametricCall { template, .. } => template.clone().into(),
            Self::External { symbol, .. } => SemanticExecutionAddress::External(symbol.clone()),
            Self::Lexical { root, .. } => root.clone(),
        }
    }

    pub(super) fn parametric_application(&self) -> Option<(&super::super::SemanticTemplateId, &[SemanticType])> {
        match self {
            Self::ParametricRoot { template, type_arguments } | Self::ParametricCall { template, type_arguments } =>
                Some((template, type_arguments)),
            _ => None,
        }
    }

    pub fn type_arguments(&self) -> &[SemanticType] {
        match self {
            Self::Nominal(instance) => &instance.type_arguments,
            Self::External { .. } => &[],
            Self::Lexical { type_arguments, .. } | Self::ParametricRoot { type_arguments, .. }
                | Self::ParametricCall { type_arguments, .. } => type_arguments,
        }
    }
}

/// Snapshot borrowed by proof consumers to observe the selected activation's
/// entry state. A different call with equal arguments still has another ID.
pub struct CallActivation<V, C> {
    id: ActivationId,
    pub target: ActivationTarget,
    pub arguments: Vec<V>,
    pub context: C,
    pub entry_path: PathCondition,
    entry_memory: Memory<V>,
}

impl<V, C> CallActivation<V, C> {
    pub fn new(
        ids: &mut EvaluationIds, target: impl Into<ActivationTarget>, arguments: Vec<V>,
        context: C, entry_path: PathCondition, memory: &Memory<V>,
    ) -> Self {
        Self { id: ids.activation(), target: target.into(), arguments, context, entry_path, entry_memory: memory.clone() }
    }

    pub fn id(&self) -> &ActivationId { &self.id }
    pub fn entry_memory(&self) -> &Memory<V> { &self.entry_memory }
}

pub struct ReturningState<V> {
    pub activation: ActivationId,
    pub outputs: Vec<V>,
    pub memory: Memory<V>,
    pub path: PathCondition,
    pub observations: super::PlaceObservations,
    pub trace: super::PathTrace,
}

#[cfg(test)]
mod tests {
    #[test]
    fn region_retirement_is_epoch_scoped_and_preserves_the_raw_store() {
        use super::{CellState, EvaluationIds, Memory, RegionOrigin};
        let mut ids = EvaluationIds::default();
        let mut memory = Memory::<u8>::default();
        let owner = memory.reserve(&mut ids);
        let raw = memory.reserve(&mut ids);
        assert!(memory.write(&mut ids, &owner, 7));
        assert!(memory.write(&mut ids, &raw, 19));
        let origin = RegionOrigin { cell: owner.clone(), version: memory.observe(&owner).unwrap().version.clone(), backing: None };
        let first = memory.observe_region_member(&mut ids, Some(origin.clone()), false).unwrap();
        let earlier = memory.clone();
        assert_eq!(memory.prepare_region_close(Some(&origin)), Some(Some(first.clone())));
        assert!(!memory.finish_region_close(&first), "must actually cross the call boundary");
        assert!(memory.begin_region_close(&first));
        assert!(!memory.region_view_is_available(&first));
        assert!(memory.prepare_region_close(Some(&origin)).is_none());
        assert!(matches!(memory.observe(&raw).map(|row| row.state), Some(CellState::Initialized(19))));
        assert!(memory.finish_region_close(&first));
        assert!(earlier.region_view_is_available(&first));
        assert!(!memory.preserves_entry_cells(&earlier));
        let second = memory.observe_region_member(&mut ids, Some(origin), false).unwrap();
        assert_ne!(first, second);
        assert!(!memory.region_view_is_available(&first));
        assert!(memory.region_view_is_available(&second));
        assert!(!memory.finish_region_close(&first));
    }

    #[test]
    fn region_identity_and_cleanup_require_actual_authority() {
        use super::{EvaluationIds, Memory, RegionOrigin};
        let mut ids = EvaluationIds::default();
        let mut memory = Memory::<u8>::default();
        let old = memory.reserve(&mut ids);
        assert!(memory.write(&mut ids, &old, 7));
        let origin = RegionOrigin { cell: old.clone(), version: memory.observe(&old).unwrap().version.clone(), backing: None };
        let lifetime = memory.observe_region_member(&mut ids, Some(origin.clone()), false).unwrap();
        assert!(memory.write(&mut ids, &old, 7));
        let overwritten = RegionOrigin { cell: old.clone(), version: memory.observe(&old).unwrap().version.clone(), backing: None };
        assert!(memory.prepare_region_close(Some(&overwritten)).is_none());
        assert!(memory.region_view_is_available(&lifetime));
        let mut unknown = memory.clone();
        assert!(unknown.observe_region_member(&mut ids, None, false).is_none());
        assert!(unknown.prepare_region_close(Some(&origin)).is_none());
        let other = memory.reserve(&mut ids);
        assert!(memory.write(&mut ids, &other, 7));
        let mut transfers_unknown = memory.clone();
        let other_origin = RegionOrigin { cell: other.clone(), version: memory.observe(&other).unwrap().version.clone(),
            backing: None };
        assert!(transfers_unknown.observe_region_member(&mut ids, Some(other_origin.clone()), false).is_some());
        assert!(transfers_unknown.prepare_region_close(Some(&origin)).is_none());
        assert!(transfers_unknown.prepare_region_close(Some(&other_origin)).is_none());
        assert!(memory.observe_region_member(&mut ids, Some(origin.clone()), true).is_some());
        assert!(memory.prepare_region_close(Some(&origin)).is_none());
    }

    #[test]
    fn nested_evaluators_share_one_monotonic_identity_source() {
        let mut root = super::EvaluationIds::default();
        let before = root.next();
        let mut nested = root.share_source();
        let boundary = nested.input_boundary();
        let one = nested.next();
        let two = root.next();
        assert!(boundary.predates(&before));
        assert!(boundary.includes(&one) && boundary.includes(&two));
        assert_ne!(one, two);
        assert!(two.ordinal > one.ordinal);
        assert!(two.scope == one.scope && one.scope == before.scope);
    }

    use super::*;

    #[test]
    fn persistent_memory_retains_only_its_original_observations() {
        let mut ids = EvaluationIds::default();
        let mut mem = Memory::default();
        let cells: Vec<_> = (0..128).map(|_| mem.reserve(&mut ids)).collect();
        assert!(height(&mem.root) <= 9);
        assert!(mem.write(&mut ids, &cells[5], 70));
        let entry_snapshot = mem.clone();
        let mut sibling = mem.clone();
        assert!(mem.same_snapshot(&entry_snapshot));
        let mut local_only = mem.clone();
        local_only.reserve(&mut ids);
        assert!(!local_only.same_snapshot(&entry_snapshot));
        assert!(local_only.preserves_entry_cells(&entry_snapshot));
        assert!(mem.write(&mut ids, &cells[5], 71));
        assert!(!mem.preserves_entry_cells(&entry_snapshot));
        let delta = mem.changes_since(&entry_snapshot).unwrap().collect::<Vec<_>>();
        assert!(matches!(&delta[..], [change] if change.cell == cells[5] && change.kind == MemoryChangeKind::Write));
        assert!(sibling.write(&mut ids, &cells[5], 72));
        let old = entry_snapshot.observe(&cells[5]).unwrap();
        assert_eq!(old.state, &CellState::Initialized(70));
        assert_ne!(mem.observe(&cells[5]).unwrap().version, sibling.observe(&cells[5]).unwrap().version);
        assert_ne!(old.version, mem.observe(&cells[5]).unwrap().version);
        assert!(mem.release(&mut ids, &cells[5]));
        assert_eq!(mem.observe(&cells[5]).unwrap().state, &CellState::Released);
        assert!(!mem.write(&mut ids, &cells[5], 73));
        assert_eq!(sibling.observe(&cells[5]).unwrap().state, &CellState::Initialized(72));
        assert_eq!(mem.observe(&cells[44]).unwrap().state, &CellState::Unwritten);
        assert_ne!(ids.activation(), ids.activation());
        assert_ne!(EvaluationIds::default().activation(), EvaluationIds::default().activation());
        let mut foreign = EvaluationIds::default();
        assert!(!sibling.write(&mut foreign, &cells[5], 75));
    }
}
