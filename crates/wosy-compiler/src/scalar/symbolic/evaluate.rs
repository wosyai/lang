//! Transfer of typed values over the prepared CFG. Unhandled transfer is
//! unfinished work for the evaluator, never a public Check result.
use super::super::semantic::AnalysisContainer;
use super::cells::ArrayInitial;
use super::artifact_inventory::{CompileParameterDefaultSite, CompiledParameterDefaultReceipt};
use super::parameter::{compile_parameter_value, CompileParameterSelection, CompileParameterSite, CompileParameterValue, RuntimeResolvedParameterDefault, SelectedCompileParameter};
use super::{ActivationId, ActivationTarget, ArrivingCondition, Contract, ContractPaths, ArrayIndex, ArrayInstance, CallActivation, CellContent, CellId, CellState, EvaluationIds, Memory, OperandObservationId, ReturningState, RefinementEvidence, Relation, BooleanInput, Condition, ConditionFact, EdgePath, FiniteOrder, GeneratedSymbol, ExecutionGraph, InitialCells, InitializedArray, IntegerType, ObservedOperation, PathCondition, PathTrace, PreparedExecution, PureOp, SparseArray, Term, TraceStep};
use super::super::{BinaryOperator as Bin, SemanticAssignmentSite, SemanticBindingStep, SemanticBindingValue, SemanticConstant, SemanticExecutionAddress as Root, SemanticExternLink,
    CoreOperationId, SemanticFlowEdge, SemanticFlowGuard as Guard, SemanticInstanceId, SemanticInvocationTarget, SemanticFlowPoint as Point, PreparedScalarProject, SemanticLocalSlot, SemanticLookup, SemanticMaterialization, SemanticSymbolId,
    SemanticNode as Node, SemanticOperandRole as Role, SemanticOperation as Op,
    SemanticStorageFact, SemanticCaptureFact, SemanticClosureSite, SemanticDefinition, SemanticPrimitive, SemanticProjection, SemanticBodyId, SemanticInvocation, SemanticSymbolKind, SemanticModuleId, SemanticNominalId, SemanticNominalKind, SemanticTemplateId, SemanticType, UnaryOperator};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use super::scheduler::CallScheduler;
use super::exact_cycle::{prove_exact_cycle, ExactCycleCertificate};
use std::sync::Arc;
mod rewrite_observation;



#[derive(Clone, Debug)]
pub enum Value {
    Bool(Condition),
    Null,
    /// A typed raw pointer may be null or denote external/unobserved
    /// storage. Its symbol fixes this observation's nullability, not a
    /// particular address, distinct allocation, or permission to read it.
    OpaqueRawPointer(GeneratedSymbol),
    /// An arbitrary value whose type is universally quantified. It has
    /// identity for transport only: two different IDs need not be unequal.
    Parametric { parameter: usize, origin: GeneratedSymbol },
    DependentLayout(DependentLayout),
    GlobalRegion,
    /// Logical identity only, not a cache key or encoded wire value.
    ArtifactId(Arc<str>),
    /// A binding with an explicitly fallible allocation did not get any
    /// storage. Address observation is null; there is no readable value.
    NoAllocation,
    RawAllocation(super::RawAllocation),
    BackedStorage(Arc<BackedStorage>),
    Integer(Term),
    IntegerDifference(super::Difference),
    IntegerQuotient(super::IntegerQuotient),
    IntegerProduct(Arc<super::IntegerProduct>),
    ReciprocalQuotient(Arc<super::ReciprocalQuotient>),
    DivisorRemainder(Arc<super::DivisorRemainder>),
    DivisorMultiple(Arc<super::DivisorMultiple>),
    MachineResidue(super::MachineResidue),
    ScaledInteger(super::ScaledInteger),
    Char(char),
    Float32(u32),
    Float64(u64),
    IntegerFloat(super::IntegerFloat),
    RoundedIntegerFloat(super::RoundedIntegerFloat),
    FloatProjection(super::FloatProjection),
    FloatIntegerProjection(super::FloatIntegerProjection),
    OrderedScalar { order: FiniteOrder, rank: Term },
    ReflectedFloat { order: FiniteOrder, original_rank: Term },
    Array(InitializedArray),
    SparseArray(SparseArray),
    ReboundArray(Arc<ReboundArray>),
    /// The binding still exists, but no checked references to its previous
    /// backing can be used. Only a fresh rebind may install new storage.
    InvalidatedArray(Arc<InvalidatedArray>),
    Record(SymbolicRecord),
    Enumeration(SymbolicEnum),
    Text(Arc<str>),
    Callable(SemanticInstanceId),
    Closure(Arc<SymbolicClosure>),
    /// An arbitrary, supplied callable with an exact ABI but no observed
    /// body. It can be transported, never called as a guessed procedure.
    OpaqueCallable(OpaqueCallable),
    /// Transport only, with no inferred address, nullability, memory
    /// cell, alias relationship or read/write authority.
    OpaqueCheckedReference(Arc<OpaqueCheckedReference>),
    AnalysisRecord(Arc<BTreeMap<String, AnalysisOperand>>),
    AnalysisList(Arc<[AnalysisOperand]>),
    Place(SymbolicPlace),
    Unit,
}

#[derive(Clone, Debug)]
pub struct AnalysisOperand {
    pub ty: SemanticType,
    pub value: Value,
}

pub struct ContractFailure {
    pub root: Root,
    pub occurrence: usize,
    pub kind: Contract,
    pub path: PathCondition,
    pub trace: PathTrace,
    pub output: AnalysisOperand,
    /// Observations from the exact state in which the authored output
    /// finished, not a later snapshot or an additional program read.
    pub observations: PlaceObservations,
}

pub struct NarrowDiscard {
    pub root: Root,
    pub occurrence: usize,
    pub path: PathCondition,
    pub trace: PathTrace,
}

pub struct DeferredCycle {
    pub caller: Root,
    pub occurrence: usize,
    pub caller_activation: Option<ActivationId>,
    pub previous: Option<ActivationId>,
    pub selector: SemanticInvocationTarget,
    pub output_types: Vec<SemanticType>,
    pub activation: CallActivation<Value, ()>,
    pub observations: PlaceObservations,
    pub trace: PathTrace,
}

/// A return under a smaller induction context. It is not a claim
/// that the call returns and is never inserted in the ordinary call table.
pub struct ConditionedReturn {
    pub child: ActivationId,
    pub outcome: ReturningState<Value>,
}

/// A candidate return tuple introduced only by the proof-conditioned
/// scheduler after its mechanical purity check. It is not evidence of a
/// return, and outside callers cannot mint one from a ReturningState.
pub struct ConditionalReturnSeed {
    prepared: Arc<()>,
    cycle: usize,
    outcome: ReturningState<Value>,
}

impl ConditionalReturnSeed {
    pub fn outcome(&self) -> &ReturningState<Value> { &self.outcome }

    pub(super) fn matches(&self, execution: &ExecutionPartition, index: usize, cycle: &DeferredCycle) -> bool {
        execution.purpose == EvalPurpose::ProofConditioned && Arc::ptr_eq(&self.prepared, &execution.prepared)
            && self.cycle == index && execution.deferred_cycles.get(index).is_some_and(|row| std::ptr::eq(row, cycle))
            && &self.outcome.activation == cycle.activation.id()
    }
}

#[derive(Clone, Debug)]
enum SelectedCallee {
    Nominal(SemanticInstanceId),
    Parametric { template: SemanticTemplateId, type_arguments: Arc<[SemanticType]> },
    Lexical(Arc<SymbolicClosure>),
}

impl SelectedCallee {
    fn target(&self) -> ActivationTarget {
        match self {
            Self::Nominal(instance) => instance.clone().into(),
            Self::Parametric { template, type_arguments } => ActivationTarget::ParametricCall {
                template: template.clone(), type_arguments: Arc::clone(type_arguments),
            },
            Self::Lexical(closure) => closure.target.clone(),
        }
    }
}

enum AllocatorField { Allocate, Free, FreeAll }

#[derive(Clone, Debug)]
struct CapturedCell {
    origin: SemanticCaptureFact,
    source: CaptureSource,
}

#[derive(Clone, Debug)]
enum CaptureSource {
    Cell { cell: CellId, deferred: Option<Arc<DeferredLexicalInput>> },
    /// A Ready formal may have no lexical storage yet. A proof region can
    /// borrow the actual already-evaluated value, not invent its address.
    ObservedFormal(Value),
}

impl CapturedCell {
    fn cell(&self) -> Option<&CellId> {
        match &self.source { CaptureSource::Cell { cell, .. } => Some(cell), _ => None }
    }

    fn known<'a>(&'a self, memory: &'a Memory<Value>) -> Option<&'a Value> {
        match &self.source {
            CaptureSource::Cell { cell, .. } => initialized_cell(cell, memory),
            CaptureSource::ObservedFormal(value) => Some(value),
        }
    }
}

#[derive(Clone, Debug)]
struct DeferredLexicalInput {
    key: usize,
    authority: Arc<()>,
    owner: Root,
    locals: Arc<HashMap<SemanticLocalSlot, CellId>>,
    captures: Arc<[CapturedCell]>,
    arguments: Arc<[RegionInput]>,
}

enum DemandedInput {
    Parameter { position: usize, key: usize, cell: Option<CellId> },
    Capture { lexical: Arc<DeferredLexicalInput>, cell: CellId },
}

impl DemandedInput {
    fn key(&self) -> usize {
        match self {
            Self::Parameter { key, .. } => *key,
            Self::Capture { lexical, .. } => lexical.key,
        }
    }

    fn memo(&self) -> Option<&CellId> {
        match self {
            Self::Parameter { cell, .. } => cell.as_ref(),
            Self::Capture { cell, .. } => Some(cell),
        }
    }
}

struct LexicalInputs<'a> {
    authority: &'a Arc<()>,
    owner: &'a Root,
    locals: &'a Arc<HashMap<SemanticLocalSlot, CellId>>,
    captures: &'a Arc<[CapturedCell]>,
    arguments: &'a Arc<[RegionInput]>,
}

impl<'a> LexicalInputs<'a> {
    fn live(owner: &'a Root, frame: &'a Frame) -> Self {
        Self { authority: &frame.demand_authority, owner, locals: &frame.locals, captures: &frame.captures, arguments: &frame.arguments }
    }

    fn deferred(origin: &'a DeferredLexicalInput) -> Self {
        Self { authority: &origin.authority, owner: &origin.owner, locals: &origin.locals, captures: &origin.captures, arguments: &origin.arguments }
    }

    fn retain(&self, key: usize) -> Arc<DeferredLexicalInput> {
        Arc::new(DeferredLexicalInput { key, authority: Arc::clone(self.authority), owner: self.owner.clone(), locals: Arc::clone(self.locals),
            captures: Arc::clone(self.captures), arguments: Arc::clone(self.arguments) })
    }
}


/// A checked lexical environment retains source cell identities rather than
/// cloning the then-current value into independent slots.
#[derive(Clone, Debug)]
pub struct SymbolicClosure {
    target: ActivationTarget,
    signature: SemanticType,
    captures: Arc<[CapturedCell]>,
}

#[derive(Clone)]
struct SavedContractEntry {
    memory: Memory<Value>,
    modules: ModuleCells,
    locals: Arc<HashMap<SemanticLocalSlot, CellId>>,
    initialized: InitializedModules,
}

type ContractScope = (Root, usize, Option<ActivationId>);

struct PendingGateReachability {
    root: Root,
    activation: Option<ActivationId>,
    gates: HashSet<usize>,
}

impl PendingGateReachability {
    fn excludes(&self, scope: &ContractScope) -> bool {
        self.root == scope.0 && scope.2 == self.activation
            && !self.gates.contains(&scope.1)
    }
}


#[derive(Clone, Debug)]
pub enum SymbolicPlace {
    Cell(CellId),
    ArrayView { source: Box<SymbolicPlace>, generation: super::ArrayInstance },
    Raw { allocation: CellId, offset: super::RawByteAddress },
    /// An ordinary literal's immutable static backing, not an allocator
    /// transaction. The Arc retains only actually shared observations.
    StaticUtf8 { text: Arc<str>, offset: super::RawByteAddress },
    Field { source: Box<SymbolicPlace>, owner: SemanticNominalId, name: String },
    Unbound(SemanticStorageFact),
    Index { source: Box<SymbolicPlace>, index: ArrayIndex },
    Payload { source: Box<SymbolicPlace>, owner: SemanticNominalId, tag: u32, position: usize },
}

/// A current runtime-array generation backed by an actual raw allocation.
/// It does not own an independent copy of any bytes.
#[derive(Clone, Debug)]
pub struct ReboundArray {
    region: Option<super::state::RegionLifetime>,
    generation: super::ArrayInstance,
    extent: ArrayIndex,
    element: SemanticType,
    layout: super::super::ScalarLayout,
    allocation: CellId,
    address: super::RawByteAddress,
    release: Option<SelectedCallee>,
}

/// An invalidated binding has no observable value or raw backing. The
/// retained allocator callback is only for a new valid rebind of this slot.
#[derive(Clone, Debug)]
pub struct InvalidatedArray {
    region: Option<super::state::RegionLifetime>,
    element: SemanticType,
    release: Option<SelectedCallee>,
}

/// Checked storage backed by an allocation's real byte history. The
/// binding cell keeps this descriptor, not a second copy of the object.
#[derive(Clone, Debug)]
pub struct BackedStorage {
    region: Option<super::state::RegionLifetime>,
    generation: ArrayInstance,
    allocation: CellId,
    address: super::RawByteAddress,
    ty: SemanticType,
    layout: super::super::ScalarLayout,
    release: Option<SelectedCallee>,
}

impl BackedStorage {
    fn raw(&self) -> SymbolicPlace {
        SymbolicPlace::Raw { allocation: self.allocation.clone(), offset: self.address.clone() }
    }
}

#[derive(Clone)]
enum ReleasedDescriptor {
    Array { cell: CellId, generation: super::ArrayInstance },
    Object { cell: CellId, binding: Arc<BackedStorage> },
    Subplace { generation: ArrayInstance },
}

impl ReleasedDescriptor {
    fn generation(&self) -> &ArrayInstance {
        match self {
            Self::Array { generation, .. } | Self::Subplace { generation } => generation,
            Self::Object { binding, .. } => &binding.generation,
        }
    }

    fn current<'a>(&self, memory: &'a Memory<Value>) -> Option<&CellId> {
        match self {
            Self::Array { cell, generation } => matches!(initialized_cell(cell, memory),
                Some(Value::ReboundArray(array)) if &array.generation == generation).then_some(cell),
            Self::Object { cell, binding } => matches!(initialized_cell(cell, memory),
                Some(Value::BackedStorage(current)) if Arc::ptr_eq(current, binding)).then_some(cell),
            Self::Subplace { .. } => None, // never release the parent binding
        }
    }
}

/// A selected generic invocation remains direct only after applying the
/// caller's real binders to every parameter of this exact instance.
fn selected_exact_nominal_repeat(
    selector: &SemanticInvocationTarget, callee: &SemanticInstanceId, caller_arguments: &[SemanticType],
) -> bool {
    match selector {
        SemanticInvocationTarget::Instance(original) => original == callee,
        SemanticInvocationTarget::Template { target, arguments } if target == &callee.template =>
            arguments.len() == callee.type_arguments.len()
                && arguments.iter().zip(&callee.type_arguments).all(|(argument, actual)|
                    argument.substitute_arguments(caller_arguments).as_ref() == Some(actual)),
        _ => false,
    }
}

fn live_array_element(value: &Value) -> Option<&SemanticType> {
    match value {
        Value::SparseArray(array) => Some(&array.cells.element),
        Value::ReboundArray(array) => Some(&array.element),
        _ => None,
    }
}

fn array_generation(value: &Value) -> Option<&super::ArrayInstance> {
    match value {
        Value::SparseArray(array) => Some(&array.cells.instance),
        Value::ReboundArray(array) => Some(&array.generation),
        _ => None,
    }
}

fn projected_storage_generation(value: &Value) -> Option<&ArrayInstance> {
    match value {
        Value::BackedStorage(object) => Some(&object.generation),
        _ => array_generation(value),
    }
}

#[derive(Clone, Debug)]
pub struct SymbolicEnum {
    pub owner: SemanticNominalId,
    pub tag: u32,
    pub payload: Arc<[Value]>,
}

#[derive(Clone, Debug)]
pub struct SymbolicRecord {
    pub owner: SemanticNominalId,
    fields: Arc<BTreeMap<String, Value>>,
    packed: Option<Arc<BTreeMap<String, PackedFieldDomain>>>,
    observed_padding: Option<u128>,
}

#[derive(Clone, Debug)]
enum PackedFieldDomain {
    Boolean,
    Integer { low: num_bigint::BigInt, high: num_bigint::BigInt },
}

impl PackedFieldDomain {
    fn from_prepared(ty: &SemanticType, width: u32) -> Option<Self> {
        let SemanticType::Primitive(ty) = ty else { return None; };
        if *ty == SemanticPrimitive::Bool { return (width == 1).then_some(Self::Boolean); }
        let backing = IntegerType::from_primitive(*ty)?;
        if width == 0 || width > 128 { return None; }
        let signed = backing.low() < &num_bigint::BigInt::ZERO;
        let magnitude = num_bigint::BigInt::from(1) << (width - u32::from(signed));
        let low = if signed { -&magnitude } else { num_bigint::BigInt::ZERO };
        let high = magnitude - 1_u8;
        (&low >= backing.low() && &high <= backing.high()).then_some(Self::Integer { low, high })
    }

    fn guard(&self, value: &Value) -> Option<Condition> {
        match self {
            Self::Boolean => value.as_bool().map(|_| Condition::Constant(true)),
            Self::Integer { low, high } => {
                let value = super::pure::as_difference(value)?;
                Some(Condition::And(
                    Box::new(Condition::Compare(value.translate(-low), Relation::Ge)),
                    Box::new(Condition::Compare(value.translate(-high), Relation::Le)),
                ))
            }
        }
    }
}

fn packed_domains(fields: &[super::super::SemanticField], packed: bool)
    -> Option<Option<Arc<BTreeMap<String, PackedFieldDomain>>>>
{
    if !packed { return fields.iter().all(|field| field.bits.is_none()).then_some(None); }
    fields.iter().map(|field| Some((field.name.clone(),
        PackedFieldDomain::from_prepared(&field.ty, field.bits?.width)?)))
        .collect::<Option<BTreeMap<_, _>>>()
        .map(|domains| Some(Arc::new(domains)))
}

impl PathCondition {
    /// Project the freshly generated leaves of a typed record or enum
    /// alternative. The caller still joins the distinct nominal branches.
    /// Sparse arrays require their cell constraints and are not products
    /// of the handful of indices that happened to be observed.
    pub fn project_product_input_out(&self, value: &Value) -> Option<Self> {
        let mut path = self.clone();
        let mut leaves = vec![value];
        while let Some(value) = leaves.pop() {
            match value {
                Value::Unit => (),
                Value::Record(record) => leaves.extend(record.fields.values()),
                Value::Enumeration(row) => leaves.extend(row.payload.iter()),
                _ => path = path.project_input_out(value)?,
            }
        }
        Some(path)
    }

    /// Condition selecting identical observed scalar values. A strong
    /// aggregate identity may return true; unknown aggregate alternatives
    /// remain unresolved rather than collapsing a larger state space.
    pub fn observed_equality_condition(&self, left: &Value, right: &Value) -> Option<Condition> {
        use Value::*;
        match (left, right) {
            (left, right) if matches!((left, right), (Bool(_), Bool(_)))
                || left.is_integer() && right.is_integer() =>
            {
                let op = if matches!(left, Bool(_)) { PureOp::CompareBooleans(Relation::Eq) }
                    else { PureOp::CompareIntegers(Relation::Eq) };
                let partition = op.transfer(self, &[left.clone(), right.clone()])?;
                match partition.values.as_slice() { [(_, Bool(test))] => Some(test.clone()), _ => None }
            }
            (left, right) if FiniteOrder::of(left).is_some() && FiniteOrder::of(right).is_some() => {
                FiniteOrder::same_representation(self, left, right)
            }
            (ArtifactId(left), ArtifactId(right)) => Some(Condition::Constant(left == right)),
            (Place(left), Place(right)) => left.observed_address_identity(right, self),
            (OpaqueRawPointer(_), Null | OpaqueRawPointer(_) | Place(_))
            | (Null | Place(_), OpaqueRawPointer(_))
            | (OpaqueCheckedReference(_), Null | OpaqueCheckedReference(_) | Place(_))
            | (Null | Place(_), OpaqueCheckedReference(_)) => {
                let rows = PureOp::ComparePointers(Relation::Eq).transfer(self, &[left.clone(), right.clone()])?;
                match rows.values.as_slice() { [(_, Bool(test))] => Some(test.clone()), _ => None }
            }
            _ => self.same_observed_value(left, right).then_some(Condition::Constant(true)),
        }
    }

    /// Strong bit/value identity in one known path cell. This is deliberately
    /// not language equality (+0 and -0 are distinct), and cannot pair calls,
    /// certify pointer freshness, or match memory versions.
    pub fn same_observed_value(&self, left: &Value, right: &Value) -> bool {
        let mut operands = vec![(left, right)];
        let entails = |op: PureOp, l: &Value, r: &Value| op.transfer(self, &[l.clone(), r.clone()])
            .is_some_and(|rows| matches!(&rows.values[..], [(path, Value::Bool(term))]
                if path.fact(term) == ConditionFact::AlwaysTrue));
        while let Some((left, right)) = operands.pop() {
            use Value::*;
            match (left, right) {
                (Unit, Unit) | (Null, Null) | (GlobalRegion, GlobalRegion) => (),
                (Parametric { parameter: ty, origin: a }, Parametric { parameter: other, origin: b })
                    if ty == other && a == b => (),
                (OpaqueRawPointer(_), Null | OpaqueRawPointer(_) | Place(_))
                | (Null | Place(_), OpaqueRawPointer(_))
                | (OpaqueCheckedReference(_), Null | OpaqueCheckedReference(_) | Place(_))
                | (Null | Place(_), OpaqueCheckedReference(_))
                    if entails(PureOp::ComparePointers(Relation::Eq), left, right) => (),
                (Text(left), Text(right)) if Arc::ptr_eq(left, right) => (),
                (ArtifactId(left), ArtifactId(right)) if left == right => (),
                (Bool(_), Bool(_)) if entails(PureOp::CompareBooleans(Relation::Eq), left, right) => (),
                (left, right) if left.is_integer() && right.is_integer()
                    && entails(PureOp::CompareIntegers(Relation::Eq), left, right) => (),
                (left, right) if FiniteOrder::of(left).is_some() && FiniteOrder::of(right).is_some() => {
                    let Some(same) = FiniteOrder::same_representation(self, left, right) else { return false; };
                    if self.fact(&same) != ConditionFact::AlwaysTrue { return false; }
                }
                (Enumeration(left), Enumeration(right)) if left.owner == right.owner && left.tag == right.tag
                    && left.payload.len() == right.payload.len() => {
                    if !Arc::ptr_eq(&left.payload, &right.payload) {
                        operands.extend(left.payload.iter().zip(right.payload.iter()));
                    }
                }
                (Record(left), Record(right)) if left.owner == right.owner && left.fields.len() == right.fields.len() => {
                    if !Arc::ptr_eq(&left.fields, &right.fields) {
                        // Visible values alone cannot establish equality
                        // of unknown backing/padding bits.
                        if (left.packed.is_some() || right.packed.is_some())
                            && (left.observed_padding.is_none() || left.observed_padding != right.observed_padding)
                        { return false; }
                        for ((l_key, l), (r_key, r)) in left.fields.iter().zip(right.fields.iter()) {
                            if l_key != r_key { return false; }
                            operands.push((l, r));
                        }
                    }
                }
                (Array(left), Array(right)) if left.same_snapshot(right) => (),
                (SparseArray(left), SparseArray(right)) if left.cells.same_snapshot(&right.cells)
                    && left.extent.condition(self, &right.extent, Relation::Eq)
                        .is_some_and(|same| self.fact(&same) == ConditionFact::AlwaysTrue) => (),
                (Callable(left), Callable(right)) if left == right => (),
                (OpaqueCallable(left), OpaqueCallable(right)) if left == right => (),
                (Closure(left), Closure(right)) if left.target == right.target => (),
                (Place(left), Place(right)) if left.same_observed_address(right, self) => (),
                (AnalysisRecord(left), AnalysisRecord(right)) if Arc::ptr_eq(left, right) => (),
                (AnalysisList(left), AnalysisList(right)) if Arc::ptr_eq(left, right) => (),
                _ => return false,
            }
        }
        true
    }
}

impl SymbolicRecord {
    pub(super) fn ordinary(owner: SemanticNominalId, fields: BTreeMap<String, Value>) -> Self {
        Self { owner, fields: Arc::new(fields), packed: None, observed_padding: None }
    }

    pub fn field(&self, owner: &SemanticNominalId, name: &str) -> Option<&Value> {
        if &self.owner != owner { return None; }
        self.fields.get(name)
    }

    fn replace(&self, owner: &SemanticNominalId, name: &str, value: Value, path: &PathCondition) -> Option<Self> {
        self.field(owner, name)?;
        if let Some(domains) = &self.packed {
            if path.fact(&domains.get(name)?.guard(&value)?) != ConditionFact::AlwaysTrue { return None; }
        }
        let mut next = self.clone();
        *Arc::make_mut(&mut next.fields).get_mut(name)? = value;
        Some(next)
    }
}

impl SymbolicPlace {
    pub(super) fn has_address(&self) -> bool {
        match self {
            Self::Cell(_) => true,
            // Existence of the base address alone does not close a
            // projection through a potentially out-of-extent index.
            Self::Raw { .. } => true,
            Self::StaticUtf8 { text, .. } => !text.is_empty(),
            Self::Field { source, .. } | Self::Payload { source, .. } | Self::ArrayView { source, .. } =>
                source.has_address(),
            Self::Index { .. } | Self::Unbound(_) => false,
        }
    }

    /// Only positive identity facts. Two different projections may still
    /// share a machine address and must not be proven unequal on syntax.
    /// A proved match means the same logical address lane, not merely
    /// membership in one alias set. The inverse is not a disjointness fact:
    /// different nominal fields or zero-sized elements can share an address.
    pub(super) fn same_observed_address(&self, other: &Self, path: &PathCondition) -> bool {
        self.observed_address_identity(other, path)
            .is_some_and(|condition| path.fact(&condition) == ConditionFact::AlwaysTrue)
    }

    fn observed_address_identity(&self, other: &Self, path: &PathCondition) -> Option<Condition> {
        let mut compared = Some((self, other));
        let mut conditions = Vec::new();
        let raw_eq = |p: &super::RawByteAddress, q: &super::RawByteAddress| {
            if p == q { Some(Condition::Constant(true)) } else { p.compare(q, path, Relation::Eq) }
        };
        let mut record = |condition: Condition| {
            if !matches!(condition, Condition::Constant(true)) { conditions.push(condition); }
        };
        while let Some((left, right)) = compared.take() {
            match (left, right) {
                (Self::Cell(a), Self::Cell(b)) if a == b => (),
                (Self::ArrayView { source: left, generation: before },
                 Self::ArrayView { source: right, generation: after }) if before == after =>
                    compared = Some((left, right)),
                (Self::Raw { allocation: a, offset: p }, Self::Raw { allocation: b, offset: q }) if a == b =>
                    record(raw_eq(p, q)?),
                (Self::StaticUtf8 { text: a, offset: p }, Self::StaticUtf8 { text: b, offset: q })
                    if Arc::ptr_eq(a, b) => record(raw_eq(p, q)?),
                (Self::Field { source: a, owner: a_owner, name: a_name },
                 Self::Field { source: b, owner: b_owner, name: b_name })
                    if a_owner == b_owner && a_name == b_name => compared = Some((a, b)),
                (Self::Payload { source: a, owner: a_owner, tag: a_tag, position: a_slot },
                 Self::Payload { source: b, owner: b_owner, tag: b_tag, position: b_slot })
                    if a_owner == b_owner && a_tag == b_tag && a_slot == b_slot => compared = Some((a, b)),
                (Self::Index { source: a, index: i }, Self::Index { source: b, index: j }) => {
                    if i != j { record(i.condition(path, j, Relation::Eq)?); }
                    compared = Some((a, b));
                }
                _ => return None,
            }
        }
        Some(conditions.into_iter().reduce(|a, b| Condition::And(Box::new(a), Box::new(b)))
            .unwrap_or(Condition::Constant(true)))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OpaqueCallable {
    signature: Arc<SemanticType>,
    origin: GeneratedSymbol,
}

impl OpaqueCallable {
    pub fn signature(&self) -> &SemanticType { &self.signature }
}

#[derive(Clone, Debug)]
pub struct OpaqueCheckedReference {
    ty: SemanticType,
    origin: GeneratedSymbol,
}

impl OpaqueCheckedReference {
    pub(super) fn new(ty: &SemanticType, origin: GeneratedSymbol) -> Option<Self> {
        matches!(ty, SemanticType::CheckedReference { .. }).then(|| Self { ty: ty.clone(), origin })
    }

    pub fn ty(&self) -> &SemanticType { &self.ty }

    /// Presence is a fresh Boolean of this typed value. The positive
    /// branch is not an address, allocation epoch, or validity receipt.
    pub(super) fn presence(&self) -> Condition { Condition::Generated(self.origin.clone()) }
    pub(super) fn origin(&self) -> &GeneratedSymbol { &self.origin }
}

#[derive(Clone, Copy)]
enum ValueDomain { Supplied, Unwritten }

impl ValueDomain {
    fn sparse_array(self, instance: ArrayInstance, element: SemanticType, extent: Term) -> SparseArray {
        match self {
            Self::Supplied => SparseArray::complete_input(instance, element, extent),
            Self::Unwritten => SparseArray::unwritten(instance, element, extent),
        }
    }
}

/// A U64 layout observation of the exact same formal type and target.
/// It carries no guessed size, alignment, or interval. The scope is a
/// live type environment, not a persisted source/activation identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DependentLayout {
    scope: GeneratedSymbol,
    target: crate::ScalarTargetLayout,
    parameter: usize,
    operation: CoreOperationId,
    /// Canonical offset in the U64 wrapping arithmetic domain.
    wrapping_offset: u64,
}

impl DependentLayout {
    fn same_type_and_target(&self, other: &Self) -> bool {
        self.scope == other.scope && self.target == other.target && self.parameter == other.parameter
    }

    pub(super) fn shares_observation(&self, other: &Self) -> bool {
        self.same_type_and_target(other) && self.operation == other.operation
    }

    pub(super) fn is_stride_of(&self, alignment: &Self) -> bool {
        self.same_type_and_target(alignment)
            && self.operation == CoreOperationId::SizeOf && alignment.operation == CoreOperationId::AlignOf
            && self.wrapping_offset == 0 && alignment.wrapping_offset == 0
            && super::super::layout::typed_stride_is_alignment_multiple(self.target)
    }

    pub(super) fn wrapping_add(&self, delta: u64, subtract: bool) -> Self {
        Self {
            wrapping_offset: if subtract { self.wrapping_offset.wrapping_sub(delta) }
                else { self.wrapping_offset.wrapping_add(delta) },
            ..self.clone()
        }
    }

    pub(super) fn wrapping_difference(&self, other: &Self) -> Option<u64> {
        self.shares_observation(other)
            .then(|| self.wrapping_offset.wrapping_sub(other.wrapping_offset))
    }

    pub(super) fn clears_its_alignment_bit_with(&self, previous: &Self) -> bool {
        self.shares_observation(previous) && self.operation == CoreOperationId::AlignOf
            && self.wrapping_offset == 0 && previous.wrapping_offset == u64::MAX
            && super::super::layout::ordinary_abi_alignment_limit(self.target).is_some()
    }

    /// Universal bounds of the live layout query, never a chosen
    /// concrete size or a guessed alignment for the type parameter.
    pub(super) fn comparison_bounds(&self) -> super::IntegerBounds {
        let original_alignment = self.operation == CoreOperationId::AlignOf && self.wrapping_offset == 0;
        let alignment_limit = original_alignment.then(||
            super::super::layout::ordinary_abi_alignment_limit(self.target)).flatten();
        super::IntegerBounds {
            low: Some(num_bigint::BigInt::from(u64::from(alignment_limit.is_some()))),
            high: Some(num_bigint::BigInt::from(alignment_limit.unwrap_or(u64::MAX))),
        }
    }
}

impl Value {
    /// Recognition of an integer observation without exposing its internal
    /// term representation to a Proof or Build consumer.
    pub fn is_integer(&self) -> bool {
        matches!(self, Self::Integer(_) | Self::IntegerDifference(_) | Self::IntegerQuotient(_) | Self::IntegerProduct(_) | Self::ReciprocalQuotient(_) | Self::DivisorRemainder(_) | Self::DivisorMultiple(_) | Self::MachineResidue(_) | Self::ScaledInteger(_) | Self::DependentLayout(_) | Self::FloatIntegerProjection(_))
    }

    pub fn input_bool(input: BooleanInput) -> Self { Self::Bool(Condition::Input(input)) }
    pub fn as_bool(&self) -> Option<&Condition> {
        match self { Self::Bool(value) => Some(value), _ => None }
    }
}

/// A check-only parameter can be observed lazily on the exact path where
/// Prepare reaches its read or address. Runtime call arguments remain Ready.
#[derive(Clone, Debug)]
pub enum RegionInput {
    Ready(Value),
    Demand(usize),
}

impl RegionInput {
    fn ready(&self) -> Option<&Value> {
        match self { Self::Ready(value) => Some(value), Self::Demand(_) => None }
    }
}

pub struct RegionDemand<'a> {
    pub input: usize,
    pub root: &'a Root,
    pub point: Point,
    pub path: &'a PathCondition,
    pub memory: &'a Memory<Value>,
    pub observations: &'a PlaceObservations,
    lexical: LexicalInputs<'a>,
    reader: Option<LexicalInputs<'a>>,
}

impl RegionDemand<'_> {
    /// Observe a value already present in the exact originating lexical
    /// frame; neither an unresolved key nor a missing cell is invented.
    pub fn ready_local(&self, slot: &SemanticLocalSlot) -> Option<&Value> {
        if let Some(cell) = self.lexical.locals.get(slot) {
            return initialized_cell(cell, self.memory);
        }
        let SemanticLocalSlot::Parameter { position } = slot else { return None; };
        self.lexical.arguments.get(*position)?.ready()
    }

    pub fn ready_local_place(&self, slot: &SemanticLocalSlot) -> Option<SymbolicPlace> {
        let cell = self.lexical.locals.get(slot)?;
        let observed = self.memory.observe(cell)?;
        (!matches!(observed.state, CellState::Released)).then(|| SymbolicPlace::Cell(cell.clone()))
    }

    /// Borrow the original typed lexical storage or its observed Ready
    /// formal value. A capture never changes the origin of a deferred key.
    fn captured_input(&self, origin: &SemanticCaptureFact) -> Option<CapturedCell> {
        // A deferred slot owns the original resolver authority. Its
        // actual reader may be a distinct closure with a different capture
        // owner. Equal structural owner alone cannot identify an activation.
        let lexical = self.reader.as_ref()
            .filter(|reader| reader.owner == &origin.owner && reader.owner != self.lexical.owner)
            .unwrap_or(&self.lexical);
        let cell = match &origin.storage {
            SemanticStorageFact::Local(slot) if &origin.owner == lexical.owner => {
                let input = match slot {
                    SemanticLocalSlot::Parameter { position } => lexical.arguments.get(*position),
                    _ => None,
                };
                let Some(cell) = lexical.locals.get(slot) else {
                    return Some(CapturedCell { origin: origin.clone(),
                        source: CaptureSource::ObservedFormal(input?.ready()?.clone()) });
                };
                let deferred = match input {
                    Some(RegionInput::Demand(key)) => Some(lexical.retain(*key)),
                    _ => None,
                };
                CaptureSource::Cell { cell: cell.clone(), deferred }
            }
            SemanticStorageFact::Module(symbol) => CaptureSource::Cell {
                cell: self.observations.modules.get(symbol)?.clone(), deferred: None,
            },
            SemanticStorageFact::Local(_) => lexical.captures.iter()
                .find(|capture| &capture.origin == origin)?.source.clone(),
            SemanticStorageFact::Capture { slot } if &origin.owner == lexical.owner =>
                lexical.captures.get(*slot)?.source.clone(),
            _ => return None,
        };
        if let CaptureSource::Cell { cell, .. } = &cell {
            if matches!(self.memory.observe(cell)?.state, CellState::Released) { return None; }
        }
        Some(CapturedCell { origin: origin.clone(), source: cell })
    }
}

pub struct RegionObservedOperand<'a> {
    pub role: Role,
    pub node: Node,
    pub ty: Option<SemanticType>,
    /// Absent when this operand was not evaluated (e.g. a short circuit).
    pub values: Option<&'a [Value]>,
}

pub struct RegionOperandObservation<'a> {
    pub id: &'a OperandObservationId,
    pub root: &'a Root,
    pub occurrence: usize,
    pub activation: Option<&'a ActivationId>,
    pub path: &'a PathCondition,
    pub trace: &'a PathTrace,
    pub memory: &'a Memory<Value>,
    pub operands: Vec<RegionObservedOperand<'a>>,
    pub outputs: &'a [Value],
}

/// Observation of a particular entered match case, after the selected
/// payload slots were installed in that frame. It carries no new facts
/// and does not re-observe the source place.
pub struct RegionMatchObservation<'a> {
    pub id: &'a OperandObservationId,
    pub root: &'a Root,
    pub edge: SemanticFlowEdge,
    pub owner: &'a SemanticNominalId,
    pub tag: u32,
    pub source: Option<&'a SymbolicPlace>,
    pub bindings: &'a [(SemanticLocalSlot, CellId)],
    pub activation: Option<&'a ActivationId>,
    pub path: &'a PathCondition,
    pub trace: &'a PathTrace,
    pub memory: &'a Memory<Value>,
    pub observations: &'a PlaceObservations,
}

pub struct RegionInputOutcome {
    pub path: PathCondition,
    pub value: Value,
    pub observations: PlaceObservations,
}

/// The proof observer may refine individual returning rows, never their
/// runtime outputs or memory. Each partition must preserve every state to
/// which the verified proof was not applied (for example outside `where`).
pub struct ReturnRefinement {
    pub return_row: usize,
    pub partitions: Vec<ReturnFacts>,
}

pub struct ReturnFacts {
    pub path: PathCondition,
    pub observations: PlaceObservations,
}

/// Identity of the exact typed call in the prepared (comment-independent)
/// executable view. The source provider maps it to its original CST.
pub struct PreparedSourceSite<'a> {
    pub root: &'a Root,
    pub occurrence: usize,
    pub canonical: &'a wosy_syntax::SourceSpan,
}

pub struct StaticSourceMetadata {
    pub original: wosy_syntax::SourceSpan,
    pub ast_selector: String,
    pub language_version: String,
    pub file_hash: String,
    pub line: String,
}

impl StaticSourceMetadata {
    fn into_value(self) -> Value {
        let text = |source: String| AnalysisOperand {
            ty: SemanticType::Primitive(SemanticPrimitive::Unit), value: Value::Text(Arc::from(source)),
        };
        let number = |number: u32| AnalysisOperand {
            ty: SemanticType::Primitive(SemanticPrimitive::U32), value: Value::Integer(Term::constant(number)),
        };
        let span = Value::AnalysisRecord(Arc::new(BTreeMap::from([
            ("start".into(), number(self.original.range.start)), ("end".into(), number(self.original.range.end)),
        ])));
        Value::AnalysisRecord(Arc::new(BTreeMap::from([
            ("pkg".into(), text(self.original.source.package)),
            ("path".into(), text(self.original.source.path)),
            ("span".into(), AnalysisOperand { ty: SemanticType::Primitive(SemanticPrimitive::Unit), value: span }),
            ("ast_selector".into(), text(self.ast_selector)),
            ("language_version".into(), text(self.language_version)),
            ("file_hash".into(), text(self.file_hash)),
            ("line".into(), text(self.line)),
        ])))
    }
}

pub trait RegionInputs {
    fn demand(
        &mut self, evaluator: &mut PreparedExecution<'_>, demand: RegionDemand<'_>, ids: &mut EvaluationIds,
    ) -> Option<Vec<RegionInputOutcome>>;

    /// Supplies current original bytes and language authority from the
    /// exact prepared revision. Missing metadata cannot invent a verdict.
    fn compile_parameter(&mut self, _: CompileParameterSite<'_>) -> Option<CompileParameterSelection> { None }

    /// Receipts must come from an ordinary runtime compilation observation
    /// for this job's selected profile and configuration, never from this
    /// checker on the strength of its own assumptions or proofs.
    fn compiled_parameter_default(&mut self, _: CompileParameterDefaultSite<'_>)
        -> Option<CompiledParameterDefaultReceipt> { None }

    fn source_metadata(&mut self, _: PreparedSourceSite<'_>) -> Option<StaticSourceMetadata> { None }

    /// Reception of the host-selected logical name for the actual main
    /// corridor, cleared before any arbitrary package root. This does not
    /// assign an artifact to unrelated observations or resolve a source.
    fn set_target_artifact_scope(&mut self, _: Option<&str>) {}

    /// The actual selected artifact's logical name. A project-only Check
    /// without a named variant must not fabricate a current artifact.
    fn current_artifact(&mut self, _: PreparedSourceSite<'_>) -> Option<Arc<str>> { None }

    fn wants_operand_observation(&self, _: &Root, _: usize) -> bool { false }

    /// Called after the authored operation has already produced its outputs.
    /// This observer can record the same values; it cannot replace them.
    fn observe_operands(&mut self, _: RegionOperandObservation<'_>) {}

    fn wants_match_observation(&self, _: &Root, _: usize) -> bool { false }

    /// Observe only a feasible, chosen case with all prepared bindings
    /// already installed. This callback cannot select an alternative case.
    fn observe_match(&mut self, _: RegionMatchObservation<'_>) {}

    /// Proof diagnostics share the compiler source/label protocol. A
    /// resolver that only supplies values cannot declare proof coverage.
    fn check_diagnostics(&self) -> &[crate::Diagnostic] { &[] }

    fn has_open_check_obligations(&self) -> bool { true }

    /// A genuinely parametric root is not a concrete proof instance.
    /// The observer must establish absence or closure of its attached
    /// proof obligations for this exact root context before Check success.
    fn parametric_proof_obligations_closed(&self, _: &RootCall) -> bool { false }

    /// An authored parametric child still has its own call identity, and
    /// may attach a proof of the selected template, not a guessed instance.
    fn parametric_call_proof_obligations_closed(&self, _: &ObservedCall) -> bool { false }

    /// All states of a child activation are now classified. This is before
    /// its first caller continuation is released. An open
    /// activation cannot be used as a verified summary.
    fn call_completed(
        &mut self, _: &mut PreparedExecution<'_>, _: &ExecutionPartition, _: &CallCompletion, _: &mut EvaluationIds,
    ) -> Vec<ReturnRefinement> { Vec::new() }

    /// An exact, mechanically checked recursive summary does not prove
    /// separately declared function proofs. The observer must account for
    /// every relevant declaration before sibling activations can be elided.
    fn permits_exact_cycle_summary(&self, _: &[SemanticTemplateId]) -> bool { false }

    /// Mechanical nonreturn does not assert any proof conclusion and has no
    /// continuation to refine. An observer can allow it while still forbidding
    /// returning summaries for the same group.
    fn permits_proven_nonreturn(&self, group: &[SemanticTemplateId]) -> bool {
        self.permits_exact_cycle_summary(group)
    }
    /// Must exclude proof declarations on both the selected original binding
    /// and the actual body. The mechanically proved family cannot silently
    /// bypass proof-visible activations.
    fn permits_exact_generator(&self, _: &SemanticInstanceId, _: &SemanticInvocationTarget) -> bool { false }


    /// Covers independently declared proof obligations on an already
    /// mechanically certified cycle; it cannot introduce a return value or
    /// change which terminating and returning cases the model certified.
    fn permits_proved_cycle(
        &mut self, _: &mut PreparedExecution<'_>, _: &ExecutionPartition, _: &DeferredCycle,
        _: &ExactCycleCertificate, _: &mut EvaluationIds,
    ) -> bool { false }

    /// Invoked only by the proof-context runner and only after mechanical
    /// purity of the cycle's typed body has been established. The resolver
    /// owns applicability, descent, and induction authority.
    fn conditional_cycle(
        &mut self, _: &mut PreparedExecution<'_>, _: &ExecutionPartition, _: &DeferredCycle,
        _: &ConditionalReturnSeed, _: &mut EvaluationIds,
    ) -> Option<Vec<ReturnFacts>> { None }

    /// End of an ordinary callable analyzed as a root, including functions
    /// with no execution call sites. No artificial caller is supplied.
    fn root_completed(
        &mut self, _: &mut PreparedExecution<'_>, _: &ExecutionPartition, _: &RootCall, _: &mut EvaluationIds,
    ) {}
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum EvalPurpose {
    Check,
    ParametricRoot,
    SummaryProbe,
    RuntimeObservation,
    SnapshotObservation,
    StaticParameter,
    IndependentStaticParameter,
    ProofConditioned,
}

impl EvalPurpose {
    fn observes_snapshot(self) -> bool {
        self == Self::SnapshotObservation || self.static_parameter()
    }

    fn erases_analysis_contracts(self) -> bool {
        self == Self::RuntimeObservation || self.static_parameter()
    }

    pub(super) fn erased_contract_continuation(self, operation: CoreOperationId, ordinal: usize) -> Option<Point> {
        (self.erases_analysis_contracts() && matches!(operation, CoreOperationId::Require | CoreOperationId::Narrow))
            .then_some(Point::Leave(Node::Expression(ordinal)))
    }

    fn static_parameter(self) -> bool {
        matches!(self, Self::StaticParameter | Self::IndependentStaticParameter)
    }
}

pub(super) struct NoDemands;

enum ProofReadMode<'a, 'r> {
    Ordinary,
    Entry(&'a mut ProofEntryReads<'r>),
    Rewrite(&'a mut rewrite_observation::EqualityObserver),
    RewriteHole(&'a Value),
}

/// Only a term bound to a real returning activation can service an entry
/// observation. A dead operand never requests its old expression.
struct ProofEntryReads<'a> {
    owner: &'a crate::PreparedProofInstance,
    outer_term: usize,
    activation: &'a CallActivation<Value, ()>,
    entry: &'a PlaceObservations,
    universals: &'a [Value],
    trace: &'a PathTrace,
}

/// Eligibility, not interpretation: evaluation/partiality belongs to the
/// existing prepared region, even for arithmetic over constants.
fn scalar_snapshot_expression(node: &crate::ProofTypedNode) -> bool {
    use crate::{PreparedProofInput as Input, ProofTypedForm as Form, ScalarType as T};
    if !matches!(node.ty, Some(T::Bool | T::Char | T::I8 | T::I16 | T::I32 | T::I64 | T::I128
        | T::U8 | T::U16 | T::U32 | T::U64 | T::U128 | T::F32 | T::F64)) { return false; }
    match &node.form {
        Form::Bound(Input::CallInput(_) | Input::Universal(_)) | Form::Constant(_) => true,
        // Read one scalar in the captured input array, not the array
        // itself as a supposedly frozen value. The prepared index operation
        // supplies its own bounds, storage and initial-cell observations.
        Form::Index { array, index } =>
            matches!(array.form, Form::Bound(Input::CallInput(_))) &&
            matches!(array.ty, Some(T::Array { .. } | T::RuntimeArray { .. })) &&
            scalar_snapshot_expression(index),
        Form::Dereference { pointer, raw_explicit: false } =>
            matches!(pointer.form, Form::Bound(Input::CallInput(_))) && matches!(pointer.ty, Some(T::CheckedReference { .. })),
        Form::Apply { operation: Op::Unary(UnaryOperator::LogicalNot), operands } =>
            matches!(operands.as_slice(), [arg] if scalar_snapshot_expression(arg)),
        Form::Apply { operation: Op::Binary(Bin::Equal | Bin::NotEqual | Bin::Less | Bin::LessEqual
            | Bin::Greater | Bin::GreaterEqual | Bin::And | Bin::Or), operands }
        | Form::Core { operation: CoreOperationId::DivTrunc | CoreOperationId::Rem | CoreOperationId::AddWrapping
            | CoreOperationId::SubWrapping | CoreOperationId::MulWrapping, operands, .. } =>
            matches!(operands.as_slice(), [a, b] if scalar_snapshot_expression(a) && scalar_snapshot_expression(b)),
        _ => false,
    }
}

impl RegionInputs for ProofEntryReads<'_> {
    fn demand(&mut self, eval: &mut PreparedExecution<'_>, at: RegionDemand<'_>, ids: &mut EvaluationIds)
        -> Option<Vec<RegionInputOutcome>>
    {
        use crate::{PreparedProofInput as Input, ProofLogicalBinding};
        let binding = self.owner.binding();
        let outer = binding.region_ordinal(self.outer_term);
        if self.owner.address(outer).as_ref() != Some(at.root) || at.lexical.owner != at.root
            || at.reader.is_some() || !self.activation.entry_path.covers(at.path)
        { return None; }
        let Input::Logical(ProofLogicalBinding::Entry { expression }) =
            self.owner.region(outer)?.parameters.get(at.input)? else { return None; };
        // The selected operand must itself be a snapshot read, not a call,
        // raw access, assignment, atomic operation, or nested logical demand.
        let operand = binding.terms.get(*expression)?;
        // A memory-backed array/aggregate is not a frozen value just
        // because its backing identity can be transported to the exit.
        use crate::ScalarType as T;
        if !matches!(operand.ty, T::Bool | T::Char | T::I8 | T::I16 | T::I32 | T::I64 | T::I128
            | T::U8 | T::U16 | T::U32 | T::U64 | T::U128 | T::F32 | T::F64) { return None; }
        if !scalar_snapshot_expression(&operand.graph) { return None; }
        let obs = self.entry.merge_initial_observations(at.observations)?;
        let SemanticLookup::Found(read) = eval.partition_bound_proof_region(self.owner, *expression,
            &self.activation.arguments, None, self.universals, None, at.path.clone(),
            self.activation.entry_memory(), obs, self.trace.clone(), ids) else { return None; };
        if !read.calls.is_empty() || !read.pending.is_empty() || !read.terminal_paths.is_empty() || !read.contract_failures.is_empty()
            || !read.observation_effects.is_empty() || !read.parameter_diagnostics.is_empty()
            || !read.narrow_discards.is_empty() || !read.deferred_cycles.is_empty() || !read.conditional_returns.is_empty()
        { return None; }
        let mut outcomes = Vec::new();
        for row in read.returns {
            if !at.path.covers(&row.path) { return None; }
            let [value] = <[_; 1]>::try_from(row.outputs).ok()?;
            outcomes.push(RegionInputOutcome { value, path: row.path,
                observations: at.observations.merge_initial_observations(&row.observations)? });
        }
        at.path.uncovered_by(outcomes.iter().map(|row| &row.path)).is_empty().then_some(outcomes)
    }
}

impl RegionInputs for NoDemands {
    fn demand(
        &mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds,
    ) -> Option<Vec<RegionInputOutcome>> { None }
}

/// A default may receive the same already-authenticated compile options
/// as the target, not an observational proof result or a demanded runtime
/// input. Ordinary closures and read-only helpers use the shared engine.
struct StaticParameterInputs<'a> {
    host: &'a mut dyn RegionInputs,
    has_artifact: bool,
}

impl RegionInputs for StaticParameterInputs<'_> {
    fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
        -> Option<Vec<RegionInputOutcome>> { None }

    fn compile_parameter(&mut self, site: CompileParameterSite<'_>) -> Option<CompileParameterSelection> {
        self.host.compile_parameter(site)
    }

    fn source_metadata(&mut self, site: PreparedSourceSite<'_>) -> Option<StaticSourceMetadata> {
        self.host.source_metadata(site)
    }

    fn current_artifact(&mut self, site: PreparedSourceSite<'_>) -> Option<Arc<str>> {
        self.has_artifact.then(|| self.host.current_artifact(site)).flatten()
    }
}

pub(super) fn ready_inputs(values: &[Value]) -> Arc<[RegionInput]> {
    values.iter().cloned().map(RegionInput::Ready).collect()
}

#[derive(Clone)]
enum Selected {
    IntegerMode { target: SemanticInstanceId, outputs: Vec<SemanticType> },
    Concrete { callee: SelectedCallee, selector: SemanticInvocationTarget, outputs: Vec<SemanticType> },
    External { symbol: SemanticSymbolId, link: SemanticExternLink, inputs: Vec<SemanticType>, outputs: Vec<SemanticType> },
    Core { operation: CoreOperationId, ty: SemanticType, inputs: Vec<SemanticType>, type_arguments: Vec<SemanticType> },
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum AllocatorSlot {
    Binding { block: usize, item: usize },
    Field { value: usize, literal: usize, position: usize, operand: usize },
}

#[derive(Clone)]
enum Resume {
    Call { occurrence: usize, activation: ActivationId },
    Compound { site: SemanticAssignmentSite, lane: usize, activation: ActivationId },
    Allocation { slot: AllocatorSlot, resume: Point, activation: ActivationId, region: RegionAcquisition },
    CheckedAccess { occurrence: usize, resume: Point, activation: ActivationId },
    Initialization { resume: Point },
}

/// An exact index result obtained from independent Build observation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RuntimeIndexRelation { Same, Distinct, Unknown }

/// Evidence for one exact sequence of edges in one real activation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RuntimeCorridorEvidence { Observed, Impossible, Unknown }

#[derive(Clone, Default)]
struct CorridorFrame {
    previous: Option<Point>,
    prefixes: Vec<usize>,
}

impl CorridorFrame {
    fn visit(&mut self, start: Point, expected: &[SemanticFlowEdge], point: Point) -> bool {
        let previous = self.previous.replace(point);
        let mut completed = false;
        self.prefixes.retain_mut(|accepted| {
            let edge = expected[*accepted];
            if previous != Some(edge.from) || point != edge.to { return false; }
            *accepted += 1;
            if *accepted == expected.len() { completed = true; return false; }
            true
        });
        if point == start { self.prefixes.push(0); }
        completed
    }
}

struct IndexRequest {
    at: Point,
    operands: [IndexOperand; 2],
}

enum RuntimeProbe<'p> {
    Index(IndexRequest, &'p mut Option<RuntimeIndexRelation>),
    SingletonIndex { at: Point, captured: (Point, Node), observed: &'p mut SingletonIndex },
    CallContinuations { desired: &'p HashSet<Point>, reached: &'p mut HashSet<Point> },
    Corridor { start: Point, edges: &'p [SemanticFlowEdge], reached: &'p mut bool },
}

enum IndexOperand {
    Capture(Point, Node),
    Literal(Term),
}

#[derive(Clone, Default)]
enum FrozenIndex {
    #[default]
    NotReached,
    Captured(Value),
    Ambiguous,
}

impl FrozenIndex {
    fn record(&mut self, value: Option<&Value>) {
        *self = match (&*self, value) {
            (Self::NotReached, Some(value)) if value.is_integer() =>
                Self::Captured(value.clone()),
            _ => Self::Ambiguous,
        };
    }

    fn value(&self) -> Option<&Value> {
        match self { Self::Captured(value) => Some(value), _ => None }
    }
}

#[derive(Default)]
enum SingletonIndex {
    #[default]
    NoArrival,
    Exact(num_bigint::BigInt),
    Unknown,
}

impl SingletonIndex {
    fn observe(&mut self, current: Option<num_bigint::BigInt>) {
        match (&*self, current) {
            (Self::NoArrival, Some(value)) => *self = Self::Exact(value),
            (Self::Exact(before), Some(value)) if before == &value => (),
            _ => *self = Self::Unknown,
        }
    }
}

struct GenerationInputs {
    factory: SelectedCallee,
    selector: SemanticInvocationTarget,
    element: SemanticType,
    extent: ArrayIndex,
}

#[derive(Clone)]
struct Generation {
    factory: SelectedCallee,
    selector: SemanticInvocationTarget,
    element: SemanticType,
    array: SparseArray,
    next: u64,
    count: u64,
}

/// Only one staging point is live per frame: an assignment's nested
/// expressions all finish before its own previous-value stage.
#[derive(Clone)]
struct FrozenAssignment {
    site: SemanticAssignmentSite,
    installs: Vec<(SymbolicPlace, Value)>,
    destinations: Vec<usize>,
    previous: Vec<Value>,
    compound: bool,
    completed_lanes: usize,
}

#[derive(Clone)]
struct RawArrayInitialization {
    view: ReboundArray,
    payload: RawArrayPayload,
}

#[derive(Clone)]
struct QualifiedWidenSource {
    memory: Memory<Value>,
    place: Option<SymbolicPlace>,
}

#[derive(Clone)]
enum RawArrayPayload {
    Literal { ty: SemanticType, layout: super::super::ScalarLayout },
    Widen { ty: SemanticType, layout: super::super::ScalarLayout },
    Generated,
}

#[derive(Clone)]
struct Frame {
    graph: Arc<ExecutionGraph>,
    instance: Option<ActivationTarget>,
    captures: Arc<[CapturedCell]>,
    has_capture_demands: bool,
    arguments: Arc<[RegionInput]>,
    demand_authority: Arc<()>,
    demand_count: usize,
    values: HashMap<Node, Vec<Value>>,
    // Named record loads retain the actual entry version. A later
    // cleanup or callback is not allowed to retroactively retarget it.
    record_reads: Arc<HashMap<usize, ObservedRecordVersion>>,
    expression_install: Option<FrozenAssignment>,
    checked_access_after: Option<Point>,
    access_requirement_satisfied: bool,
    materialized: BTreeMap<(usize, usize), bool>,
    allocator_returns: BTreeMap<AllocatorSlot, (Value, RegionAcquisition)>,
    raw_array_initializers: BTreeMap<(usize, usize), RawArrayInitialization>,
    raw_object_initializers: BTreeMap<(usize, usize), BackedStorage>,
    allocator_release: BTreeMap<AllocatorSlot, SelectedCallee>,
    qualified_array_backings: BTreeMap<usize, RawArrayInitialization>,
    qualified_array_commits: BTreeMap<usize, ArrayInstance>,
    qualified_widen_entries: BTreeMap<usize, QualifiedWidenSource>,
    release_on_return: BTreeMap<usize, ReleasedDescriptor>,
    region_close_on_return: BTreeMap<usize, super::state::RegionLifetime>,
    match_views: HashMap<usize, SymbolicEnum>,
    generations: HashMap<usize, Generation>,
    selected: HashMap<usize, Selected>,
    locals: Arc<HashMap<SemanticLocalSlot, CellId>>,
    contracts: HashMap<usize, (Contract, SavedContractEntry)>,
    returns_to: Option<Resume>,
    frozen_indices: [FrozenIndex; 2],
    corridor: Option<Box<CorridorFrame>>,
}

impl Frame {
    fn new(graph: Arc<ExecutionGraph>, arguments: Arc<[RegionInput]>, returns_to: Option<Resume>, demand_authority: Arc<()>) -> Self {
        let demand_count = arguments.iter().filter(|input| matches!(input, RegionInput::Demand(_))).count();
        Self { graph, instance: None, captures: Arc::from([]), has_capture_demands: false, arguments, demand_authority, demand_count, values: HashMap::new(), record_reads: Default::default(), expression_install: None, checked_access_after: None, access_requirement_satisfied: false, materialized: BTreeMap::new(), allocator_returns: BTreeMap::new(), raw_array_initializers: BTreeMap::new(), raw_object_initializers: BTreeMap::new(), allocator_release: BTreeMap::new(), qualified_array_backings: BTreeMap::new(), qualified_array_commits: Default::default(), qualified_widen_entries: BTreeMap::new(), release_on_return: BTreeMap::new(), region_close_on_return: BTreeMap::new(), match_views: HashMap::new(), generations: HashMap::new(), selected: HashMap::new(), locals: Arc::new(HashMap::new()), contracts: HashMap::new(), returns_to, frozen_indices: Default::default(), corridor: None }
    }

    fn attach_captures(&mut self, captures: Arc<[CapturedCell]>) {
        self.has_capture_demands = captures.iter().any(|capture|
            matches!(&capture.source, CaptureSource::Cell { deferred: Some(_), .. }));
        self.captures = captures;
    }

    /// Exact lexical re-entry of a static slice. Other in-flight transfer
    /// state is conservatively ineligible, not discarded or called equal.
    fn repeats_default_frame(&self, earlier: &Self, path: &PathCondition) -> bool {
        let simple = |frame: &Self| frame.demand_count == 0 && !frame.has_capture_demands
            && frame.expression_install.is_none() && frame.checked_access_after.is_none()
            && frame.materialized.is_empty() && frame.allocator_returns.is_empty()
            && frame.raw_array_initializers.is_empty() && frame.raw_object_initializers.is_empty()
            && frame.allocator_release.is_empty() && frame.qualified_array_backings.is_empty() && frame.qualified_widen_entries.is_empty()
            && frame.release_on_return.is_empty() && frame.region_close_on_return.is_empty()
            && frame.match_views.is_empty() && frame.generations.is_empty() && frame.selected.is_empty();
        if !simple(self) || !simple(earlier) || !Arc::ptr_eq(&self.graph, &earlier.graph)
            || self.instance != earlier.instance || self.locals != earlier.locals
            || self.qualified_array_commits != earlier.qualified_array_commits
            || self.arguments.len() != earlier.arguments.len() || self.values.len() != earlier.values.len()
            || self.captures.len() != earlier.captures.len()
        { return false; }
        let same_values = |left: &[Value], right: &[Value]| left.len() == right.len()
            && left.iter().zip(right).all(|(left, right)| path.same_observed_value(left, right));
        self.arguments.iter().zip(earlier.arguments.iter()).all(|(left, right)|
            left.ready().zip(right.ready()).is_some_and(|(left, right)| path.same_observed_value(left, right)))
            && self.values.iter().all(|(node, values)|
                earlier.values.get(node).is_some_and(|old| same_values(values, old)))
            && self.captures.iter().zip(earlier.captures.iter()).all(|(left, right)| {
                if left.origin != right.origin { return false; }
                match (&left.source, &right.source) {
                    (CaptureSource::Cell { cell: left, deferred: None }, CaptureSource::Cell { cell: right, deferred: None }) =>
                        left == right,
                    (CaptureSource::ObservedFormal(left), CaptureSource::ObservedFormal(right)) =>
                        path.same_observed_value(left, right),
                    _ => false,
                }
            })
    }
}

/// A compile-time expression is an isolated scheduler island, not a
/// synthetic invocation. The caller's original flight remains retained
/// while the island accounts for all its returning and open paths.
#[derive(Clone, Copy)]
enum StaticDefaultScope {
    Ordinary,
    /// No caller facts or external storage authority from Check.
    Independent,
    /// A nested default may read values formed by its detached parent.
    IndependentContinuation,
}

struct DefaultIsland {
    caller: (Point, Arrival),
    site: RuntimeResolvedParameterSite,
}

struct RuntimeResolvedParameterSite {
    root: Root,
    occurrence: usize,
    type_arguments: Vec<SemanticType>,
    location: wosy_syntax::SourceSpan,
    name: String,
    expected: SemanticType,
}

type DefaultKey = (Root, usize, Vec<SemanticType>);

impl RuntimeResolvedParameterSite {
    fn key(&self) -> DefaultKey {
        (self.root.clone(), self.occurrence, self.type_arguments.clone())
    }
}

impl DefaultIsland {
    fn repeats(&self, point: Point, state: &Arrival) -> bool {
        let (earlier_point, earlier) = &self.caller;
        if point != *earlier_point || !state.memory.same_snapshot(&earlier.memory)
            || !Arc::ptr_eq(&state.initial_arrays, &earlier.initial_arrays)
            || state.modules != earlier.modules || state.initialized != earlier.initialized
            || state.evidence != earlier.evidence || state.operand_receipts != earlier.operand_receipts
            || state.layout_scope != earlier.layout_scope
            || !state.path.covers(&earlier.path) || !earlier.path.covers(&state.path)
        { return false; }
        state.frames.last().zip(earlier.frames.last()).is_some_and(|(current, earlier)|
            current.repeats_default_frame(earlier, &state.path))
    }
}

struct ExecutionIsland {
    work: CallScheduler<(Point, Arrival)>,
    result: ExecutionPartition,
    demand_authority: Arc<()>,
    immutable_entry: Option<Memory<Value>>,
    slice_finish: Option<Point>,
    parent: Option<DefaultIsland>,
    narrowed_through: HashSet<ContractScope>,
    narrowed_away: Vec<(ContractScope, Point, Arrival)>,
}


#[derive(Clone)]
struct Arrival {
    path: PathCondition,
    frames: Vec<Frame>,
    memory: Memory<Value>,
    modules: ModuleCells,
    initial_arrays: InitialArrays,
    initialized: InitializedModules,
    evidence: Arc<BTreeSet<RefinementEvidence>>,
    operand_receipts: Arc<BTreeSet<OperandObservationId>>,
    layout_scope: Option<GeneratedSymbol>,
    snapshot_verified: Option<Memory<Value>>,
    trace: PathTrace,
    failed_default: Option<Point>,
}

/// A new local arbitrary cell is a new choice on every activation, even
/// when read without producing an integer/Bool constraint. Stable first
/// reads of pre-entry storage keep their authorized original memo.
fn repeat_inputs_are_stable(state: &Arrival, activation: &ActivationId) -> bool {
    let entry = activation.input_boundary();
    if state.initial_arrays.iter().any(|(instance, memo)|
        entry.includes(&instance.0) && memo.reads().next().is_some()) { return false; }
    if !state.path.mentions_input_since(&entry) { return true; }
    let stable: BTreeSet<_> = state.initial_arrays.values()
        .flat_map(|memo| memo.independent_reads(&entry))
        .filter_map(|read| match read.value {
            Value::Bool(Condition::Generated(symbol)) | Value::OpaqueRawPointer(symbol) => Some(symbol),
            Value::OpaqueCheckedReference(reference) => Some(reference.origin()),
            Value::Integer(term) | Value::OrderedScalar { rank: term, .. } => term.generated_binder(),
            _ => None,
        })
        .collect();
    !state.path.mentions_generated_input(|symbol| entry.includes(symbol) && !stable.contains(symbol))
}

fn active_activation(state: &Arrival) -> Option<&ActivationId> {
    state.frames.iter().rev().find_map(|frame| match &frame.returns_to {
        Some(Resume::Call { activation, .. } | Resume::Compound { activation, .. } | Resume::Allocation { activation, .. } | Resume::CheckedAccess { activation, .. }) => Some(activation),
        _ => None,
    })
}

fn terminal_observation_is_open(state: &Arrival, purpose: EvalPurpose) -> bool {
    state.frames.iter().any(|frame| !frame.contracts.is_empty())
        || (!purpose.erases_analysis_contracts() && state.frames.iter().any(|frame|
            matches!(frame.returns_to, Some(Resume::CheckedAccess { .. })) && !frame.access_requirement_satisfied))
}

/// Identity/version of an allocator slot actually used to load a
/// callback in this live execution. No ownership/cleanup conclusion
/// follows from this receipt or from a missing receipt.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservedAllocatorSlot {
    pub operand: Node,
    pub source: Node,
    pub cell: CellId,
    pub version: super::CellVersion,
    pub backing_version: Option<(CellId, super::CellVersion)>,
}

#[derive(Clone)]
struct ObservedRecordVersion {
    cell: CellId,
    version: super::CellVersion,
    backing_version: Option<(CellId, super::CellVersion)>,
}

impl ObservedAllocatorSlot {
    fn region_origin(&self) -> super::state::RegionOrigin {
        super::state::RegionOrigin {
            cell: self.cell.clone(), version: self.version.clone(), backing: self.backing_version.clone(),
        }
    }
}

#[derive(Clone, Default)]
enum RegionAcquisition {
    #[default]
    NotApplicable,
    Observed(Option<super::state::RegionOrigin>),
}

impl RegionAcquisition {
    fn for_allocator(supports_free_all: bool, observed: Option<&ObservedAllocatorSlot>) -> Self {
        if supports_free_all { Self::Observed(observed.map(ObservedAllocatorSlot::region_origin)) }
        else { Self::NotApplicable }
    }

    fn publish(&self, memory: &mut Memory<Value>, ids: &mut EvaluationIds, member: &SemanticType)
        -> Option<super::state::RegionLifetime>
    {
        let Self::Observed(owner) = self else { return None; };
        // Do not infer absence of destruction for unknown nominal
        // content or nested runtime descriptors.
        let mut leaf = member;
        while let SemanticType::Array { element, .. } = leaf { leaf = element; }
        let may_inline_cleanup = !matches!(leaf, SemanticType::Primitive(_)
            | SemanticType::RawPointer(_) | SemanticType::CheckedReference { .. });
        memory.observe_region_member(ids, owner.clone(), may_inline_cleanup)
    }
}

#[derive(Clone)]
struct ImplicitCall {
    site: ObservedCallSite,
    graph: Arc<ExecutionGraph>,
    callee: SelectedCallee,
    selector: SemanticInvocationTarget,
    arguments: Vec<Value>,
    resume_at: Option<Point>,
    allocator: Option<ObservedAllocatorSlot>,
    region: RegionAcquisition,
}

/// Selectors are installed only through the authentic prepared target
/// plan. This edge does not resolve anything by a surface identifier.
#[derive(Clone, Copy)]
pub(crate) struct TargetFinalPolicy<'a> {
    pub instance: &'a SemanticInstanceId,
    pub require_ordinal: usize,
}

#[derive(Clone, Copy)]
pub(super) enum TargetCompletion<'a> {
    Base { module: &'a SemanticModuleId, policy: TargetFinalPolicy<'a> },
    Lowered { entry: &'a SemanticInstanceId, policy: TargetFinalPolicy<'a> },
}

pub struct ClosedReturn {
    pub path: PathCondition,
    pub trace: PathTrace,
    pub outputs: Vec<Value>,
    pub memory: Memory<Value>,
    pub observations: PlaceObservations,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ObservedCallSite {
    Expression(usize),
    Compound { site: SemanticAssignmentSite, lane: usize, destination: usize },
    Allocation { block: usize, item: usize, allocator_operand: usize },
    FieldAllocation { value: usize, literal: usize, position: usize, allocator_operand: usize },
    CheckedAccess { occurrence: usize },
}

impl ObservedCallSite {
    /// An authored source anchor; for implicit operations this is not an
    /// expression invocation selector.
    pub fn source_ordinal(self) -> usize {
        match self {
            Self::Expression(occurrence) | Self::CheckedAccess { occurrence } => occurrence,
            Self::Compound { destination, .. } => destination,
            Self::Allocation { allocator_operand, .. } | Self::FieldAllocation { allocator_operand, .. } => allocator_operand,
        }
    }
}

pub struct ObservedCall {
    pub parent_activation: Option<ActivationId>,
    pub selector: SemanticInvocationTarget,
    pub observations: PlaceObservations,
    pub caller: Root,
    pub site: ObservedCallSite,
    pub activation: CallActivation<Value, ()>,
    pub trace: PathTrace,
}
/// A complete frame can have both returning and terminating states.
#[derive(Clone, Debug)]
pub struct CallCompletion {
    pub activation: ActivationId,
    pub observation: usize,
    pub returning: usize,
    pub return_rows: Vec<usize>,
    pub terminating: usize,
    pub open: bool,
}

/// Borrowed only within the consumer of this callback's scheduler drain.
pub(super) struct DrainedLeafObservation<'a> {
    execution: &'a ExecutionPartition,
    completion: &'a CallCompletion,
    observation: &'a ObservedCall,
    instance: &'a SemanticInstanceId,
}

impl DrainedLeafObservation<'_> {
    pub(super) fn execution(&self) -> &ExecutionPartition { self.execution }
    pub(super) fn completion(&self) -> &CallCompletion { self.completion }
    pub(super) fn observation(&self) -> &ObservedCall { self.observation }
    pub(super) fn instance(&self) -> &SemanticInstanceId { self.instance }
}

impl ObservedCall {
    /// Entry and return must have the same live activation ID. Initial
    /// observations made while evaluating a different call cannot pair.
    pub fn entry_observations_at_return(&self, returning: &ReturningState<Value>) -> Option<PlaceObservations> {
        if &returning.activation != self.activation.id() { return None; }
        self.observations.merge_initial_observations(&returning.observations)
    }
}

#[derive(Clone, Copy)]
enum RuntimePendingOrigin {
    OuterFrame,
    SuspendedContinuation(Point),
}

pub struct PendingExecution {
    pub root: Root,
    pub trace: PathTrace,
    pub point: Point,
    pub path: PathCondition,
}

pub struct RootCall {
    pub activation: CallActivation<Value, ()>,
    /// The original stored callable binding for an arbitrary package root.
    /// A direct nominal root uses the activation's own template instead.
    pub selector: Option<SemanticInvocationTarget>,
    pub observations: PlaceObservations,
}

impl RootCall {
    pub fn entry_observations_at_return(&self, returning: &ReturningState<Value>) -> Option<PlaceObservations> {
        if &returning.activation != self.activation.id() { return None; }
        self.observations.merge_initial_observations(&returning.observations)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ObservationEffectKind { EntryStorage, Explicit(CoreOperationId), External }

pub struct ObservationEffect {
    pub root: Root,
    pub point: Point,
    pub trace: PathTrace,
    pub path: PathCondition,
    pub kind: ObservationEffectKind,
}

pub struct ExecutionPartition {
    entry_root: Root,
    // Only borrowed by the observer while this scheduler completion is live.
    drained_observation: Option<super::scheduler::DrainedCall>,
    pub root_call: Option<RootCall>,
    pub returns: Vec<ClosedReturn>,
    /// Entry snapshots are drawn from actual calls reached in this
    /// partition; the presence of an entry is not a verified proof summary.
    pub calls: Vec<ObservedCall>,
    observed_children: HashMap<ActivationId, Vec<usize>>,
    observations_by_activation: HashMap<ActivationId, usize>,
    allocator_slots: HashMap<ActivationId, ObservedAllocatorSlot>,
    represented_generators: BTreeSet<SemanticTemplateId>,
    pub call_returns: Vec<ReturningState<Value>>,
    pub call_completions: Vec<CallCompletion>,
    completions_by_observation: Vec<Option<std::num::NonZeroUsize>>,
    pub contract_failures: Vec<ContractFailure>,
    pub parameter_diagnostics: Vec<crate::Diagnostic>,
    pub(super) resolved_parameter_defaults: BTreeMap<(Root, usize, Vec<SemanticType>), Option<RuntimeResolvedParameterDefault>>,
    pub(super) declared_artifacts: BTreeMap<(Root, usize), Option<Arc<str>>>,
    pub narrow_discards: Vec<NarrowDiscard>,
    pub deferred_cycles: Vec<DeferredCycle>,
    pub conditional_returns: Vec<ConditionedReturn>,
    pub observation_effects: Vec<ObservationEffect>,
    purpose: EvalPurpose,
    selected_target_requirement: Option<usize>,
    /// Terminal runtime effects have no hypothetical continuation. They
    /// remain distinct from a proof failure or unresolved recursion.
    pub terminal_paths: Vec<(PathCondition, PathTrace)>,
    /// Work that must be resolved before this state space is closed.
    /// Never converted to success or a fabricated witness.
    pub pending: Vec<PendingExecution>,
    // Pending row ordinals with a same-frame totality receipt for the
    // *whole* proof term. Ordinary readers still see an open execution.
    pub(super) total_only_proof_coordinates: BTreeSet<usize>,
    // Runtime-only: seeds for this exact outer frame, collected when the
    // scheduler retires a pending flight. A missing projection is not dead.
    runtime_pending_origins: Vec<Option<Point>>,
    prepared: Arc<()>,
}

impl ExecutionIsland {
    fn new(
        first: Arrival, entry: Point, purpose: EvalPurpose, root_call: Option<RootCall>,
        selected_target_requirement: Option<usize>, demand_authority: Arc<()>,
        immutable_entry: Option<Memory<Value>>, slice_finish: Option<Point>,
        parent: Option<DefaultIsland>, prepared: Arc<()>,
    ) -> Self {
        let result = ExecutionPartition {
            drained_observation: None,
            entry_root: first.frames.last().expect("island frame").graph.root().clone(),
            root_call,
            returns: Vec::new(), calls: Vec::new(), observed_children: HashMap::new(), observations_by_activation: HashMap::new(), allocator_slots: HashMap::new(), represented_generators: BTreeSet::new(), call_returns: Vec::new(), call_completions: Vec::new(), completions_by_observation: Vec::new(), contract_failures: Vec::new(), parameter_diagnostics: Vec::new(),
            resolved_parameter_defaults: BTreeMap::new(),
            declared_artifacts: BTreeMap::new(),
            narrow_discards: Vec::new(), deferred_cycles: Vec::new(), conditional_returns: Vec::new(),
            observation_effects: Vec::new(),
            purpose, selected_target_requirement,
            terminal_paths: Vec::new(), pending: Vec::new(), total_only_proof_coordinates: BTreeSet::new(), runtime_pending_origins: Vec::new(),
            prepared,
        };
        Self {
            work: CallScheduler::new((entry, first)), result, demand_authority,
            immutable_entry, slice_finish, parent,
            narrowed_through: HashSet::new(), narrowed_away: Vec::new(),
        }
    }

    fn parameter_default(
        caller: Arrival, point: Point, start: Point, finish: Point, site: RuntimeResolvedParameterSite,
        prepared: Arc<()>, scope: StaticDefaultScope,
    ) -> Self {
        let current = caller.frames.last().expect("compile parameter lexical frame");
        let (first, authority, entry) = if matches!(scope, StaticDefaultScope::Independent) {
            // Retain only the authenticated root, type substitution and CFG.
            // No value, assumption, external cell, memo, or proof fact is
            // inherited from the invocation in Check.
            let authority = Arc::new(());
            let mut frame = Frame::new(Arc::clone(&current.graph), Arc::from([]), None, Arc::clone(&authority));
            frame.instance = current.instance.clone();
            let entry = Memory::default();
            let first = Arrival {
                path: PathCondition::default(), frames: vec![frame], memory: entry.clone(),
                modules: ModuleCells::default(), initial_arrays: InitialArrays::default(),
                initialized: InitializedModules::default(), evidence: Arc::default(),
                operand_receipts: Arc::default(), layout_scope: None,
                snapshot_verified: Some(entry.clone()), trace: PathTrace::default(), failed_default: None,
            };
            (first, authority, entry)
        } else {
            let mut frame = current.clone();
            frame.returns_to = None;
            frame.contracts.clear();
            let authority = Arc::clone(&frame.demand_authority);
            let entry = caller.memory.clone();
            let first = Arrival {
                path: caller.path.clone(), frames: vec![frame], memory: entry.clone(),
                modules: caller.modules.clone(), initial_arrays: caller.initial_arrays.clone(),
                initialized: caller.initialized.clone(), evidence: Arc::clone(&caller.evidence),
                operand_receipts: Arc::clone(&caller.operand_receipts), layout_scope: caller.layout_scope.clone(),
                snapshot_verified: Some(entry.clone()), trace: caller.trace.clone(), failed_default: None,
            };
            (first, authority, entry)
        };
        let purpose = if matches!(scope, StaticDefaultScope::Ordinary) { EvalPurpose::StaticParameter }
            else { EvalPurpose::IndependentStaticParameter };
        let parent = DefaultIsland { caller: (point, caller), site };
        Self::new(first, start, purpose, None, None, authority,
            Some(entry), Some(finish), Some(parent), prepared)
    }

    fn resume_default(&mut self, default: DefaultIsland, outcome: Option<CompileParameterValue>) {
        let DefaultIsland { caller: (point, mut state), site } = default;
        let decision = outcome.and_then(|outcome|
            compile_parameter_value(&site.expected, outcome.clone()).map(|value| (outcome, value)));
        let next = if let Some((outcome, value)) = decision {
            let RuntimeResolvedParameterSite { root, occurrence, type_arguments, location, name, expected } = site;
            let key = (root.clone(), occurrence, type_arguments.clone());
            let observed = RuntimeResolvedParameterDefault {
                root, occurrence, type_arguments, location, name, expected, outcome,
            };
            if matches!(self.result.purpose, EvalPurpose::RuntimeObservation | EvalPurpose::StaticParameter) {
                self.result.resolved_parameter_defaults.entry(key).and_modify(|previous| {
                    if previous.as_ref().is_some_and(|before| before != &observed) { *previous = None; }
                }).or_insert(Some(observed));
            }
            let node = Node::Expression(occurrence);
            state.frames.last_mut().expect("resuming compiled parameter").values.insert(node, vec![value]);
            Point::Leave(node)
        } else {
            state.failed_default = Some(point);
            point
        };
        self.work.resume_retained((next, state));
    }
}

impl ExecutionPartition {
    fn start_implicit(
        &mut self, work: &mut CallScheduler<(Point, Arrival)>, mut state: Arrival,
        parent: Option<&ActivationId>, ids: &mut EvaluationIds, selected: ImplicitCall,
    ) {
        let caller = state.frames.last().expect("implicit call parent");
        let authority = Arc::clone(&caller.demand_authority);
        let root = caller.graph.root().clone();
        let target = selected.callee.target();
        let activation = CallActivation::new(ids, target.clone(), selected.arguments.clone(), (),
            state.path.clone(), &state.memory);
        let id = activation.id().clone();
        let (trace, resume) = match selected.site {
            ObservedCallSite::Compound { site, lane, .. } => (
                TraceStep::CompoundCall { caller: root.clone(), site, lane,
                    target: target.nominal().expect("prepared std policy is nominal").clone() },
                Resume::Compound { site, lane, activation: id.clone() },
            ),
            ObservedCallSite::Allocation { block, item, .. } => (
                TraceStep::AllocationCall { caller: root.clone(), block, item, target: target.root(),
                    type_arguments: target.type_arguments().into() },
                Resume::Allocation { slot: AllocatorSlot::Binding { block, item },
                    resume: selected.resume_at.unwrap_or(Point::MaterializeBinding { block, item }), activation: id.clone(), region: selected.region.clone() },
            ),
            ObservedCallSite::FieldAllocation { value, literal, position, allocator_operand } => (
                TraceStep::FieldAllocationCall { caller: root.clone(), literal, position, operand: allocator_operand,
                    target: target.root(), type_arguments: target.type_arguments().into() },
                Resume::Allocation { slot: AllocatorSlot::Field { value, literal, position, operand: allocator_operand },
                    resume: Point::MaterializeQualifiedArray { value }, activation: id.clone(), region: selected.region.clone() },
            ),
            ObservedCallSite::CheckedAccess { occurrence } => (
                TraceStep::CheckedAccessCall { caller: root.clone(), occurrence,
                    target: target.nominal().expect("prepared checked-access ABI is nominal").clone() },
                Resume::CheckedAccess { occurrence,
                    resume: selected.resume_at.expect("checked access has an exact resume point"), activation: id.clone() },
            ),
            ObservedCallSite::Expression(_) => unreachable!("ordinary invocations use the observed expression"),
        };
        state.trace.push(trace);
        let observation = self.calls.len();
        self.register_call(ObservedCall {
            caller: root, site: selected.site, activation, selector: selected.selector,
            parent_activation: parent.cloned().or_else(||
                self.root_call.as_ref().map(|row| row.activation.id().clone())),
            observations: PlaceObservations::capture(&state), trace: state.trace.clone(),
        });
        if let Some(allocator) = selected.allocator {
            self.allocator_slots.insert(id.clone(), allocator);
        }
        let start = selected.graph.entry();
        let mut child = Frame::new(selected.graph, ready_inputs(&selected.arguments), Some(resume), authority);
        child.instance = Some(target);
        if let SelectedCallee::Lexical(closure) = selected.callee {
            child.attach_captures(Arc::clone(&closure.captures));
        }
        state.frames.push(child);
        work.start(id, parent, observation, (start, state));
    }

    pub(super) fn same_structural_root(&self, other: &Self) -> bool {
        if self.entry_root != other.entry_root { return false; }
        match (&self.root_call, &other.root_call) {
            (None, None) => true,
            (Some(left), Some(right)) => left.selector == right.selector
                && left.activation.target.type_arguments() == right.activation.target.type_arguments(),
            _ => false,
        }
    }

    /// True/false only for a declaration actually reached in this run.
    /// Staticness across all analyzed roots is checked by the package job.
    pub fn artifact_declaration_is_uniform(&self, root: &Root, occurrence: usize) -> Option<bool> {
        self.declared_artifacts.get(&(root.clone(), occurrence)).map(Option::is_some)
    }

    fn register_call(&mut self, call: ObservedCall) {
        if let Some(parent) = &call.parent_activation {
            self.observed_children.entry(parent.clone()).or_default().push(self.calls.len());
        }
        let previous = self.observations_by_activation.insert(call.activation.id().clone(), self.calls.len());
        debug_assert!(previous.is_none());
        self.calls.push(call);
        self.completions_by_observation.push(None);
    }

    /// This exact callback's observed allocator slot, when the prepared
    /// operand took a direct versioned storage route.
    pub fn observed_allocator_slot(&self, activation: &ActivationId) -> Option<&ObservedAllocatorSlot> {
        self.allocator_slots.get(activation)
    }

    /// An observed ordinary/lexical/external call in this exact run. The
    /// root activation has its own observation and never occupies this map.
    pub fn observed_call(&self, activation: &ActivationId) -> Option<(usize, &ObservedCall)> {
        let index = *self.observations_by_activation.get(activation)?;
        let call = self.calls.get(index).filter(|call| call.activation.id() == activation)?;
        Some((index, call))
    }

    fn register_completion(&mut self, completed: CallCompletion) -> usize {
        let index = self.call_completions.len();
        let observation = completed.observation;
        debug_assert!(self.calls.get(observation).is_some_and(|call| call.activation.id() == &completed.activation));
        debug_assert!(self.completions_by_observation[observation].is_none());
        self.completions_by_observation[observation] = std::num::NonZeroUsize::new(index + 1);
        self.call_completions.push(completed);
        index
    }

    /// Classify one actual invocation, keyed by both its observed entry and
    /// activation. An open classification does not make a return reusable.
    pub fn completed_call(&self, observation: usize, activation: &ActivationId) -> Option<&CallCompletion> {
        if self.calls.get(observation)?.activation.id() != activation { return None; }
        let index = self.completions_by_observation.get(observation)?.as_ref()?.get() - 1;
        self.call_completions.get(index).filter(|row| row.observation == observation && &row.activation == activation)
    }

    /// Named code actually reached, including a mechanically certified
    /// nonempty factory family. No activation identity is synthesized.
    pub(super) fn used_templates(&self) -> impl Iterator<Item = &SemanticTemplateId> {
        self.calls.iter().filter_map(|call| Some(&call.activation.target.nominal()?.template))
            .chain(self.root_call.iter().filter_map(|call| call.selector.as_ref()
                .and_then(|_| Some(&call.activation.target.nominal()?.template))))
            .chain(&self.represented_generators)
    }

    pub(super) fn used_callable_bindings(&self) -> impl Iterator<Item = &SemanticSymbolId> {
        self.calls.iter().filter_map(|call| match &call.selector {
            SemanticInvocationTarget::Symbol(symbol) if symbol.kind == SemanticSymbolKind::Value => Some(symbol),
            _ => None,
        })
    }

    /// Actual direct child sites of this live activation, in observation
    /// order. Ancestor traversal must follow these IDs, never arguments.
    pub fn observed_children(&self, parent: &ActivationId) -> impl Iterator<Item = (usize, &ObservedCall)> {
        self.observed_children.get(parent).into_iter().flatten()
            .map(|index| (*index, &self.calls[*index]))
    }

    pub fn matches_prepared(&self, prepared: &PreparedScalarProject) -> bool {
        Arc::ptr_eq(&self.prepared, prepared.live_snapshot_token())
    }

    pub fn is_proof_conditioned(&self) -> bool { self.purpose == EvalPurpose::ProofConditioned }

    pub(super) fn has_direct_check_purpose(&self) -> bool { self.purpose == EvalPurpose::Check }

    pub(super) fn parameter_defaults_are_uniform(&self) -> bool {
        self.resolved_parameter_defaults.values().all(Option::is_some)
    }

    /// The unfinished future is walked from actual points of the outer
    /// frame. A child's local ordinal is never used as a caller point.
    /// Recursion and unclassified suspensions still prevent exclusion.
    fn unfinished_runtime_future(&self, graph: &ExecutionGraph) -> Option<HashSet<Point>> {
        if self.purpose != EvalPurpose::RuntimeObservation || graph.root() != &self.entry_root
            || !self.represented_generators.is_empty()
        { return None; }
        if self.pending.is_empty() {
            return (!self.returns.is_empty() || !self.terminal_paths.is_empty()).then(HashSet::new);
        }
        if self.runtime_pending_origins.len() != self.pending.len()
            || self.calls.iter().any(|call| call.activation.target.root() == self.entry_root)
            || self.deferred_cycles.iter().any(|cycle| cycle.activation.target.root() == self.entry_root)
        { return None; }
        let seeds = self.runtime_pending_origins.iter().copied().collect::<Option<Vec<_>>>()?;
        graph.future_points(seeds)
    }

    pub(super) fn target_policy_is_closed(&self) -> bool {
        let Some(require) = self.selected_target_requirement else { return false; };
        if !self.pending.is_empty() || !self.terminal_paths.is_empty() || !self.narrow_discards.is_empty() {
            return false;
        }
        self.returns.iter().all(|row| row.trace.newest_first()
            .take_while(|step| !matches!(step, TraceStep::TargetCompletion { .. }))
            .any(|step| matches!(step, TraceStep::TargetRequirementSatisfied { root, occurrence }
                if root == &self.entry_root && *occurrence == require)))
            && (!self.returns.is_empty() || self.contract_failures.iter().any(|failure|
                failure.root == self.entry_root && failure.occurrence == require && failure.kind == Contract::Require))
    }

    pub fn root_return(&self, index: usize) -> Option<ReturningState<Value>> {
        let root = self.root_call.as_ref()?;
        let outcome = self.returns.get(index)?;
        Some(ReturningState { activation: root.activation.id().clone(), outputs: outcome.outputs.clone(),
            memory: outcome.memory.clone(), path: outcome.path.clone(), observations: outcome.observations.clone(),
            trace: outcome.trace.clone() })
    }
}

impl PreparedExecution<'_> {
    /// Start at a prepared callable and preserve arrivals across joins.
    /// Never rerun source interpretation outside the prepared graph.
    pub fn partition_callable(&mut self, root: &Root, path: PathCondition, arguments: &[Value])
        -> SemanticLookup<ExecutionPartition>
    {
        self.partition_callable_with_inputs(root, path, ready_inputs(arguments), &mut NoDemands)
    }

    pub fn partition_callable_with_inputs(
        &mut self, root: &Root, path: PathCondition, inputs: Arc<[RegionInput]>, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        self.evaluate(root, path, inputs, &mut EvaluationIds::default(),
            Memory::default(), PlaceObservations::default(), resolver)
    }

    /// Start the target's implicit initialization flow at its actual
    /// prepared source root. Imports resume at their original scope point.
    pub fn partition_target(&mut self, module: &SemanticModuleId) -> SemanticLookup<ExecutionPartition> {
        self.partition_target_with_inputs(module, &mut NoDemands)
    }

    pub fn partition_target_with_inputs(
        &mut self, module: &SemanticModuleId, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        self.partition_target_with_ids(module, &mut EvaluationIds::default(), resolver)
    }

    pub(super) fn partition_target_with_ids(
        &mut self, module: &SemanticModuleId, ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        self.evaluate(&Root::ModuleInitialization(module.clone()), PathCondition::default(),
            Arc::from([]), ids, Memory::default(), PlaceObservations::default(), resolver)
    }

    /// Enter a real lowered ordinary body after the selected artifact's
    /// startup. Runtime transitions that never returned produce no row.
    pub(super) fn partition_lowered_target_entry(
        &mut self, startup: &ExecutionPartition, row: usize, module: &SemanticModuleId,
        target: &SemanticInstanceId, ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        if startup.purpose != EvalPurpose::Check || !startup.matches_prepared(self.prepared)
            || startup.entry_root != Root::ModuleInitialization(module.clone())
        {
            return SemanticLookup::Unavailable;
        }
        let Some(returned) = startup.returns.get(row).filter(|row| row.outputs.is_empty()) else {
            return SemanticLookup::Unavailable;
        };
        let root = Root::Callable(target.template.clone());
        if !concrete_root_parameters(&root, Some(target)).is_some_and(|outputs| outputs.is_empty()) {
            return SemanticLookup::Unavailable;
        }
        let mut trace = returned.trace.clone();
        trace.push(TraceStep::TargetEntry { startup: module.clone(), target: target.clone() });
        self.evaluate_core_from_trace(EvalPurpose::Check, &root, returned.path.clone(), Arc::from([]),
            ids, returned.memory.clone(), returned.observations.clone(), resolver,
            Some(target), None, Arc::from([]), None, trace, None)
    }

    /// Continue only from an actual returning row of the selected target
    /// in the same live Check run. Startup and completion policy remain
    /// separate execution roots, joined by their own typed trace edge.
    pub(super) fn partition_target_completion(
        &mut self, producer: &ExecutionPartition, row: usize, stage: TargetCompletion<'_>,
        ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        if producer.purpose != EvalPurpose::Check || !producer.matches_prepared(self.prepared) {
            return SemanticLookup::Unavailable;
        }
        let Some(returned) = producer.returns.get(row) else { return SemanticLookup::Unavailable; };
        let (policy, arguments) = match stage {
            TargetCompletion::Base { module, policy }
                if producer.entry_root == Root::ModuleInitialization(module.clone()) && returned.outputs.is_empty() =>
                (policy, vec![Value::Unit]),
            TargetCompletion::Lowered { entry, policy }
                if producer.entry_root == Root::Callable(entry.template.clone())
                    && producer.root_call.as_ref().and_then(|root| root.activation.target.nominal()) == Some(entry) =>
                (policy, returned.outputs.clone()),
            _ => return SemanticLookup::Unavailable,
        };
        let target = policy.instance;
        let root = Root::Callable(target.template.clone());
        if !matches!(self.invocation(&root, policy.require_ordinal),
            SemanticLookup::Found(invocation) if invocation.target == SemanticInvocationTarget::Core(CoreOperationId::Require))
        {
            return SemanticLookup::Unavailable;
        }
        let Some(parameters) = concrete_root_parameters(&root, Some(target)) else {
            return SemanticLookup::Unavailable;
        };
        let returned_types = match stage {
            TargetCompletion::Base { .. } => vec![SemanticType::Primitive(SemanticPrimitive::Unit)],
            TargetCompletion::Lowered { entry, .. } => match entry.template.signature.substitute_arguments(&entry.type_arguments) {
                Some(SemanticType::Callable { outputs, .. }) => outputs,
                _ => return SemanticLookup::Unavailable,
            },
        };
        let completes = matches!(target.template.signature.substitute_arguments(&target.type_arguments),
            Some(SemanticType::Callable { outputs, .. })
                if outputs.as_slice() == [SemanticType::Primitive(SemanticPrimitive::Unit)]);
        if !completes || parameters != returned_types || arguments.len() != parameters.len() {
            return SemanticLookup::Unavailable;
        }
        let mut trace = returned.trace.clone();
        trace.push(TraceStep::TargetCompletion { producer: producer.entry_root.clone(), policy: target.clone() });
        self.evaluate_core_from_trace(EvalPurpose::Check, &root, returned.path.clone(),
            ready_inputs(&arguments), ids, returned.memory.clone(), returned.observations.clone(), resolver,
            Some(target), None, Arc::from([]), None, trace, Some(policy.require_ordinal))
    }

    /// Start an unused ordinary callable with typed arbitrary inputs. Types
    /// without a complete transfer remain deferred internal work.
    pub fn partition_symbolic_callable(&mut self, template: &SemanticTemplateId)
        -> SemanticLookup<ExecutionPartition>
    {
        self.partition_symbolic_callable_with_inputs(template, &mut NoDemands)
    }

    pub fn partition_symbolic_callable_with_inputs(
        &mut self, template: &SemanticTemplateId, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        self.partition_symbolic_from(template, None, &mut EvaluationIds::default(), resolver)
    }

    pub(super) fn partition_symbolic_from(
        &mut self, template: &SemanticTemplateId, startup: Option<&ClosedReturn>, ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        let purpose = if template.generic_arity == 0 { EvalPurpose::Check } else { EvalPurpose::ParametricRoot };
        let SemanticType::Callable { parameters, .. } = &template.signature
            else { return SemanticLookup::Unavailable; };
        let (path, memory, observations) = match startup {
            Some(snapshot) => (snapshot.path.clone(), snapshot.memory.clone(), snapshot.observations.clone()),
            None => (PathCondition::default(), Memory::default(), PlaceObservations::default()),
        };
        // The single-partition API uses the same fully supplied input
        // authority as package roots. Multiple alternatives belong to
        // partition_symbolic_domains_from instead of being picked here.
        let Some(mut inputs) = self.complete_inputs(parameters, path, ids) else { return SemanticLookup::Unavailable; };
        if inputs.len() != 1 { return SemanticLookup::Unavailable; }
        let (path, arguments) = inputs.pop().expect("one input partition");
        self.evaluate_with_purpose(purpose, &Root::Callable(template.clone()), path, ready_inputs(&arguments), ids,
            memory, observations, resolver)
    }

    pub(super) fn partition_symbolic_domains_from(
        &mut self, template: &SemanticTemplateId, startup: Option<&ClosedReturn>, ids: &mut EvaluationIds,
        resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<Vec<ExecutionPartition>> {
        let purpose = if template.generic_arity == 0 { EvalPurpose::Check } else { EvalPurpose::ParametricRoot };
        self.partition_template_domains(purpose, template, startup, ids, resolver)
    }

    pub(super) fn partition_template_domains(
        &mut self, purpose: EvalPurpose, template: &SemanticTemplateId, startup: Option<&ClosedReturn>,
        ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<Vec<ExecutionPartition>> {
        if purpose == EvalPurpose::RuntimeObservation && template.generic_arity != 0 {
            return SemanticLookup::Unavailable;
        }
        let SemanticType::Callable { parameters, .. } = &template.signature
            else { return SemanticLookup::Unavailable; };
        let (path, memory, observations) = match startup {
            Some(snapshot) => (snapshot.path.clone(), snapshot.memory.clone(), snapshot.observations.clone()),
            None => (PathCondition::default(), Memory::default(), PlaceObservations::default()),
        };
        let Some(inputs) = self.complete_inputs(parameters, path, ids) else { return SemanticLookup::Unavailable; };
        let root = Root::Callable(template.clone());
        let mut contexts = Vec::with_capacity(inputs.len());
        for (path, arguments) in inputs {
            match self.evaluate_with_purpose(purpose, &root, path, ready_inputs(&arguments), ids,
                memory.clone(), observations.clone(), resolver) {
                SemanticLookup::Found(result) => contexts.push(result),
                SemanticLookup::Absent => return SemanticLookup::Absent,
                SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
                SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
            }
        }
        SemanticLookup::Found(contexts)
    }

    pub(super) fn observed_binding_target(
        &self, symbol: &SemanticSymbolId, ty: &SemanticType, startup: &ClosedReturn,
    ) -> Option<ActivationTarget> {
        let value = initialized_cell(startup.observations.modules.get(symbol)?, &startup.memory)?;
        match value {
            Value::Callable(instance)
                if instance.template.signature.substitute_arguments(&instance.type_arguments).as_ref() == Some(ty)
                => Some(instance.clone().into()),
            Value::Closure(closure) if &closure.signature == ty => Some(closure.target.clone()),
            _ => None,
        }
    }

    pub(super) fn partition_symbolic_binding_from(
        &mut self, symbol: &SemanticSymbolId, ty: &SemanticType, startup: &ClosedReturn,
        ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<Vec<ExecutionPartition>> {
        self.partition_binding_domains(EvalPurpose::Check, symbol, ty, startup, ids, resolver)
    }

    pub(super) fn partition_binding_domains(
        &mut self, purpose: EvalPurpose, symbol: &SemanticSymbolId, ty: &SemanticType,
        startup: &ClosedReturn, ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<Vec<ExecutionPartition>> {
        let SemanticType::Callable { parameters, .. } = ty else { return SemanticLookup::Unavailable; };
        let Some(target) = self.observed_binding_target(symbol, ty, startup) else {
            return SemanticLookup::Unavailable;
        };
        let captures = match startup.observations.modules.get(symbol)
            .and_then(|cell| initialized_cell(cell, &startup.memory)) {
            Some(Value::Closure(closure)) => Arc::clone(&closure.captures),
            Some(Value::Callable(_)) => Arc::from([]),
            _ => return SemanticLookup::Unavailable,
        };
        let root = target.root();
        let Some(inputs) = self.complete_inputs(parameters, startup.path.clone(), ids)
            else { return SemanticLookup::Unavailable; };
        let mut contexts = Vec::with_capacity(inputs.len());
        for (path, arguments) in inputs {
            match self.evaluate_core(
                purpose, &root, path, ready_inputs(&arguments), ids,
                startup.memory.clone(), startup.observations.clone(), resolver,
                None, Some((target.clone(), symbol.clone())), Arc::clone(&captures), None,
            ) {
                SemanticLookup::Found(execution) => contexts.push(execution),
                SemanticLookup::Absent => return SemanticLookup::Absent,
                SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
                SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
            }
        }
        SemanticLookup::Found(contexts)
    }

    fn complete_inputs(
        &mut self, types: &[SemanticType], path: PathCondition, ids: &mut EvaluationIds,
    ) -> Option<Vec<(PathCondition, Vec<Value>)>> {
        self.value_inputs(types, path, ids, ValueDomain::Supplied)
    }

    fn value_inputs(
        &mut self, types: &[SemanticType], path: PathCondition, ids: &mut EvaluationIds, domain: ValueDomain,
    ) -> Option<Vec<(PathCondition, Vec<Value>)>> {
        let mut inputs = vec![(path, Vec::new())];
        for ty in types {
            let mut alternatives = Vec::new();
            for (path, mut values) in inputs {
                let mut branches = self.value_in_domain(ty, &path, ids, domain)?;
                let Some(last) = branches.pop() else { continue; };
                for (path, value) in branches {
                    let mut next = values.clone();
                    next.push(value);
                    alternatives.push((path, next));
                }
                // A scalar/array usually yields one branch. Move the
                // existing tuple through it; only real forks copy prefixes.
                let (path, value) = last;
                values.push(value);
                alternatives.push((path, values));
            }
            inputs = alternatives;
        }
        Some(inputs)
    }

    pub fn typed_value_partitions(
        &mut self, ty: &SemanticType, path: &PathCondition, ids: &mut EvaluationIds,
    ) -> Option<Vec<(PathCondition, Value)>> {
        self.value_in_domain(ty, path, ids, ValueDomain::Supplied)
    }

    fn value_in_domain(&mut self, ty: &SemanticType, path: &PathCondition, ids: &mut EvaluationIds, domain: ValueDomain)
        -> Option<Vec<(PathCondition, Value)>>
    {
        match ty {
            SemanticType::Array { element, length } => {
                // Even an enormous fixed array is one identity and a lazy
                // initial-cell domain, not a host vector of the extent.
                let array = domain.sparse_array(ids.array_instance(), *element.clone(), Term::constant(*length));
                Some(vec![(path.clone(), Value::SparseArray(array))])
            }
            SemanticType::RuntimeArray { element } => {
                // An arbitrary runtime array owns a length and a lazy
                // identity, not an array of possible U64-sized allocations.
                let length_type = SemanticType::Primitive(SemanticPrimitive::U64);
                let (path, Value::Integer(extent)) = fresh_typed(&length_type, path, ids)? else { return None; };
                let array = domain.sparse_array(ids.array_instance(), *element.clone(), extent);
                Some(vec![(path, Value::SparseArray(array))])
            }
            SemanticType::Struct { module, name } => {
                let owner = SemanticNominalId { module: module.clone(), name: name.clone(), kind: SemanticNominalKind::Struct };
                let SemanticLookup::Found(SemanticDefinition::Struct { fields, bit_backing, .. }) =
                    self.nominal_definition(&owner) else { return None; };
                let packed = packed_domains(&fields, bit_backing.is_some())?;
                let types = fields.iter().map(|field| field.ty.clone()).collect::<Vec<_>>();
                let mut alternatives = Vec::new();
                for (mut path, values) in self.value_inputs(&types, path.clone(), ids, domain)? {
                    let selected = fields.iter().map(|field| field.name.clone()).zip(values).collect::<BTreeMap<_, _>>();
                    if let Some(domains) = &packed {
                        for (field, domain) in domains.iter() {
                            // A single conjunction over a primitive field's
                            // closed range: padding contributes no field.
                            let [bounded] = path.refine(&domain.guard(selected.get(field)?)?, true).try_into().ok()?;
                            path = bounded;
                        }
                    }
                    alternatives.push((path, Value::Record(SymbolicRecord {
                        owner: owner.clone(), fields: Arc::new(selected), packed: packed.clone(), observed_padding: None,
                    })));
                }
                Some(alternatives)
            }
            SemanticType::Enum { module, name } => {
                let owner = SemanticNominalId { module: module.clone(), name: name.clone(), kind: SemanticNominalKind::Enum };
                let SemanticLookup::Found(SemanticDefinition::Enum { variants, .. }) =
                    self.nominal_definition(&owner) else { return None; };
                let mut alternatives = Vec::new();
                for variant in variants {
                    for (path, payload) in self.value_inputs(&variant.payload, path.clone(), ids, domain)? {
                        alternatives.push((path, Value::Enumeration(SymbolicEnum {
                            owner: owner.clone(), tag: variant.tag, payload: payload.into(),
                        })));
                    }
                }
                Some(alternatives)
            }
            SemanticType::Callable { .. } if matches!(domain, ValueDomain::Supplied) =>
                Some(vec![(path.clone(), Value::OpaqueCallable(OpaqueCallable {
                    signature: Arc::new(ty.clone()), origin: ids.next(),
                }))]),
            // An unwritten ordinary array leaf has its value domain,
            // not a fabricated referent, address or loan.
            SemanticType::CheckedReference { .. } =>
                Some(vec![(path.clone(), Value::OpaqueCheckedReference(Arc::new(
                    OpaqueCheckedReference::new(ty, ids.next())?)))]),
            _ => Some(vec![fresh_typed(ty, path, ids)?]),
        }
    }

    /// Evaluate another prepared region with the remembered memory and
    /// observation state. All writes are confined to persistent successor
    /// snapshots; the input snapshot and previous runtime states are unchanged.
    pub fn partition_region(
        &mut self, execution: &ExecutionPartition, root: &Root, path: PathCondition,
        arguments: &[Value], memory: &Memory<Value>, observations: &PlaceObservations,
        ids: &mut EvaluationIds,
    ) -> SemanticLookup<ExecutionPartition> {
        self.partition_region_with_inputs(execution, root, path, ready_inputs(arguments),
            memory, observations, ids, &mut NoDemands)
    }

    pub fn partition_region_with_inputs(
        &mut self, execution: &ExecutionPartition, root: &Root, path: PathCondition,
        inputs: Arc<[RegionInput]>, memory: &Memory<Value>, observations: &PlaceObservations,
        ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        if !execution.matches_prepared(self.prepared) { return SemanticLookup::Unavailable; }
        self.evaluate(root, path, inputs, ids, memory.clone(), observations.clone(), resolver)
    }

    /// Evaluate a prepared proof region in the exact lexical frame which
    /// demanded it. Captures never arrive by caller-supplied CellId.
    pub fn partition_region_with_lexical_inputs(
        &mut self, execution: &ExecutionPartition, root: &Root, requested: PathCondition,
        inputs: Arc<[RegionInput]>, demand: &RegionDemand<'_>, refined: Option<&PlaceObservations>,
        ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        self.partition_lexical_region(EvalPurpose::Check, execution, root, requested, inputs,
            demand, refined, ids, resolver)
    }

    pub fn partition_lexical_snapshot_observation(
        &mut self, execution: &ExecutionPartition, root: &Root, requested: PathCondition,
        inputs: Arc<[RegionInput]>, demand: &RegionDemand<'_>, refined: Option<&PlaceObservations>,
        ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        self.partition_lexical_region(EvalPurpose::SnapshotObservation, execution, root, requested, inputs,
            demand, refined, ids, resolver)
    }

    fn partition_lexical_region(
        &mut self, purpose: EvalPurpose, execution: &ExecutionPartition, root: &Root, requested: PathCondition,
        inputs: Arc<[RegionInput]>, demand: &RegionDemand<'_>, refined: Option<&PlaceObservations>,
        ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        if !execution.matches_prepared(self.prepared) { return SemanticLookup::Unavailable; }
        let Some(path) = demand.path.intersection(&requested) else { return SemanticLookup::Absent; };
        let mut captures = Vec::new();
        loop {
            match self.capture(root, captures.len()) {
                SemanticLookup::Found(origin) => {
                    let Some(binding) = demand.captured_input(&origin) else { return SemanticLookup::Unavailable; };
                    captures.push(binding);
                }
                SemanticLookup::Absent => break,
                SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
                SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
            }
        }
        let observations = match refined {
            Some(refined) => match demand.observations.merge_initial_observations(refined) {
                Some(merged) => merged,
                None => return SemanticLookup::Unavailable,
            },
            None => demand.observations.clone(),
        };
        self.evaluate_core(purpose, root, path, inputs, ids, demand.memory.clone(),
            observations, resolver, None, None, captures.into(), None)
    }

    /// Read a value determined by a particular entry snapshot, e.g. core.old.
    /// The same typed transfers are used, but no actual write, release,
    /// external invocation or runtime event can contribute a result.
    pub fn partition_snapshot_observation(
        &mut self, execution: &ExecutionPartition, root: &Root, path: PathCondition,
        inputs: Arc<[RegionInput]>, memory: &Memory<Value>, observations: &PlaceObservations,
        ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        if !execution.matches_prepared(self.prepared) { return SemanticLookup::Unavailable; }
        self.evaluate_with_purpose(EvalPurpose::SnapshotObservation, root, path, inputs, ids,
            memory.clone(), observations.clone(), resolver)
    }

    pub(super) fn closed_root_proof_rows(
        &self, execution: &ExecutionPartition, owner: &crate::PreparedProofInstance,
        activation: &ActivationId,
    ) -> Option<std::ops::Range<usize>> {
        if !execution.matches_prepared(self.prepared) || !owner.matches_prepared(self.prepared)
            || execution.purpose != EvalPurpose::Check || !execution.pending.is_empty()
            || !execution.deferred_cycles.is_empty() || !execution.conditional_returns.is_empty()
            || !execution.narrow_discards.is_empty() || !execution.parameter_diagnostics.is_empty()
        {
            return None;
        }
        let call = execution.root_call.as_ref().filter(|call| call.activation.id() == activation)?;
        let target = call.activation.target.nominal().filter(|target| owner.binding().instance.as_ref() == Some(*target))?;
        (execution.entry_root == Root::Callable(target.template.clone())).then_some(0..execution.returns.len())
    }

    /// Read one prepared concrete proof term on an exact returning root row.
    /// This does not run the executable callable or certify any proof rule.
    /// Logical slots, lexical captures, and rewrite observations require a
    /// separate binding context; this narrow entry must not invent them.
    pub(crate) fn partition_root_proof_term(
        &mut self, execution: &ExecutionPartition, owner: &crate::PreparedProofInstance,
        activation: &ActivationId, row: usize, term: usize, phase: crate::ProofReadPhase,
        ids: &mut EvaluationIds,
    ) -> SemanticLookup<ExecutionPartition> {
        self.partition_root_proof_term_in_domain(execution, owner, activation, row, term, phase, None, &[], None, ids)
    }

    pub(super) fn partition_root_proof_term_in_domain(
        &mut self, execution: &ExecutionPartition, owner: &crate::PreparedProofInstance,
        activation: &ActivationId, row: usize, term: usize, phase: crate::ProofReadPhase,
        path: Option<&PathCondition>, universals: &[Value], witness: Option<&super::proof_root::ObservedProofLocals>, ids: &mut EvaluationIds,
    ) -> SemanticLookup<ExecutionPartition> {
        if !self.closed_root_proof_rows(execution, owner, activation).is_some_and(|rows| rows.contains(&row)) {
            return SemanticLookup::Unavailable;
        }
        let Some(call) = execution.root_call.as_ref() else { return SemanticLookup::Unavailable; };
        let Some(returned) = execution.root_return(row) else { return SemanticLookup::Unavailable; };
        self.partition_observed_proof_term(owner, &call.activation, &call.observations, &returned,
            term, phase, path, universals, witness, ids)
    }

    pub(super) fn partition_observed_proof_term(
        &mut self, owner: &crate::PreparedProofInstance, activation: &CallActivation<Value, ()>,
        entry_observations: &PlaceObservations, returned: &ReturningState<Value>,
        term: usize, phase: crate::ProofReadPhase, path: Option<&PathCondition>, universals: &[Value],
        witness: Option<&super::proof_root::ObservedProofLocals>, ids: &mut EvaluationIds,
    ) -> SemanticLookup<ExecutionPartition> {
        use crate::ProofReadPhase;
        if activation.id() != &returned.activation { return SemanticLookup::Unavailable; }
        let binding = owner.binding();
        let Some(plan) = binding.plan.as_ref() else { return SemanticLookup::Unavailable; };
        // Appraisal of the entry domain uses the entry store; rule terms
        // use the return store. Decreases need a separate comparison API.
        let entry = match phase {
            ProofReadPhase::CallEntry if plan.applicability == Some(term) => true,
            ProofReadPhase::CallReturn if plan.applicability != Some(term) && !plan.decreases.contains(&term) => false,
            _ => return SemanticLookup::Unavailable,
        };
        let (memory, observations, outputs) = if entry {
            // Share immutable initial observations without substituting
            // the return's module bindings for the captured entry's.
            let Some(observations) = entry_observations.merge_initial_observations(&returned.observations)
                else { return SemanticLookup::Unavailable; };
            (activation.entry_memory(), observations, None)
        } else {
            (&returned.memory, returned.observations.clone(), Some(returned.outputs.as_slice()))
        };
        // The proof term sees the original return path even when it reads
        // the entry snapshot. Its domain cannot change the program path.
        let path = match path {
            Some(path) if returned.path.covers(path) => path.clone(),
            Some(_) => return SemanticLookup::Unavailable,
            None => returned.path.clone(),
        };
        let observations = match witness {
            Some(selected) if !entry => match observations.merge_initial_observations(&selected.observations) {
                Some(observations) => observations,
                None => return SemanticLookup::Unavailable,
            },
            Some(_) => return SemanticLookup::Unavailable,
            None => observations,
        };
        let mut entries = ProofEntryReads { owner, outer_term: term, activation, entry: entry_observations,
            universals, trace: &returned.trace };
        self.read_bound_proof_region(owner, term, &activation.arguments, outputs, universals, witness,
            path, memory, observations, returned.trace.clone(), ids, ProofReadMode::Entry(&mut entries))
    }

    pub(super) fn with_drained_leaf<R>(
        &mut self, execution: &ExecutionPartition, done: &CallCompletion, ids: &mut EvaluationIds,
        consume: impl for<'scope> FnOnce(&mut Self, &DrainedLeafObservation<'scope>, &mut EvaluationIds) -> R,
    ) -> Option<R> {
        if !execution.drained_observation.as_ref()?.matches(done) || !execution.has_direct_check_purpose()
            || !execution.matches_prepared(self.prepared)
            || !self.is_check_policy_scope() || !ids.owns_activation(&done.activation)
            || !std::ptr::eq(execution.completed_call(done.observation, &done.activation)?, done)
            || done.open || done.terminating != 0 || done.returning == 0 || done.returning != done.return_rows.len()
            || !done.return_rows.windows(2).all(|w| w[0] < w[1])
            || !execution.pending.is_empty() || !execution.terminal_paths.is_empty()
            || !execution.contract_failures.is_empty() || !execution.narrow_discards.is_empty()
            || !execution.parameter_diagnostics.is_empty() || !execution.observation_effects.is_empty()
            || !execution.deferred_cycles.is_empty() || !execution.conditional_returns.is_empty()
            || !execution.represented_generators.is_empty() || execution.observed_children(&done.activation).next().is_some()
        { return None; }
        let (index, call) = execution.observed_call(&done.activation)?;
        let instance = call.activation.target.nominal()?;
        let ObservedCallSite::Expression(site) = call.site else { return None; };
        let SemanticLookup::Found(invoked) = self.invocation(&call.caller, site) else { return None; };
        if index != done.observation || call.selector != SemanticInvocationTarget::Instance(instance.clone())
            || invoked.target != call.selector || instance.template.generic_arity != 0
            || !self.mechanically_readonly_instance(instance)
        { return None; }
        let root = Root::Callable(instance.template.clone());
        let SemanticLookup::Found(graph) = self.graph(&root) else { return None; };
        if !graph.entry_points().all(|pt| !matches!(pt, Point::AnalysisGate { .. } | Point::AnalysisReport { .. })
            && self.flow_point_stays_in_frame(&root, pt)) { return None; }
        let mut paths = Vec::new();
        for &row in &done.return_rows {
            let returned = execution.call_returns.get(row)?;
            if returned.activation != done.activation || !call.activation.entry_path.covers(&returned.path) { return None; }
            paths.push(&returned.path);
        }
        if !call.activation.entry_path.uncovered_by(paths).is_empty() { return None; }
        Some(consume(self, &DrainedLeafObservation { execution, completion: done, observation: call, instance }, ids))
    }

    /// Observe a measure coordinate at the two real call entries. This
    /// does not assert descent, closed returns, or the right to use induction.
    /// A deferred cycle which has no observed call receipt is not accepted
    /// through this entry.
    pub(crate) fn partition_observed_root_decrease(
        &mut self, execution: &ExecutionPartition, owner: &crate::PreparedProofInstance,
        parent: &ActivationId, child: &ActivationId, observation: usize, occurrence: usize,
        coordinate: usize, ids: &mut EvaluationIds,
    ) -> SemanticLookup<(ExecutionPartition, ExecutionPartition)> {
        if !matches!(execution.purpose, EvalPurpose::Check | EvalPurpose::ProofConditioned)
            || !execution.matches_prepared(self.prepared)
            || !owner.matches_prepared(self.prepared) || parent == child
        {
            return SemanticLookup::Unavailable;
        }
        let Some(root) = execution.root_call.as_ref().filter(|root| root.activation.id() == parent)
            else { return SemanticLookup::Unavailable; };
        let binding = owner.binding();
        let Some(instance) = root.activation.target.nominal().filter(|target| binding.instance.as_ref() == Some(*target))
            else { return SemanticLookup::Unavailable; };
        if execution.entry_root != Root::Callable(instance.template.clone()) {
            return SemanticLookup::Unavailable;
        }
        let Some((index, call)) = execution.observed_call(child) else { return SemanticLookup::Unavailable; };
        if index != observation || call.parent_activation.as_ref() != Some(parent)
            || call.caller != execution.entry_root || call.site != ObservedCallSite::Expression(occurrence)
            || call.activation.target.nominal() != Some(instance)
        {
            return SemanticLookup::Unavailable;
        }
        self.partition_call_entry_measures(owner, &root.activation, &root.observations,
            &call.activation, &call.observations, &call.trace, coordinate, ids)
    }

    /// A recursive edge not executed by the ordinary symbolic evaluator.
    /// The DeferredCycle already owns a real entry receipt; it supplies no
    /// return, completion, or induction result.
    pub(crate) fn partition_deferred_root_decrease(
        &mut self, execution: &ExecutionPartition, owner: &crate::PreparedProofInstance,
        parent: &ActivationId, child: &ActivationId, deferred_index: usize, occurrence: usize,
        coordinate: usize, ids: &mut EvaluationIds,
    ) -> SemanticLookup<(ExecutionPartition, ExecutionPartition)> {
        if !matches!(execution.purpose, EvalPurpose::Check | EvalPurpose::ProofConditioned)
            || !execution.matches_prepared(self.prepared)
            || !owner.matches_prepared(self.prepared) || parent == child
        {
            return SemanticLookup::Unavailable;
        }
        let Some(root) = execution.root_call.as_ref().filter(|root| root.activation.id() == parent)
            else { return SemanticLookup::Unavailable; };
        let Some(instance) = root.activation.target.nominal()
            .filter(|target| owner.binding().instance.as_ref() == Some(*target))
            else { return SemanticLookup::Unavailable; };
        let Some(cycle) = execution.deferred_cycles.get(deferred_index) else { return SemanticLookup::Unavailable; };
        if execution.entry_root != Root::Callable(instance.template.clone())
            || cycle.activation.id() != child || cycle.caller_activation.as_ref() != Some(parent)
            || cycle.previous.as_ref() != Some(parent) || cycle.caller != execution.entry_root
            || cycle.occurrence != occurrence || cycle.activation.target.nominal() != Some(instance)
        {
            return SemanticLookup::Unavailable;
        }
        self.partition_call_entry_measures(owner, &root.activation, &root.observations,
            &cycle.activation, &cycle.observations, &cycle.trace, coordinate, ids)
    }

    fn partition_call_entry_measures(
        &mut self, owner: &crate::PreparedProofInstance,
        parent: &CallActivation<Value, ()>, parent_observations: &PlaceObservations,
        child: &CallActivation<Value, ()>, child_observations: &PlaceObservations,
        trace: &PathTrace, coordinate: usize, ids: &mut EvaluationIds,
    ) -> SemanticLookup<(ExecutionPartition, ExecutionPartition)> {
        let Some(term) = owner.binding().plan.as_ref().and_then(|plan| plan.decreases.get(coordinate)).copied()
            else { return SemanticLookup::Unavailable; };
        let Some(parent_observations) = parent_observations.merge_initial_observations(child_observations)
            else { return SemanticLookup::Unavailable; };
        // The child's entry path is the actual corridor where this call was
        // observed. Its memory and the parent's entry memory remain distinct.
        let path = &child.entry_path;
        let current = match self.partition_bound_proof_region(owner, term, &parent.arguments, None, &[], None,
            path.clone(), parent.entry_memory(), parent_observations, trace.clone(), ids)
        {
            SemanticLookup::Found(current) => current,
            SemanticLookup::Absent => return SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
            SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
        };
        self.partition_bound_proof_region(owner, term, &child.arguments, None, &[], None,
            path.clone(), child.entry_memory(), child_observations.clone(), trace.clone(), ids)
            .map(|next| (current, next))
    }

    pub(super) fn partition_bound_proof_region(
        &mut self, owner: &crate::PreparedProofInstance, term: usize, inputs: &[Value], outputs: Option<&[Value]>,
        universals: &[Value], witness: Option<&super::proof_root::ObservedProofLocals>, path: PathCondition, memory: &Memory<Value>, observations: PlaceObservations, trace: PathTrace,
        ids: &mut EvaluationIds,
    ) -> SemanticLookup<ExecutionPartition> {
        self.read_bound_proof_region(owner, term, inputs, outputs, universals, witness, path, memory, observations, trace, ids, ProofReadMode::Ordinary)
    }

    fn read_bound_proof_region(
        &mut self, owner: &crate::PreparedProofInstance, term: usize, inputs: &[Value], outputs: Option<&[Value]>,
        universals: &[Value], witness: Option<&super::proof_root::ObservedProofLocals>, path: PathCondition, memory: &Memory<Value>,
        observations: PlaceObservations, trace: PathTrace, ids: &mut EvaluationIds, mode: ProofReadMode<'_, '_>,
    ) -> SemanticLookup<ExecutionPartition> {
        use crate::{PreparedProofInput as Input, PreparedProofTermEvaluation};
        let binding = owner.binding();
        let expected = if matches!(mode, ProofReadMode::Rewrite(_)) { PreparedProofTermEvaluation::RewriteEqualityOperands }
            else { PreparedProofTermEvaluation::Value };
        if !owner.matches_prepared(self.prepared)
            || !binding.terms.get(term).is_some_and(|typed| typed.evaluation == expected)
        {
            return SemanticLookup::Unavailable;
        }
        let ordinal = binding.region_ordinal(term);
        let Some(root @ (Root::InstantiatedProofTerm { .. } | Root::ProofTerm { .. })) = owner.address(ordinal)
            else { return SemanticLookup::Unavailable; };
        let Some(region) = owner.region(ordinal)
            .filter(|region| region.captures.is_none())
            else { return SemanticLookup::Unavailable; };
        let Some(arguments) = region.parameters.iter().enumerate().map(|(ordinal, slot)| match slot {
            Input::CallInput(position) => inputs.get(*position).cloned().map(RegionInput::Ready),
            Input::CallOutput(position) => match outputs {
                Some(values) => values.get(*position).cloned().map(RegionInput::Ready),
                // A citation's prepared lexical scope includes the parent's outputs
                // even at a recursive edge with no parent return. NoDemands leaves
                // an actual read open, without blocking unrelated input-only terms.
                None => Some(RegionInput::Demand(ordinal)),
            },
            Input::Universal(position) => universals.get(*position).cloned().map(RegionInput::Ready),
            Input::RewriteHole => match &mode {
                ProofReadMode::RewriteHole(value) => Some(RegionInput::Ready((*value).clone())),
                _ => None,
            },
            Input::Logical(crate::ProofLogicalBinding::Entry { .. }) if matches!(mode, ProofReadMode::Entry(_)) => Some(RegionInput::Demand(ordinal)),
            Input::Existential(_) | Input::MatchPayload { .. } => witness?.input(slot).cloned().map(RegionInput::Ready),
            _ => None,
        }).collect::<Option<Arc<[_]>>>() else { return SemanticLookup::Unavailable; };
        // This is an analysis partition, including unresolved or terminal
        // rows, never permission to reuse ordinary returns.
        let mut none = NoDemands;
        let resolver: &mut dyn RegionInputs = match mode { ProofReadMode::Entry(entries) => entries,
            ProofReadMode::Rewrite(capture) => capture, ProofReadMode::Ordinary | ProofReadMode::RewriteHole(_) => &mut none };
        self.evaluate_core_from_trace(EvalPurpose::SnapshotObservation, &root, path, arguments,
            ids, memory.clone(), observations, resolver, None, None, Arc::from([]), None, trace, None)
    }

    /// Observe an independently resolved concrete callable using the
    /// captured entry memory. The template's generic slots are replaced
    /// only by this real Prepare specialization, not by a family name or
    /// an arity guess. Hypothetical work never publishes ordinary summaries.
    pub fn partition_snapshot_instance(
        &mut self, execution: &ExecutionPartition, instance: &SemanticInstanceId, path: PathCondition,
        inputs: Arc<[RegionInput]>, memory: &Memory<Value>, observations: &PlaceObservations,
        ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        self.partition_concrete_context(EvalPurpose::SnapshotObservation, execution, instance, path,
            inputs, memory, observations, ids, resolver)
    }

    /// The analogous concrete specialization for a proof-conditioned
    /// derivation. Its result is marked conditional and cannot be
    /// published as the ordinary return of an executable activation.
    pub fn partition_proof_context_instance(
        &mut self, execution: &ExecutionPartition, instance: &SemanticInstanceId, path: PathCondition,
        inputs: Arc<[RegionInput]>, memory: &Memory<Value>, observations: &PlaceObservations,
        ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        self.partition_concrete_context(EvalPurpose::ProofConditioned, execution, instance, path,
            inputs, memory, observations, ids, resolver)
    }

    fn partition_concrete_context(
        &mut self, purpose: EvalPurpose, execution: &ExecutionPartition, instance: &SemanticInstanceId, path: PathCondition,
        inputs: Arc<[RegionInput]>, memory: &Memory<Value>, observations: &PlaceObservations,
        ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        if !execution.matches_prepared(self.prepared) { return SemanticLookup::Unavailable; }
        let root = Root::Callable(instance.template.clone());
        let Some(parameters) = concrete_root_parameters(&root, Some(instance)) else {
            return SemanticLookup::Unavailable;
        };
        if inputs.len() != parameters.len() || inputs.iter().any(|input| input.ready().is_none()) {
            return SemanticLookup::Unavailable;
        }
        self.evaluate_core(purpose, &root, path, inputs, ids,
            memory.clone(), observations.clone(), resolver, Some(instance), None, Arc::from([]), None)
    }

    /// Analyze a derivation under returning-only induction hypotheses.
    /// This cannot produce a language Check verdict or ordinary summaries.
    pub fn partition_proof_context(
        &mut self, execution: &ExecutionPartition, root: &Root, path: PathCondition,
        inputs: Arc<[RegionInput]>, memory: &Memory<Value>, observations: &PlaceObservations,
        ids: &mut EvaluationIds, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        if !execution.matches_prepared(self.prepared) { return SemanticLookup::Unavailable; }
        self.evaluate_with_purpose(EvalPurpose::ProofConditioned, root, path, inputs, ids, memory.clone(),
            observations.clone(), resolver)
    }

    /// Build may ask independently about a real guarded edge or an exact
    /// ordinary call continuation. Authored
    /// analysis contracts are erased here: no assumed requirement, proof
    /// refinement, or previously saved Check result is used as evidence.
    pub fn prove_runtime_edge_dead(&mut self, template: &SemanticTemplateId, edge: SemanticFlowEdge) -> bool {
        self.prove_runtime_edge_dead_at(&template.clone().into(), None, edge)
    }

    pub fn prove_runtime_edge_dead_at(
        &mut self, root: &Root, instance: Option<&SemanticInstanceId>, edge: SemanticFlowEdge,
    ) -> bool {
        self.prove_runtime_edges_dead_at(root, instance, &[edge]).into_iter().next().unwrap_or(false)
    }

    /// One runtime observation (and receipt set) for all requested edges of
    /// this exact context. `false` includes reached or not yet proved.
    pub fn prove_runtime_edges_dead_at(
        &mut self, root: &Root, instance: Option<&SemanticInstanceId>, edges: &[SemanticFlowEdge],
    ) -> Vec<bool> {
        enum EdgeObservation { Guard, Continuation(Point), Unavailable }
        let unresolved = || vec![false; edges.len()];
        if edges.is_empty() { return Vec::new(); }
        let Some(parameters) = concrete_root_parameters(root, instance) else { return unresolved(); };
        let SemanticLookup::Found(flow) = self.flow(root) else { return unresolved(); };
        let requested: HashSet<_> = edges.iter().copied().collect();
        let mut admitted = HashSet::new();
        let mut incoming: HashMap<_, usize> = edges.iter().filter_map(|edge|
            (edge.guard == Guard::Next
                && matches!(edge.from, Point::Execute(Node::Expression(_)))
                && matches!(edge.to, Point::Leave(Node::Expression(_)))).then_some((edge.to, 0))
        ).collect();
        for edge in &flow.edges {
            if requested.contains(edge) { admitted.insert(*edge); }
            if let Some(count) = incoming.get_mut(&edge.to) { *count += 1; }
        }
        let mut continuations = HashSet::new();
        let mut guarded = HashSet::new();
        let observations: Vec<_> = edges.iter().map(|edge| {
            if !admitted.contains(edge) { return EdgeObservation::Unavailable; }
            match (edge.guard, edge.from, edge.to) {
                (Guard::Boolean { .. } | Guard::Match { .. }, _, _) => {
                    guarded.insert(*edge);
                    EdgeObservation::Guard
                }
                (Guard::Next, Point::Execute(Node::Expression(occurrence)), Point::Leave(Node::Expression(same)))
                    if occurrence == same && incoming.get(&edge.to) == Some(&1)
                        && matches!(self.operation(root, occurrence), SemanticLookup::Found(
                            ObservedOperation { operation: Op::InvokeName | Op::InvokePlace, .. }))
                        && matches!(self.invocation(root, occurrence), SemanticLookup::Found(_)) =>
                {
                    continuations.insert(edge.to);
                    EdgeObservation::Continuation(edge.to)
                }
                _ => EdgeObservation::Unavailable,
            }
        }).collect();
        if guarded.is_empty() && continuations.is_empty() { return unresolved(); }
        let mut reached = HashSet::new();
        let probe = (!continuations.is_empty()).then_some(RuntimeProbe::CallContinuations {
            desired: &continuations, reached: &mut reached,
        });
        let mut ids = EvaluationIds::default();
        let Some((path, values)) = arbitrary_scalars(&parameters, &PathCondition::default(), &mut ids)
            else { return unresolved(); };
        let SemanticLookup::Found(execution) = self.evaluate_core(
            EvalPurpose::RuntimeObservation, root, path, ready_inputs(&values), &mut ids,
            Memory::default(), PlaceObservations::default(), &mut NoDemands, instance, None, Arc::from([]), probe,
        ) else { return unresolved(); };
        let SemanticLookup::Found(graph) = self.graph(root) else { return unresolved(); };
        let Some(future) = execution.unfinished_runtime_future(&graph) else { return unresolved(); };
        for trace in execution.returns.iter().map(|row| &row.trace)
            .chain(execution.terminal_paths.iter().map(|(_, trace)| trace))
            .chain(execution.pending.iter().map(|open| &open.trace))
        {
            if guarded.is_empty() { break; }
            for step in trace.newest_first() {
                if let TraceStep::Branch { root: body, edge } = step {
                    if body == root { guarded.remove(edge); }
                    if guarded.is_empty() { break; }
                }
            }
        }
        edges.iter().zip(observations).map(|(edge, observation)| match observation {
            EdgeObservation::Guard => guarded.contains(edge) && !future.contains(&edge.from),
            EdgeObservation::Continuation(point) => !reached.contains(&point) && !future.contains(&point),
            EdgeObservation::Unavailable => false,
        }).collect()
    }

    /// Observe consecutive execution edges in one actual root frame.
    /// Build asks independently; no Check-restricted state may participate.
    pub fn observe_runtime_corridor(
        &mut self, root: &Root, instance: Option<&SemanticInstanceId>, start: Point,
        edges: &[SemanticFlowEdge],
    ) -> RuntimeCorridorEvidence {
        use RuntimeCorridorEvidence as Evidence;
        let Some(parameters) = concrete_root_parameters(root, instance) else { return Evidence::Unknown; };
        let SemanticLookup::Found(flow) = self.flow(root) else { return Evidence::Unknown; };
        if edges.first().is_none_or(|edge| edge.from != start)
            || edges.windows(2).any(|pair| pair[0].to != pair[1].from)
        {
            return Evidence::Unknown;
        }
        for edge in edges {
            let mut candidates = flow.edges.iter().filter(|candidate| candidate.from == edge.from && candidate.to == edge.to);
            if candidates.next() != Some(edge) || candidates.next().is_some()
                || !matches!(edge.guard, Guard::Next | Guard::Boolean { .. } | Guard::Match { .. }
                    | Guard::Iteration { .. } | Guard::Materialized { .. })
                || matches!(edge.from, Point::AnalysisGate { .. } | Point::AnalysisReport { .. })
                || matches!(edge.to, Point::AnalysisGate { .. } | Point::AnalysisReport { .. })
            {
                return Evidence::Unknown;
            }
        }
        let mut reached = false;
        let mut ids = EvaluationIds::default();
        let Some((path, values)) = arbitrary_scalars(&parameters, &PathCondition::default(), &mut ids)
            else { return Evidence::Unknown; };
        let SemanticLookup::Found(execution) = self.evaluate_core(
            EvalPurpose::RuntimeObservation, root, path, ready_inputs(&values), &mut ids,
            Memory::default(), PlaceObservations::default(), &mut NoDemands, instance, None, Arc::from([]),
            Some(RuntimeProbe::Corridor { start, edges, reached: &mut reached }),
        ) else { return Evidence::Unknown; };
        // A generated family may compress actual intermediate edges.
        if !execution.represented_generators.is_empty() { return Evidence::Unknown; }
        if reached { return Evidence::Observed; }
        let SemanticLookup::Found(graph) = self.graph(root) else { return Evidence::Unknown; };
        let Some(future) = execution.unfinished_runtime_future(&graph) else { return Evidence::Unknown; };
        // A suffix may already have a feasible prefix at the pending
        // point. We must exclude all points from which any needed edge
        // could still be traversed, not just the first.
        if edges.iter().any(|edge| future.contains(&edge.from)) { Evidence::Unknown }
        else { Evidence::Impossible }
    }

    /// Compare the values captured at two specific flow points, at the
    /// requested observation point. This is a fresh Build-only observation,
    /// using no proof hypotheses, Check effects, or retained verdicts.
    pub fn compare_runtime_indices(
        &mut self, root: &Root, instance: Option<&SemanticInstanceId>, at: Point,
        left: (Point, Node), right: (Point, Node),
    ) -> RuntimeIndexRelation {
        self.compare_runtime_index_observation(root, instance, IndexRequest {
            at, operands: [IndexOperand::Capture(left.0, left.1), IndexOperand::Capture(right.0, right.1)],
        })
    }

    pub fn compare_runtime_index_with_literal(
        &mut self, root: &Root, instance: Option<&SemanticInstanceId>, at: Point,
        captured: (Point, Node), literal: &num_bigint::BigInt,
    ) -> RuntimeIndexRelation {
        self.compare_runtime_index_observation(root, instance, IndexRequest {
            at, operands: [IndexOperand::Capture(captured.0, captured.1), IndexOperand::Literal(Term::constant(literal.clone()))],
        })
    }

    /// One exact frozen index at every actual arrival at this point.
    /// This is a Build-only read, not a retained Check or ownership verdict.
    pub fn runtime_exact_index(
        &mut self, root: &Root, instance: Option<&SemanticInstanceId>, at: Point,
        captured: (Point, Node),
    ) -> Option<num_bigint::BigInt> {
        if !matches!(captured.1, Node::Expression(_)) || captured.0 != Point::Leave(captured.1) {
            return None;
        }
        let SemanticLookup::Found(flow) = self.flow(root) else { return None; };
        let in_flow = |point| flow.edges.iter().any(|edge| edge.from == point || edge.to == point);
        if !in_flow(at) || !in_flow(captured.0) { return None; }
        let parameters = concrete_root_parameters(root, instance)?;
        let mut ids = EvaluationIds::default();
        let (path, values) = arbitrary_scalars(&parameters, &PathCondition::default(), &mut ids)?;
        let mut observed = SingletonIndex::default();
        let SemanticLookup::Found(execution) = self.evaluate_core(
            EvalPurpose::RuntimeObservation, root, path, ready_inputs(&values), &mut ids,
            Memory::default(), PlaceObservations::default(), &mut NoDemands, instance, None, Arc::from([]),
            Some(RuntimeProbe::SingletonIndex { at, captured, observed: &mut observed }),
        ) else { return None; };
        if !execution.pending.is_empty() || !execution.represented_generators.is_empty() { return None; }
        match observed { SingletonIndex::Exact(value) => Some(value), _ => None }
    }

    fn compare_runtime_index_observation(
        &mut self, root: &Root, instance: Option<&SemanticInstanceId>, request: IndexRequest,
    ) -> RuntimeIndexRelation {
        use RuntimeIndexRelation::Unknown;
        let Some(parameters) = concrete_root_parameters(root, instance) else { return Unknown; };
        let mut ids = EvaluationIds::default();
        let Some((path, values)) = arbitrary_scalars(&parameters, &PathCondition::default(), &mut ids)
            else { return Unknown; };
        let mut observed = None;
        let SemanticLookup::Found(execution) = self.evaluate_core(
            EvalPurpose::RuntimeObservation, root, path, ready_inputs(&values), &mut ids,
            Memory::default(), PlaceObservations::default(), &mut NoDemands, instance, None, Arc::from([]), Some(RuntimeProbe::Index(request, &mut observed)),
        ) else { return Unknown; };
        if execution.pending.is_empty() { observed.unwrap_or(Unknown) } else { Unknown }
    }

    fn evaluate(
        &mut self, root: &Root, path: PathCondition, arguments: Arc<[RegionInput]>, ids: &mut EvaluationIds,
        memory: Memory<Value>, observations: PlaceObservations, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        self.evaluate_with_purpose(EvalPurpose::Check, root, path, arguments, ids, memory, observations, resolver)
    }

    pub(super) fn evaluate_with_purpose(
        &mut self, purpose: EvalPurpose, root: &Root, path: PathCondition,
        arguments: Arc<[RegionInput]>, ids: &mut EvaluationIds, memory: Memory<Value>,
        observations: PlaceObservations, resolver: &mut dyn RegionInputs,
    ) -> SemanticLookup<ExecutionPartition> {
        self.evaluate_core(purpose, root, path, arguments, ids, memory, observations, resolver, None, None, Arc::from([]), None)
    }

    fn evaluate_core(
        &mut self, purpose: EvalPurpose, root: &Root, path: PathCondition,
        arguments: Arc<[RegionInput]>, ids: &mut EvaluationIds, memory: Memory<Value>,
        observations: PlaceObservations, resolver: &mut dyn RegionInputs,
        explicit_instance: Option<&SemanticInstanceId>,
        binding_entry: Option<(ActivationTarget, SemanticSymbolId)>,
        root_captures: Arc<[CapturedCell]>,
        runtime_probe: Option<RuntimeProbe<'_>>,
    ) -> SemanticLookup<ExecutionPartition> {
        self.evaluate_core_from_trace(purpose, root, path, arguments, ids, memory, observations,
            resolver, explicit_instance, binding_entry, root_captures, runtime_probe, PathTrace::default(), None)
    }

    fn compile_parameter_default_result(
        &mut self, value: &ExecutionPartition, expected: &SemanticType,
    ) -> Option<CompileParameterValue> {
        if !value.pending.is_empty() || !value.terminal_paths.is_empty()
            || !value.observation_effects.is_empty() || !value.parameter_diagnostics.is_empty()
        { return None; }
        let mut constant = None;
        for returned in &value.returns {
            let [output] = returned.outputs.as_slice() else { return None; };
            let [typed]: [super::ConcreteCompileValue; 1] = self.concrete_compile_tuple(&returned.path,
                [(expected.clone(), output.clone())])?.try_into().ok()?;
            let output = CompileParameterValue::from_compile_observation(typed)?;
            if constant.as_ref().is_some_and(|previous| previous != &output) { return None; }
            constant = Some(output);
        }
        constant
    }

    fn evaluate_core_from_trace(
        &mut self, purpose: EvalPurpose, root: &Root, path: PathCondition,
        arguments: Arc<[RegionInput]>, ids: &mut EvaluationIds, memory: Memory<Value>,
        observations: PlaceObservations, resolver: &mut dyn RegionInputs,
        explicit_instance: Option<&SemanticInstanceId>,
        binding_entry: Option<(ActivationTarget, SemanticSymbolId)>,
        root_captures: Arc<[CapturedCell]>,
        mut runtime_probe: Option<RuntimeProbe<'_>>,
        trace: PathTrace,
        selected_target_requirement: Option<usize>,
    ) -> SemanticLookup<ExecutionPartition> {
        if purpose == EvalPurpose::RuntimeObservation && self.is_check_policy_scope() {
            return SemanticLookup::Unavailable;
        }
        let graph = match self.graph(root) {
            SemanticLookup::Found(graph) => graph,
            SemanticLookup::Absent => return SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
            SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
        };
        let select_root = match (root, binding_entry) {
            (_, Some((target, symbol))) if target.root() == *root =>
                Some((target, Some(SemanticInvocationTarget::Symbol(symbol)))),
            (_, Some(_)) => return SemanticLookup::Unavailable,
            (Root::Callable(template), None)
                if purpose == EvalPurpose::ParametricRoot && explicit_instance.is_none() && template.generic_arity != 0 =>
            {
                Some((ActivationTarget::ParametricRoot {
                    template: template.clone(),
                    type_arguments: (0..template.generic_arity).map(SemanticType::TypeParameter).collect(),
                }, None))
            }
            (Root::Callable(template), None) => explicit_instance.cloned().or_else(|| template.instance(vec![]))
                .map(|instance| (ActivationTarget::from(instance), None)),
            (_, None) => None,
        };
        let mut observations = observations;
        if purpose == EvalPurpose::ParametricRoot {
            observations.layout_scope = Some(ids.next());
        }
        let root_call = select_root
            .zip(arguments.iter().map(RegionInput::ready).map(|value| value.cloned()).collect::<Option<Vec<_>>>())
            .map(|((target, selector), values)| RootCall {
                activation: CallActivation::new(ids, target, values, (), path.clone(), &memory),
                selector,
                observations: observations.clone(),
            });
        let mut root_frame = Frame::new(Arc::clone(&graph), arguments, None, Arc::new(()));
        root_frame.instance = root_call.as_ref().map(|call| call.activation.target.clone());
        root_frame.attach_captures(root_captures);
        let entry_point = graph.entry();
        let demand_authority = Arc::clone(&root_frame.demand_authority);
        let mut initialized = observations.initialized;
        if let Root::ModuleInitialization(module) = root {
            if !initialized.contains(module) { Arc::make_mut(&mut initialized).insert(module.clone()); }
        }
        let immutable_entry = (purpose.observes_snapshot()).then(|| memory.clone());
        let first = Arrival {
            path, frames: vec![root_frame], memory, modules: observations.modules, initial_arrays: observations.initial_arrays,
            initialized, evidence: observations.evidence, operand_receipts: observations.operand_receipts,
            layout_scope: observations.layout_scope, snapshot_verified: immutable_entry.clone(),
            trace, failed_default: None,
        };
        let mut island = ExecutionIsland::new(first, entry_point, purpose, root_call,
            selected_target_requirement, demand_authority, immutable_entry, None, None,
            self.prepared.live_snapshot_token().clone());
        let mut suspended = Vec::<ExecutionIsland>::new();
        let mut default_sites = BTreeMap::<DefaultKey, Vec<usize>>::new();
        let mut checked_cycle_purity = HashMap::<SemanticInstanceId, bool>::new();
        // Only a static recipe is memoized within this live execution.
        // Its semantic reads use this run's ledger; permission from the
        // proof resolver is never memoized and is checked per activation.
        let mut generator_families = BTreeMap::<(SemanticInstanceId, SemanticType), Option<ArrayInitial>>::new();
        let mut repeated_cycle_groups = HashMap::<SemanticInstanceId, Option<Vec<SemanticTemplateId>>>::new();
        let mut repeated_parametric_groups =
            HashMap::<(SemanticTemplateId, Vec<SemanticType>), Option<Vec<SemanticTemplateId>>>::new();
        let mut exact_cycles = HashMap::<SemanticTemplateId, Option<ExactCycleCertificate>>::new();
        'islands: loop {
            let ExecutionIsland { work, result, demand_authority, immutable_entry,
                slice_finish, parent, narrowed_through, narrowed_away } = &mut island;
            let purpose = result.purpose;
            let mut static_resolver;
            let resolver: &mut dyn RegionInputs = if purpose.static_parameter() {
                static_resolver = StaticParameterInputs { host: resolver, has_artifact: purpose == EvalPurpose::StaticParameter };
                &mut static_resolver
            } else {
                resolver
            };
            let Some((point, mut state)) = work.next() else {
                // An empty gate is reportable once every arrival of
                // this activation is accounted for. Pending states on a
                // different, proven-disjoint corridor do not suppress it.
                if !narrowed_away.is_empty() {
                    let mut scheduled = false;
                    let mut blocked = Vec::new();
                    let complete = result.pending.is_empty();
                    // All pending corridors of this root traverse the same
                    // immutable CFG. Compute the reachable gates once, rather
                    // than walking it once per possible diagnostic.
                    let reachable = (!complete).then(|| self.reachable_pending_gates(result)).flatten();
                    for (scope, point, mut candidate) in narrowed_away.drain(..) {
                        if narrowed_through.contains(&scope) { continue; }
                        if !complete && !reachable.as_ref().is_some_and(|reachable| reachable.excludes(&scope)) {
                            blocked.push((scope, point, candidate));
                            continue;
                        }
                        let mut frame = candidate.frames.pop().expect("narrow output frame");
                        frame.returns_to = None;
                        candidate.frames = vec![frame];
                        work.schedule((point, candidate), None);
                        scheduled = true;
                    }
                    *narrowed_away = blocked;
                    if scheduled { continue; }
                }
                let Some(default) = parent.take() else { break 'islands; };
                let key = default.site.key();
                let depth = suspended.len();
                let depths = default_sites.get_mut(&key).expect("a live compile-time island index");
                assert_eq!(depths.pop(), Some(depth));
                if depths.is_empty() { default_sites.remove(&key); }
                let mut caller = suspended.pop().expect("a default has a retained caller island");
                let outcome = self.compile_parameter_default_result(result, &default.site.expected);
                for diagnostic in result.parameter_diagnostics.drain(..) {
                    if !caller.result.parameter_diagnostics.contains(&diagnostic) {
                        caller.result.parameter_diagnostics.push(diagnostic);
                    }
                }
                caller.resume_default(default, outcome);
                island = caller;
                continue 'islands;
            };
            let current_activation = active_activation(&state).cloned();
            // Preserve the actual enclosing call, not a trace-inferred
            // ordinal (the same callee can be reached at many call sites).
            let runtime_origin = if purpose == EvalPurpose::RuntimeObservation {
                match state.frames.as_slice() {
                    [outer] if outer.graph.root() == &result.entry_root => Some(RuntimePendingOrigin::OuterFrame),
                    [outer, child, ..] if outer.graph.root() == &result.entry_root => match &child.returns_to {
                        Some(Resume::Call { occurrence, .. }) =>
                            Some(RuntimePendingOrigin::SuspendedContinuation(Point::Execute(Node::Expression(*occurrence)))),
                        Some(Resume::CheckedAccess { resume, .. }) =>
                            Some(RuntimePendingOrigin::SuspendedContinuation(*resume)),
                        _ => None,
                    },
                    _ => None,
                }
            } else { None };
            let before = (result.pending.len(), result.terminal_paths.len());
            let mut immediate = None;
            let mut default_request = None;
            // A terminating branch of an erased argument is not a
            // terminating runtime path. This applies transitively to
            // helpers evaluated for its condition or authored output.
            let in_analysis_argument = matches!(point, Point::Execute(Node::Expression(_)))
                && state.frames.iter().any(|frame| !frame.contracts.is_empty());
            'step: {
                if state.failed_default.take() == Some(point) {
                    let root = state.frames.last().expect("deferred parameter caller").graph.root().clone();
                    result.pending.push(PendingExecution { root, trace: state.trace, point, path: state.path });
                    break 'step;
                }
                let frame = state.frames.last_mut().expect("live execution frame");
                if let (Some(entry), Some(verified)) = (immutable_entry.as_ref(), &mut state.snapshot_verified) {
                    // Cells used for private lexical bindings may be created
                    // and updated. Existing entry cells may be observed but
                    // never changed by this proof observation, even if a
                    // later instruction would write the same value back.
                    let changed = state.memory.changed_existing_since(verified, entry);
                    if changed == Some(true) {
                        result.observation_effects.push(ObservationEffect {
                            root: frame.graph.root().clone(), point, trace: state.trace.clone(), path: state.path.clone(),
                            kind: ObservationEffectKind::EntryStorage,
                        });
                    }
                    if changed != Some(false) {
                        result.pending.push(PendingExecution {
                            root: frame.graph.root().clone(), point, trace: state.trace, path: state.path,
                        });
                        break 'step;
                    }
                    *verified = state.memory.clone();
                }
                if frame.returns_to.is_none() {
                    match runtime_probe.as_mut().filter(|_| !purpose.static_parameter()) {
                        Some(RuntimeProbe::Index(request, result)) =>
                            observe_runtime_indices(frame, &state.path, point, request, result),
                        Some(RuntimeProbe::SingletonIndex { at, captured, observed }) => {
                            let frozen = &mut frame.frozen_indices[0];
                            if captured.0 == point {
                                frozen.record(one(&frame.values, captured.1));
                            }
                            if *at == point {
                                observed.observe(frozen.value().and_then(|value|
                                    ArrayIndex::observed(&state.path, value))
                                    .and_then(|index| index.singleton(&state.path)));
                            }
                        }
                        Some(RuntimeProbe::CallContinuations { desired, reached }) if desired.contains(&point) => {
                            reached.insert(point);
                        },
                        Some(RuntimeProbe::Corridor { start, edges, reached }) if !**reached => {
                            let cursor = frame.corridor.get_or_insert_with(|| Box::new(CorridorFrame::default()));
                            **reached = cursor.visit(*start, edges, point);
                        }
                        _ => (),
                    }
                }
                let graph = Arc::clone(&frame.graph);
                let root = graph.root();
                if point == Point::Terminal {
                    // The same scheduler accounts for an authored terminal
                    // control edge and a direct core.system_panic. A terminal
                    // path is not a result of a hypothetical argument or a
                    // replacement for a selected std requirement.
                    if terminal_observation_is_open(&state, purpose) {
                        result.pending.push(PendingExecution { root: root.clone(), point,
                            path: state.path, trace: state.trace });
                    } else {
                        result.terminal_paths.push((state.path, state.trace));
                    }
                    break 'step;
                }
                if let Point::PreviousValues(site) = point {
                    let assignment = match site {
                        SemanticAssignmentSite::Expression { occurrence } =>
                            self.expression_assignment(root, occurrence).map(|row|
                                (row.compound, row.outputs, row.destinations, row.unresolved_producer_arities)),
                        SemanticAssignmentSite::Block { block, item } =>
                            self.assignment_group(root, block, item).map(|row|
                                (row.compound, row.outputs, row.destinations, row.unresolved_producer_arities)),
                    };
                    let prepare = |frame: &Frame| {
                        let SemanticLookup::Found((compound, outputs, destinations, unresolved)) = assignment else { return None; };
                        if !unresolved.is_empty() || outputs.len() != destinations.len() { return None; }
                        if compound.is_some_and(|op| crate::scalar::integer_mode_policy::binary_policy(op).is_none())
                        { return None; }
                        let installs = outputs.iter().zip(&destinations).map(|(&(producer, lane), &destination)| {
                            let value = frame.values.get(&Node::Expression(producer))?.get(lane)?.clone();
                            let Value::Place(place) = one(&frame.values, Node::Place(destination))? else { return None; };
                            Some((place.clone(), value))
                        }).collect::<Option<Vec<_>>>()?;
                        Some((compound.is_some(), destinations, installs))
                    };
                    let (Some((compound, destinations, installs)), [edge]) = (prepare(frame), graph.successors(point)) else {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    };
                    let install = match site {
                        SemanticAssignmentSite::Expression { occurrence } => Point::Execute(Node::Expression(occurrence)),
                        SemanticAssignmentSite::Block { block, item } => Point::Install { block, item },
                    };
                    if edge.guard != Guard::Next || edge.to != install {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    }
                    if matches!(site, SemanticAssignmentSite::Block { .. }) && !compound {
                        work.schedule((install, state), current_activation.as_ref());
                        break 'step;
                    }
                    let mut rows = vec![(state.path.clone(), state.initial_arrays.clone(), Vec::<Value>::new())];
                    for (place, _) in &installs {
                        let mut next = Vec::new();
                        for (path, arrays, previous) in rows {
                            match self.read_place_from_prepare(place, &path, &state.memory, &arrays, ids) {
                                Some(read) => {
                                    for path in read.outside {
                                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace.clone(), point, path });
                                    }
                                    for (path, value, arrays) in read.values {
                                        let mut old = previous.clone();
                                        old.push(value);
                                        next.push((path, arrays, old));
                                    }
                                }
                                None => result.pending.push(PendingExecution {
                                    root: root.clone(), trace: state.trace.clone(), point, path,
                                }),
                            }
                        }
                        rows = next;
                    }
                    for (path, arrays, previous) in rows {
                        let mut next = state.clone();
                        next.path = path;
                        next.initial_arrays = arrays;
                        next.frames.last_mut().expect("assignment frame").expression_install =
                            Some(FrozenAssignment { site, installs: installs.clone(), destinations: destinations.clone(),
                                previous, compound, completed_lanes: 0 });
                        work.schedule((edge.to, next), current_activation.as_ref());
                    }
                    break 'step;
                }
                if let Some(frozen) = &frame.expression_install {
                    let sink = match frozen.site {
                        SemanticAssignmentSite::Expression { occurrence } => Point::Execute(Node::Expression(occurrence)),
                        SemanticAssignmentSite::Block { block, item } => Point::Install { block, item },
                    };
                    if point == sink && frozen.compound && frozen.completed_lanes < frozen.installs.len() {
                        let site = frozen.site;
                        let lane = frozen.completed_lanes;
                        let destination = frozen.destinations[lane];
                        let args = vec![frozen.previous[lane].clone(), frozen.installs[lane].1.clone()];
                        let type_arguments = frame.instance.as_ref().map_or(&[][..], ActivationTarget::type_arguments);
                        let SemanticLookup::Found(target) =
                            self.selected_compound_integer_mode(root, site, lane, type_arguments)
                        else {
                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                            break 'step;
                        };
                        let selected = ActivationTarget::Nominal(target.clone());
                        let SemanticLookup::Found(callee_graph) = self.graph(&selected.root()) else {
                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                            break 'step;
                        };
                        result.start_implicit(work, state, current_activation.as_ref(), ids, ImplicitCall {
                            site: ObservedCallSite::Compound { site, lane, destination },
                            graph: callee_graph, callee: SelectedCallee::Nominal(target.clone()),
                            selector: SemanticInvocationTarget::Instance(target), arguments: args, resume_at: None, allocator: None, region: RegionAcquisition::NotApplicable,
                        });
                        break 'step;
                    }
                }
                if let Point::Enter(Node::Expression(value)) = point {
                    let qualified = self.is_qualified_array_field_value(root, value);
                    if qualified != Some(false) {
                        let arguments = frame.instance.as_ref().map_or(&[][..], ActivationTarget::type_arguments);
                        let widest = graph.successors(Point::Leave(Node::Expression(value))).iter().any(|edge|
                            edge.to == (Point::MaterializeQualifiedArray { value }) && edge.guard == Guard::Next);
                        let site = if qualified == Some(true) { self.qualified_array_field(root, value, arguments) }
                            else { SemanticLookup::Unavailable };
                        let routable = widest || matches!(self.operation(root, value),
                            SemanticLookup::Found(operation) if matches!(operation.operation,
                                Op::GenerateArray | Op::ConstructArray | Op::SelectValue | Op::Match | Op::Block));
                        let Some(field) = (match site {
                            SemanticLookup::Found(field) if routable || field.existing_runtime_value => Some(field),
                            _ => None,
                        }) else {
                            // A context with no classified backing transfer
                            // cannot license an invented initializer result.
                            result.pending.push(PendingExecution { root: root.clone(),
                                trace: state.trace, point, path: state.path });
                            break 'step;
                        };
                        if value == field.authored_initializer { frame.qualified_array_commits.remove(&value); }
                    }
                }
                // A Build receipt cannot observe a guardless preview of a
                // reached checked operation. The source may be absent in a
                // standalone snapshot; keep only that guarded path open.
                let selected_access = purpose.erases_analysis_contracts()
                    || self.requires_checked_access_policy || self.prepared.checked_access_policy().is_some();
                let checked_at = match point {
                    Point::Leave(Node::Place(occurrence)) | Point::Execute(Node::Place(occurrence)) => Some(occurrence),
                    Point::Execute(Node::Expression(occurrence)) if selected_access && matches!(
                        frame.selected.get(&occurrence), Some(Selected::Core { operation: CoreOperationId::ArrayLen, .. })) =>
                        Some(occurrence),
                    Point::Leave(Node::Expression(occurrence)) if selected_access =>
                        match self.is_checked_access_expression_leave(root, occurrence) {
                            Some(true) => Some(occurrence),
                            Some(false) => None,
                            None => {
                                result.pending.push(PendingExecution { root: root.clone(),
                                    trace: state.trace, point, path: state.path });
                                break 'step;
                            }
                        },
                    _ => None,
                };
                if let Some(occurrence) = checked_at {
                    if frame.checked_access_after == Some(point) {
                        frame.checked_access_after = None;
                    } else if selected_access {
                        let type_arguments = frame.instance.as_ref().map_or(&[][..], ActivationTarget::type_arguments);
                        match self.checked_access_site(root, occurrence, type_arguments) {
                            SemanticLookup::Found(super::super::SemanticCheckedAccessSite::MatchNonNull { .. })
                                if frame.match_views.contains_key(&occurrence) =>
                            {
                                // The same Leave point is scheduled once
                                // more after partitioning the discriminant.
                                // Its view is created after the actual guard,
                                // and is erased by the next Execute of the
                                // scrutinee (including in a later iteration).
                            }
                            SemanticLookup::Found(site) if site.continuation(occurrence) == point => {
                                let ready = self.prepare_checked_access_call(site, occurrence, point, &state);
                                if let Some(call) = ready {
                                    result.start_implicit(work, state, current_activation.as_ref(), ids, call);
                                } else {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                }
                                break 'step;
                            }
                            SemanticLookup::Unavailable | SemanticLookup::AmbiguousModule => {
                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                break 'step;
                            }
                            _ => (),
                        }
                    }
                }
                let published_expression = match point {
                    Point::Leave(node @ Node::Expression(occurrence)) => Some((node, occurrence)),
                    Point::PublishQualifiedArray { value } => Some((Node::Expression(value), value)),
                    _ => None,
                };
                if let Some((node, occurrence)) = published_expression {
                    if let Some(backing) = frame.qualified_array_backings.remove(&occurrence) {
                        let arguments = frame.instance.as_ref().map_or(&[][..], ActivationTarget::type_arguments);
                        let SemanticLookup::Found(field) = self.qualified_array_field(root, occurrence, arguments) else {
                            result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace, path: state.path });
                            break 'step;
                        };
                        let generation = backing.view.generation.clone();
                        let installed = one(&frame.values, node).and_then(|value|
                            initialize_raw_array(backing, value, &state.path, &mut state.memory, ids));
                        let Some(installed) = installed else {
                            result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace, path: state.path });
                            break 'step;
                        };
                        frame.qualified_array_commits.insert(field.authored_initializer, generation);
                        frame.values.insert(node, vec![installed]);
                    } else if self.is_qualified_array_field_value(root, occurrence) == Some(true) {
                        let arguments = frame.instance.as_ref().map_or(&[][..], ActivationTarget::type_arguments);
                        if let SemanticLookup::Found(field) = self.qualified_array_field(root, occurrence, arguments) {
                            if field.existing_runtime_value {
                                // Contextual selection forwards the existing
                                // descriptor. It supplies no new acquisition,
                                // release authority, or array identity.
                                let Some(generation) = one(&frame.values, node).and_then(array_generation) else {
                                    result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace, path: state.path });
                                    break 'step;
                                };
                                frame.qualified_array_commits.insert(field.authored_initializer, generation.clone());
                            }
                        }
                    }
                    let awaits_widening = matches!(point, Point::Leave(_)) && graph.successors(point).iter().any(|edge|
                        edge.to == (Point::MaterializeQualifiedArray { value: occurrence }));
                    if !awaits_widening && resolver.wants_operand_observation(root, occurrence) {
                        if let (Some(outputs), SemanticLookup::Found(rows)) =
                            (frame.values.get(&node), self.operands(root, node))
                        {
                            let type_arguments: &[SemanticType] = frame.instance.as_ref().map_or(&[], ActivationTarget::type_arguments);
                            let operands = rows.into_iter().map(|row| {
                                let ty = match row.child {
                                    Node::Expression(ordinal) | Node::Place(ordinal) => match self.operation(root, ordinal) {
                                        SemanticLookup::Found(op) => op.ty.substitute_arguments(type_arguments),
                                        _ => None,
                                    },
                                    Node::Block(_) => None,
                                };
                                RegionObservedOperand { role: row.role, node: row.child, ty,
                                    values: frame.values.get(&row.child).map(Vec::as_slice) }
                            }).collect();
                            let id = ids.operand_observation();
                            Arc::make_mut(&mut state.operand_receipts).insert(id.clone());
                            resolver.observe_operands(RegionOperandObservation {
                                id: &id, root, occurrence, activation: current_activation.as_ref().or_else(||
                                    result.root_call.as_ref().map(|call| call.activation.id())),
                                path: &state.path, trace: &state.trace, memory: &state.memory,
                                operands, outputs,
                            });
                        }
                    }
                }
                if let Some(request) = self.demanded_input(root, point, frame, &state.memory) {
                    let observations = PlaceObservations::capture(&state);
                    let reader = state.frames.last().expect("demand lexical frame");
                    let (lexical, reader) = match &request {
                        DemandedInput::Parameter { .. } => (LexicalInputs::live(root, reader), None),
                        DemandedInput::Capture { lexical, .. } =>
                            (LexicalInputs::deferred(lexical), Some(LexicalInputs::live(root, reader))),
                    };
                    let input = RegionDemand { input: request.key(), root, point, path: &state.path,
                        memory: &state.memory, observations: &observations, lexical, reader,
                    };
                    let boundary = ids.input_boundary();
                    let outcomes = resolver.demand(self, input, ids);
                    match outcomes {
                        Some(outcomes) if !outcomes.is_empty() => {
                            let baseline = observation_coverage_domain(&state.path, &observations, &boundary,
                                outcomes.iter().map(|outcome| &outcome.observations));
                            let mut admitted = Vec::new();
                            for outcome in outcomes {
                                let Some(path) = state.path.intersection(&outcome.path) else { continue; };
                                let mut next = state.clone();
                                next.path = path;
                                let Some(initial_arrays) = merge_initial_arrays(
                                    &state.initial_arrays, &outcome.observations.initial_arrays,
                                ) else {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace.clone(),
                                        point, path: state.path.clone() });
                                    continue;
                                };
                                next.initial_arrays = initial_arrays;
                                merge_evidence(&mut next.evidence, &outcome.observations.evidence);
                                if let Some(cell) = request.memo() {
                                    if !next.memory.write(ids, cell, outcome.value.clone()) { continue; }
                                }
                                if let DemandedInput::Parameter { position, .. } = &request {
                                    let frame = next.frames.last_mut().expect("demand frame");
                                    Arc::make_mut(&mut frame.arguments)[*position] = RegionInput::Ready(outcome.value);
                                    frame.demand_count -= 1;
                                }
                                admitted.push(next.path.clone());
                                work.schedule((point, next), current_activation.as_ref());
                            }
                            let uncovered = baseline.map_or_else(|| vec![state.path.clone()],
                                |baseline| baseline.uncovered_by(admitted.iter()));
                            result.pending.extend(uncovered.into_iter().map(|path| PendingExecution {
                                root: root.clone(), point, trace: state.trace.clone(), path,
                            }));
                        }
                        _ => result.pending.push(PendingExecution {
                            root: root.clone(), trace: state.trace, point, path: state.path,
                        }),
                    }
                    break 'step;
                }
                if let Point::MaterializeGenerator { occurrence } = point {
                    if purpose.observes_snapshot() {
                        result.observation_effects.push(ObservationEffect {
                            root: root.clone(), point, trace: state.trace.clone(), path: state.path.clone(),
                            kind: ObservationEffectKind::Explicit(CoreOperationId::Alloc),
                        });
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    }
                    let request = (|| {
                        let SemanticLookup::Found((block, item, binding)) = self.generator_materialization(root, occurrence) else { return None; };
                        let [receiver] = binding.receivers.as_slice() else { return None; };
                        if binding.materialization != SemanticMaterialization::GeneratedArray
                            || !matches!(binding.initialization, SemanticBindingStep::Values { primary, .. } if primary == occurrence)
                        { return None; }
                        let input = self.generation_inputs(root, occurrence, frame, &state.path)?;
                        let SemanticLookup::Found(layout) = self.type_layout(root, &input.element) else { return None; };
                        let edges = graph.successors(point);
                        let success = *edges.iter().find(|edge| edge.guard == Guard::Materialized { success: true })?;
                        let failure = *edges.iter().find(|edge| edge.guard == Guard::Materialized { success: false })?;
                        if edges.len() != 2 { return None; }
                        let allocator_operand = match receiver.allocator {
                            Some(Node::Expression(operand)) => Some(operand), None => None, _ => return None,
                        };
                        Some((success, failure, block, item, allocator_operand, input, layout))
                    })();
                    let Some((success, failure, block, item, allocator_operand, input, layout)) = request else {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    };
                    if let Some(operand) = allocator_operand {
                        if let Some((returned, region)) = frame.allocator_returns.remove(&AllocatorSlot::Binding { block, item }) {
                            let release = frame.allocator_release.remove(&AllocatorSlot::Binding { block, item });
                            match returned {
                                Value::Null => (), // follow the exact failure edge below
                                Value::Place(SymbolicPlace::Raw { allocation, offset }) => {
                                    let valid = match initialized_cell(&allocation, &state.memory) {
                                        Some(Value::RawAllocation(data)) =>
                                            data.backing_range_for_value(&state.path, &offset, &input.extent.value(), &layout)
                                                .is_some_and(|test| state.path.fact(&test) == ConditionFact::AlwaysTrue),
                                        _ => false,
                                    };
                                    if !valid {
                                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                        break 'step;
                                    }
                                    let region = region.publish(&mut state.memory, ids, &input.element);
                                    frame.raw_array_initializers.insert((block, item), RawArrayInitialization {
                                        view: ReboundArray {
                                            generation: ids.array_instance(), region, extent: input.extent,
                                            element: input.element, layout, allocation, address: offset, release,
                                        },
                                        payload: RawArrayPayload::Generated,
                                    });
                                    state.trace.push(TraceStep::Branch { root: root.clone(), edge: success });
                                    work.schedule((success.to, state), current_activation.as_ref());
                                    break 'step;
                                }
                                _ => {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                    break 'step;
                                }
                            }
                        } else {
                            let maximum = u64::MAX.checked_div(layout.size).unwrap_or(u64::MAX);
                            let Some(valid) = input.extent.bounded_by(&state.path, &maximum.into()) else {
                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                break 'step;
                            };
                            let valid_paths = state.path.refine(&valid, true);
                            for path in state.path.refine(&valid, false) {
                                let mut next = state.clone();
                                next.path = path;
                                next.trace.push(TraceStep::Branch { root: root.clone(), edge: failure });
                                let frame = next.frames.last_mut().expect("overflowed materialization frame");
                                frame.allocator_release.remove(&AllocatorSlot::Binding { block, item });
                                frame.values.insert(Node::Expression(occurrence), vec![Value::NoAllocation]);
                                work.schedule((failure.to, next), current_activation.as_ref());
                            }
                            // The ordinary overflow/failure edge does not
                            // perform a null check or fetch a callback.
                            if selected_access && !valid_paths.is_empty() {
                                let frame = state.frames.last_mut().expect("generator acquisition frame");
                                if frame.checked_access_after == Some(point) {
                                    frame.checked_access_after = None;
                                } else {
                                    match self.prepare_allocator_access(root, operand, point, &state) {
                                        SemanticLookup::Found(call) => {
                                            for path in valid_paths {
                                                let mut next = state.clone();
                                                next.path = path;
                                                result.start_implicit(work, next, current_activation.as_ref(), ids, call.clone());
                                            }
                                            break 'step;
                                        }
                                        SemanticLookup::Absent => (),
                                        _ => {
                                            for path in valid_paths {
                                                result.pending.push(PendingExecution { root: root.clone(),
                                                    trace: state.trace.clone(), point, path });
                                            }
                                            break 'step;
                                        }
                                    }
                                }
                            }
                            let frame = state.frames.last_mut().expect("generator acquisition frame");
                            let callee = if valid_paths.is_empty() { None } else { (|| {
                                let (ty, value) = self.selected_allocator_value(root, operand, frame, &state.path, &state.modules, &state.memory)?;
                                let callee = self.allocator_callback(&ty, value.as_ref(), AllocatorField::Allocate)?;
                                if let Some(release) = self.allocator_callback(&ty, value.as_ref(), AllocatorField::Free) {
                                    frame.allocator_release.insert(AllocatorSlot::Binding { block, item }, release);
                                }
                                let SemanticLookup::Found(graph) = self.graph(&callee.target().root()) else { return None; };
                                Some((callee, graph, self.allocator_supports_free_all(&ty)))
                            })() };
                            let Some(bytes) = input.extent.byte_extent(layout.size) else {
                                for path in valid_paths {
                                    result.pending.push(PendingExecution {
                                        root: root.clone(), trace: state.trace.clone(), point, path,
                                    });
                                }
                                break 'step;
                            };
                            let align = Value::Integer(Term::constant(layout.alignment));
                            let allocator = self.allocator_slot_at(root, operand, frame, &state.path, &state.modules, &state.memory, false);
                            for path in valid_paths {
                                if let Some((callee, graph, supports_free_all)) = &callee {
                                    let mut next = state.clone();
                                    next.path = path;
                                    result.start_implicit(work, next, current_activation.as_ref(), ids, ImplicitCall {
                                        site: ObservedCallSite::Allocation { block, item, allocator_operand: operand },
                                        graph: Arc::clone(graph), callee: callee.clone(),
                                        selector: SemanticInvocationTarget::Core(CoreOperationId::Alloc),
                                        arguments: vec![bytes.clone(), align.clone()], resume_at: Some(point),
                                        allocator: allocator.clone(),
                                        region: RegionAcquisition::for_allocator(*supports_free_all, allocator.as_ref()),
                                    });
                                } else {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace.clone(), point, path });
                                }
                            }
                            break 'step;
                        }
                    } else {
                        let SemanticLookup::Found(target) = self.target_layout(root) else {
                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                            break 'step;
                        };
                        let Some(accepted) = super::raw::allocation_array_success(&state.path, &input.extent, &layout, target) else {
                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                            break 'step;
                        };
                        for path in accepted {
                            let mut next = state.clone();
                            next.path = path;
                            next.trace.push(TraceStep::Branch { root: root.clone(), edge: success });
                            work.schedule((success.to, next), current_activation.as_ref());
                        }
                    }
                    state.trace.push(TraceStep::Branch { root: root.clone(), edge: failure });
                    state.frames.last_mut().expect("materialization failure frame")
                        .values.insert(Node::Expression(occurrence), vec![Value::NoAllocation]);
                    work.schedule((failure.to, state), current_activation.as_ref());
                    break 'step;
                }
                if let Point::MaterializeQualifiedArray { value } = point {
                    if purpose.observes_snapshot() {
                        result.observation_effects.push(ObservationEffect {
                            root: root.clone(), point, trace: state.trace.clone(), path: state.path.clone(),
                            kind: ObservationEffectKind::Explicit(CoreOperationId::Alloc),
                        });
                        result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace, path: state.path });
                        break 'step;
                    }
                    let selected = (|| {
                        let arguments = frame.instance.as_ref().map_or(&[][..], ActivationTarget::type_arguments);
                        let SemanticLookup::Found(field) = self.qualified_array_field(root, value, arguments) else { return None; };
                        let Node::Expression(operand) = field.allocator else { return None; };
                        let SemanticLookup::Found(operation) = self.operation(root, value) else { return None; };
                        let value_node = Node::Expression(value);
                        let (extent, payload, enter) = match operation.operation {
                            Op::GenerateArray => {
                                let input = self.generation_inputs(root, value, frame, &state.path)?;
                                if input.element != field.element { return None; }
                                (input.extent, RawArrayPayload::Generated, Point::Iterate { generator: value })
                            }
                            Op::ConstructArray => {
                                let SemanticLookup::Found(operands) = self.operands(root, value_node) else { return None; };
                                let mut elements = operands.iter().map(|row| match row.role {
                                    Role::AggregateElement(slot) => Some((slot, row.child)), _ => None,
                                }).collect::<Option<Vec<_>>>()?;
                                elements.sort_unstable_by_key(|(slot, _)| *slot);
                                if elements.iter().enumerate().any(|(position, (slot, _))| position != *slot) { return None; }
                                let length = u64::try_from(elements.len()).ok()?;
                                match operation.ty.substitute_arguments(arguments)? {
                                    SemanticType::Array { element, length: typed_length }
                                        if *element == field.element && typed_length == length => (),
                                    SemanticType::RuntimeArray { element } if *element == field.element => (),
                                    _ => return None,
                                }
                                let ty = SemanticType::Array { element: Box::new(field.element.clone()), length };
                                let SemanticLookup::Found(layout) = self.type_layout(root, &ty) else { return None; };
                                let next = elements.first().map_or(Point::Execute(value_node), |(_, child)| Point::Enter(*child));
                                (ArrayIndex::from(Term::constant(length)), RawArrayPayload::Literal { ty, layout }, next)
                            }
                            _ if field.widened_length.is_some() => {
                                let length = field.widened_length?;
                                let ty = operation.ty.substitute_arguments(arguments)?;
                                let SemanticType::Array { element, length: checked } = &ty else { return None; };
                                if element.as_ref() != &field.element || *checked != length { return None; }
                                let extent = ArrayIndex::from(Term::constant(length));
                                let stored = one(&frame.values, value_node)?;
                                if !matches!(stored, Value::Place(_) | Value::Array(_) | Value::SparseArray(_)) { return None; }
                                let SemanticLookup::Found(layout) = self.type_layout(root, &ty) else { return None; };
                                let payload = RawArrayPayload::Widen { ty, layout };
                                (extent, payload, Point::PublishQualifiedArray { value })
                            }
                            _ => return None,
                        };
                        let mut leaf = &field.element;
                        while let SemanticType::Array { element, .. } = leaf { leaf = element; }
                        if leaf == &SemanticType::Primitive(SemanticPrimitive::Unit) { return None; }
                        let SemanticLookup::Found(layout) = self.type_layout(root, &field.element) else { return None; };
                        let edges = graph.successors(point);
                        if edges.len() != 2 { return None; }
                        let success = *edges.iter().find(|edge| edge.guard == Guard::Materialized { success: true })?;
                        let failure = *edges.iter().find(|edge| edge.guard == Guard::Materialized { success: false })?;
                        if success.to != enter || failure.to != Point::Terminal { return None; }
                        let slot = AllocatorSlot::Field { value, literal: field.literal, position: field.position, operand };
                        Some((slot, field, operand, extent, payload, layout, success, failure))
                    })();
                    let Some((slot, field, operand, extent, payload, layout, success, failure)) = selected else {
                        result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace, path: state.path });
                        break 'step;
                    };
                    if field.widened_length.is_some() && !frame.allocator_returns.contains_key(&slot)
                        && !frame.qualified_widen_entries.contains_key(&value)
                    {
                        let place = match one(&frame.values, Node::Expression(value)) {
                            Some(Value::Place(source)) => Some(source.clone()), _ => None,
                        };
                        frame.qualified_widen_entries.insert(value, QualifiedWidenSource { memory: state.memory.clone(), place });
                    }
                    if let Some((returned, region)) = frame.allocator_returns.remove(&slot) {
                        let release = frame.allocator_release.remove(&slot);
                        let copy_entry = frame.qualified_widen_entries.remove(&value);
                        if matches!(returned, Value::Null) {
                            // No source payload is read after failed backing.
                            state.trace.push(TraceStep::Branch { root: root.clone(), edge: failure });
                            work.schedule((failure.to, state), current_activation.as_ref());
                            break 'step;
                        }
                        let Value::Place(SymbolicPlace::Raw { allocation, offset }) = returned else {
                            result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace, path: state.path });
                            break 'step;
                        };
                        let mut copies = Vec::new();
                        if field.widened_length.is_none() || copy_entry.as_ref()
                            .is_some_and(|source| source.place.is_none() && state.memory.preserves_entry_cells(&source.memory))
                        {
                            copies.push((state.path.clone(), None, state.initial_arrays.clone()));
                        } else {
                            // The actual lowered copy reads its held place
                            // after allocation. Reuse the normal typed
                            // storage projection, not the earlier payload
                            // or a second evaluation of the place expression.
                            let read = copy_entry.as_ref().and_then(|source| self.read_place_from_prepare(
                                source.place.as_ref()?, &state.path, &state.memory, &state.initial_arrays, ids,
                            ));
                            let Some(read) = read else {
                                result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace, path: state.path });
                                break 'step;
                            };
                            result.pending.extend(read.outside.into_iter().map(|path| PendingExecution {
                                root: root.clone(), point, trace: state.trace.clone(), path,
                            }));
                            copies.extend(read.values.into_iter().map(|(path, value, observations)| (path, Some(value), observations)));
                        }
                        for (path, copied, observations) in copies {
                            let valid_source = copied.as_ref().is_none_or(|source| match (&payload, source) {
                                (RawArrayPayload::Widen { ty: SemanticType::Array { length, .. }, .. }, Value::Array(array)) =>
                                    array.length() == Term::constant(*length),
                                (RawArrayPayload::Widen { .. }, Value::SparseArray(array)) => array.cells.element == field.element
                                    && array.extent.condition(&path, &extent, Relation::Eq)
                                        .is_some_and(|same| path.fact(&same) == ConditionFact::AlwaysTrue),
                                _ => false,
                            });
                            let valid_destination = matches!(initialized_cell(&allocation, &state.memory), Some(Value::RawAllocation(data))
                                if data.backing_range_for_value(&path, &offset, &extent.value(), &layout)
                                    .is_some_and(|test| path.fact(&test) == ConditionFact::AlwaysTrue));
                            if !valid_source || !valid_destination {
                                result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace.clone(), path });
                                continue;
                            }
                            let mut next = state.clone();
                            next.path = path;
                            next.initial_arrays = observations;
                            let region = region.publish(&mut next.memory, ids, &field.element);
                            let frame = next.frames.last_mut().expect("widened or generated field frame");
                            if let Some(copied) = copied {
                                frame.values.insert(Node::Expression(value), vec![copied]);
                            }
                            frame.qualified_array_backings.insert(value, RawArrayInitialization {
                                view: ReboundArray { generation: ids.array_instance(), region, extent: extent.clone(),
                                    element: field.element.clone(), layout: layout.clone(), allocation: allocation.clone(),
                                    address: offset.clone(), release: release.clone() },
                                payload: payload.clone(),
                            });
                            next.trace.push(TraceStep::Branch { root: root.clone(), edge: success });
                            work.schedule((success.to, next), current_activation.as_ref());
                        }
                        break 'step;
                    }
                    let maximum = u64::MAX.checked_div(layout.size).unwrap_or(u64::MAX);
                    let Some(valid) = extent.bounded_by(&state.path, &maximum.into()) else {
                        result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace, path: state.path });
                        break 'step;
                    };
                    let valid_paths = state.path.refine(&valid, true);
                    for path in state.path.refine(&valid, false) {
                        let mut next = state.clone();
                        next.path = path;
                        next.trace.push(TraceStep::Branch { root: root.clone(), edge: failure });
                        work.schedule((failure.to, next), current_activation.as_ref());
                    }
                    if valid_paths.is_empty() { break 'step; }
                    let frame = state.frames.last_mut().expect("qualified array acquisition frame");
                    if selected_access {
                        if frame.checked_access_after == Some(point) {
                            frame.checked_access_after = None;
                        } else {
                            match self.prepare_allocator_access(root, value, point, &state) {
                                SemanticLookup::Found(call) => {
                                    for path in valid_paths {
                                        let mut next = state.clone();
                                        next.path = path;
                                        result.start_implicit(work, next, current_activation.as_ref(), ids, call.clone());
                                    }
                                    break 'step;
                                }
                                SemanticLookup::Absent => (),
                                _ => {
                                    result.pending.extend(valid_paths.into_iter().map(|path| PendingExecution {
                                        root: root.clone(), point, trace: state.trace.clone(), path,
                                    }));
                                    break 'step;
                                }
                            }
                        }
                    }
                    let frame = state.frames.last_mut().expect("qualified array acquisition frame");
                    let selection = (|| {
                        let (ty, instance) = self.selected_allocator_value(root, operand, frame, &state.path, &state.modules, &state.memory)?;
                        let callee = self.allocator_callback(&ty, instance.as_ref(), AllocatorField::Allocate)?;
                        let release = self.allocator_callback(&ty, instance.as_ref(), AllocatorField::Free);
                        let SemanticLookup::Found(graph) = self.graph(&callee.target().root()) else { return None; };
                        let bytes = extent.byte_extent(layout.size)?;
                        let alignment = Value::Integer(Term::constant(layout.alignment));
                        Some((callee, release, graph, bytes, alignment, self.allocator_supports_free_all(&ty)))
                    })();
                    let Some((callee, release, graph, bytes, alignment, supports_free_all)) = selection else {
                        result.pending.extend(valid_paths.into_iter().map(|path| PendingExecution {
                            root: root.clone(), point, trace: state.trace.clone(), path,
                        }));
                        break 'step;
                    };
                    if let Some(release) = release { frame.allocator_release.insert(slot, release); }
                    let allocator = self.allocator_slot_at(root, operand, frame, &state.path, &state.modules, &state.memory, false);
                    let region = RegionAcquisition::for_allocator(supports_free_all, allocator.as_ref());
                    let call = ImplicitCall {
                        site: ObservedCallSite::FieldAllocation { value, literal: field.literal, position: field.position,
                            allocator_operand: operand },
                        graph, callee, selector: SemanticInvocationTarget::Core(CoreOperationId::Alloc),
                        arguments: vec![bytes, alignment], resume_at: Some(point),
                        allocator, region,
                    };
                    for path in valid_paths {
                        let mut next = state.clone();
                        next.path = path;
                        result.start_implicit(work, next, current_activation.as_ref(), ids, call.clone());
                    }
                    break 'step;
                }
                if let Point::Iterate { generator } = point {
                    if !frame.generations.contains_key(&generator) {
                        let Some(input) = self.generation_inputs(root, generator, frame, &state.path) else {
                            result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace, path: state.path });
                            break 'step;
                        };
                        let count = input.extent.bounds(&state.path);
                        let exact = count.low.as_ref().filter(|low| Some(*low) == count.high.as_ref())
                            .and_then(|value| u64::try_from(value).ok());
                        if exact != Some(0) {
                            let certificate = if let SelectedCallee::Nominal(instance) = &input.factory {
                                if purpose == EvalPurpose::RuntimeObservation
                                    || resolver.permits_exact_generator(instance, &input.selector)
                                {
                                    generator_families.entry((instance.clone(), input.element.clone()))
                                        .or_insert_with(|| self.exact_generator_initial(instance, &input.element))
                                        .as_ref().map(|initial| (instance.clone(), initial.clone()))
                                } else { None }
                            } else { None };
                            let done = graph.successors(point).iter().find(|edge|
                                edge.guard == (Guard::Iteration { generator, more: false }));
                            if let (Some((factory, initial)), Some(done)) = (certificate, done) {
                                let Some(is_empty) = input.extent.against_constant(&state.path, &num_bigint::BigInt::ZERO, Relation::Eq) else {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                    break 'step;
                                };
                                let array = SparseArray { extent: input.extent.clone(), cells: super::ArrayCells::with_initial(
                                    ids.array_instance(), input.element.clone(), initial,
                                ) };
                                for empty in [true, false] {
                                    for path in state.path.refine(&is_empty, empty) {
                                        let mut next = state.clone();
                                        next.path = path;
                                        if !empty {
                                            result.represented_generators.insert(factory.template.clone());
                                            next.trace.push(TraceStep::ExactGenerator {
                                                caller: root.clone(), occurrence: generator, target: factory.clone(),
                                                extent: input.extent.clone(),
                                            });
                                        }
                                        next.frames.last_mut().expect("generated family result").values
                                            .insert(Node::Expression(generator), vec![Value::SparseArray(array.clone())]);
                                        work.schedule((done.to, next), current_activation.as_ref());
                                    }
                                }
                                break 'step;
                            }
                        }
                        let Some(count) = exact else {
                            // Even when the nonempty family still needs
                            // refinement, no factory invocation is reachable
                            // under the empty-array condition. Keep that
                            // path available to the downstream checker.
                            let Some(done) = graph.successors(point).iter().find(|edge|
                                edge.guard == (Guard::Iteration { generator, more: false })) else {
                                result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace, path: state.path });
                                break 'step;
                            };
                            let Some(is_empty) = input.extent.against_constant(&state.path, &num_bigint::BigInt::ZERO, Relation::Eq) else {
                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                break 'step;
                            };
                            for path in state.path.refine(&is_empty, true) {
                                let mut next = state.clone();
                                next.path = path;
                                let array = SparseArray::unwritten(ids.array_instance(), input.element.clone(), Term::constant(0));
                                next.frames.last_mut().expect("empty generated array").values
                                    .insert(Node::Expression(generator), vec![Value::SparseArray(array)]);
                                work.schedule((done.to, next), current_activation.as_ref());
                            }
                            result.pending.extend(state.path.refine(&is_empty, false).into_iter().map(|path| PendingExecution {
                                root: root.clone(), point, trace: state.trace.clone(), path,
                            }));
                            break 'step;
                        };
                        let array = SparseArray::unwritten(ids.array_instance(), input.element.clone(), input.extent);
                        frame.generations.insert(generator, Generation { factory: input.factory, selector: input.selector,
                            array, element: input.element, next: 0, count });
                    }
                    let generation = &frame.generations[&generator];
                    let more = generation.next < generation.count;
                    let Some(edge) = graph.successors(point).iter().find(|edge|
                        edge.guard == (Guard::Iteration { generator, more })) else {
                        result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace, path: state.path });
                        break 'step;
                    };
                    if more {
                        frame.selected.insert(generator, Selected::Concrete { callee: generation.factory.clone(),
                            selector: generation.selector.clone(), outputs: vec![generation.element.clone()] });
                    } else {
                        let complete = frame.generations.remove(&generator).expect("generated operand is complete");
                        frame.values.insert(Node::Expression(generator), vec![Value::SparseArray(complete.array)]);
                    }
                    work.schedule((edge.to, state), current_activation.as_ref());
                    break 'step;
                }
                if let Point::Dispatch { item } = point {
                    let Root::ModuleInitialization(module) = root else {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    };
                    let SemanticLookup::Found(Some(target)) = self.initialization_dispatch(module, item) else {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    };
                    let [edge] = graph.successors(point) else {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    };
                    if edge.guard != Guard::Next {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    }
                    if !state.initialized.contains(&target) {
                        Arc::make_mut(&mut state.initialized).insert(target.clone());
                        let address = Root::ModuleInitialization(target.clone());
                        let SemanticLookup::Found(scope) = self.graph(&address) else {
                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                            break 'step;
                        };
                        let start = scope.entry();
                        state.trace.push(TraceStep::Dispatch { from: module.clone(), item, into: target });
                        state.frames.push(Frame::new(scope, Arc::from([]), Some(Resume::Initialization { resume: edge.to }), Arc::clone(demand_authority)));
                        work.schedule((start, state), current_activation.as_ref());
                    } else {
                        work.schedule((edge.to, state), current_activation.as_ref());
                    }
                    break 'step;
                }
                if let Point::MaterializeBinding { block, item } = point {
                    if purpose.observes_snapshot() {
                        result.observation_effects.push(ObservationEffect {
                            root: root.clone(), point, trace: state.trace.clone(), path: state.path.clone(),
                            kind: ObservationEffectKind::Explicit(CoreOperationId::Alloc),
                        });
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    }
                    // These are Prepare's pre-initializer edges, not guards
                    // added to running code. Other ownership/materialization
                    // protocols must execute their actual callbacks.
                    let request = (|| {
                        let SemanticLookup::Found(binding) = self.binding_install(root, block, item) else { return None; };
                        let [receiver] = binding.receivers.as_slice() else { return None; };
                        let arguments = frame.instance.as_ref().map_or(&[][..], ActivationTarget::type_arguments);
                        let ty = receiver.ty.substitute_arguments(arguments)?;
                        if binding.materialization != SemanticMaterialization::BeforeInitializer {
                            return None;
                        }
                        let widens = matches!(&ty, SemanticType::RuntimeArray { .. });
                        let physical_type = match ty {
                            SemanticType::RuntimeArray { element } => {
                                // Widening a fixed literal does not allocate
                                // the size of a runtime array descriptor.
                                let SemanticBindingStep::Values { primary, .. } = binding.initialization else { return None; };
                                let SemanticLookup::Found(source) = self.operation(root, primary) else { return None; };
                                if source.operation != Op::ConstructArray { return None; }
                                let literal = source.ty.substitute_arguments(arguments)?;
                                if !matches!(&literal, SemanticType::Array { element: actual, .. } if actual == &element) {
                                    return None;
                                }
                                literal
                            }
                            ty @ (SemanticType::Struct { .. } | SemanticType::Array { .. }) => ty,
                            _ => return None,
                        };
                        let SemanticLookup::Found(layout) = self.type_layout(root, &physical_type) else { return None; };
                        let [first, second] = graph.successors(point) else { return None; };
                        let (success, failure) = match (first.guard, second.guard) {
                            (Guard::Materialized { success: true }, Guard::Materialized { success: false }) => (*first, *second),
                            (Guard::Materialized { success: false }, Guard::Materialized { success: true }) => (*second, *first),
                            _ => return None,
                        };
                        let size = Term::constant(layout.size);
                        let align = Value::Integer(Term::constant(layout.alignment));
                        let allocator_operand = match receiver.allocator {
                            Some(Node::Expression(operand)) => Some(operand), None => None, _ => return None,
                        };
                        Some((receiver.storage.clone(), success, failure, size, align, allocator_operand, widens, physical_type, layout))
                    })();
                    let Some((storage, success, failure, size, align, allocator_operand, widens, payload, layout)) = request else {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    };
                    if let Some(operand) = allocator_operand {
                        match frame.allocator_returns.remove(&AllocatorSlot::Binding { block, item }) {
                            Some((Value::Null, _)) => { frame.allocator_release.remove(&AllocatorSlot::Binding { block, item }); }
                            Some((Value::Place(SymbolicPlace::Raw { allocation, offset }), region)) if widens => {
                                let release = frame.allocator_release.remove(&AllocatorSlot::Binding { block, item });
                                let backing = (|| {
                                    let SemanticType::Array { element, length } = &payload else { return None; };
                                    let extent = Term::constant(*length);
                                    let SemanticLookup::Found(element_layout) = self.type_layout(root, element) else { return None; };
                                    let Some(Value::RawAllocation(data)) = initialized_cell(&allocation, &state.memory)
                                        else { return None; };
                                    let contained = data.backing_range(&state.path, &offset, &extent, &element_layout)?;
                                    if state.path.fact(&contained) != ConditionFact::AlwaysTrue { return None; }
                                    let region = region.publish(&mut state.memory, ids, element);
                                    Some(RawArrayInitialization {
                                        view: ReboundArray {
                                            generation: ids.array_instance(), region, extent: extent.into(), element: (**element).clone(),
                                            layout: element_layout, allocation, address: offset, release,
                                        },
                                        payload: RawArrayPayload::Literal { ty: payload, layout },
                                    })
                                })();
                                let Some(backing) = backing else {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                    break 'step;
                                };
                                frame.raw_array_initializers.insert((block, item), backing);
                                frame.materialized.insert((block, item), true);
                                state.trace.push(TraceStep::Branch { root: root.clone(), edge: success });
                                work.schedule((success.to, state), current_activation.as_ref());
                                break 'step;
                            }
                            Some((Value::Place(SymbolicPlace::Raw { allocation, offset }), region)) => {
                                let release = frame.allocator_release.remove(&AllocatorSlot::Binding { block, item });
                                let contained = match initialized_cell(&allocation, &state.memory) {
                                    Some(Value::RawAllocation(data)) => data.span(&state.path, &offset, &layout)
                                        .is_some_and(|test| state.path.fact(&test) == ConditionFact::AlwaysTrue),
                                    _ => false,
                                };
                                if !contained {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                    break 'step;
                                }
                                let region = region.publish(&mut state.memory, ids, &payload);
                                frame.raw_object_initializers.insert((block, item), BackedStorage {
                                    generation: ids.array_instance(), region, allocation, address: offset, ty: payload, layout, release,
                                });
                                frame.materialized.insert((block, item), true);
                                state.trace.push(TraceStep::Branch { root: root.clone(), edge: success });
                                work.schedule((success.to, state), current_activation.as_ref());
                                break 'step;
                            }
                            // A successful callback needs a typed view of
                            // its actual raw backing, never a fresh cell.
                            Some(_) => {
                                frame.allocator_release.remove(&AllocatorSlot::Binding { block, item });
                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                break 'step;
                            }
                            None => {
                                if selected_access {
                                    if frame.checked_access_after == Some(point) {
                                        frame.checked_access_after = None;
                                    } else {
                                        match self.prepare_allocator_access(root, operand, point, &state) {
                                            SemanticLookup::Found(call) => {
                                                result.start_implicit(work, state, current_activation.as_ref(), ids, call);
                                                break 'step;
                                            }
                                            SemanticLookup::Absent => (),
                                            _ => {
                                                result.pending.push(PendingExecution { root: root.clone(),
                                                    trace: state.trace, point, path: state.path });
                                                break 'step;
                                            }
                                        }
                                    }
                                }
                                let frame = state.frames.last_mut().expect("binding acquisition frame");
                                let Some((ty, value)) = self.selected_allocator_value(root, operand, frame, &state.path, &state.modules, &state.memory) else {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                    break 'step;
                                };
                                let Some(callee) = self.allocator_callback(&ty, value.as_ref(), AllocatorField::Allocate) else {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                    break 'step;
                                };
                                if let Some(release) = self.allocator_callback(&ty, value.as_ref(), AllocatorField::Free) {
                                    frame.allocator_release.insert(AllocatorSlot::Binding { block, item }, release);
                                }
                                let target = callee.target();
                                let SemanticLookup::Found(callee_graph) = self.graph(&target.root()) else {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                    break 'step;
                                };
                                let allocator = self.allocator_slot_at(root, operand, frame, &state.path, &state.modules, &state.memory, false);
                                let region = RegionAcquisition::for_allocator(self.allocator_supports_free_all(&ty), allocator.as_ref());
                                result.start_implicit(work, state, current_activation.as_ref(), ids, ImplicitCall {
                                    site: ObservedCallSite::Allocation { block, item, allocator_operand: operand },
                                    graph: callee_graph, callee, selector: SemanticInvocationTarget::Core(CoreOperationId::Alloc),
                                    arguments: vec![Value::Integer(size), align], resume_at: None, allocator, region,
                                });
                                break 'step;
                            }
                        }
                    } else {
                        let SemanticLookup::Found(target) = self.target_layout(root) else {
                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                            break 'step;
                        };
                        let Some(accepted) = super::raw::allocation_requests(&state.path, &super::RawByteAddress::at(size), &align, target) else {
                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                            break 'step;
                        };
                        for (path, _) in accepted {
                            let mut next = state.clone();
                            next.path = path;
                            next.trace.push(TraceStep::Branch { root: root.clone(), edge: success });
                            next.frames.last_mut().expect("materialization frame").materialized.insert((block, item), true);
                            work.schedule((success.to, next), current_activation.as_ref());
                        }
                    }
                    let slot = SymbolicPlace::Unbound(storage);
                    let frame = state.frames.last_mut().expect("materialization failure frame");
                    if !update_place(self, slot, Value::NoAllocation, frame, &mut state.modules, &mut state.memory, &state.initial_arrays, &state.path, ids) {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    };
                    frame.materialized.insert((block, item), false);
                    state.trace.push(TraceStep::Branch { root: root.clone(), edge: failure });
                    work.schedule((failure.to, state), current_activation.as_ref());
                    break 'step;
                }
                if let Point::AnalysisGate { occurrence, condition } = point {
                    let selected = frame.contracts.get(&occurrence).map(|(kind, entry)| (*kind, entry.clone()));
                    let formula = one(&frame.values, Node::Expression(condition)).and_then(Value::as_bool).cloned();
                    let success = graph.successors(point).iter().find(|edge| edge.guard == (Guard::Analysis { reporting: false }));
                    let report = graph.successors(point).iter().find(|edge| edge.guard == (Guard::Analysis { reporting: true }));
                    let (Some((kind, entry)), Some(formula), Some(success), Some(report)) = (selected, formula, success, report) else {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    };
                    let scope = (root.clone(), occurrence, current_activation.clone().or_else(||
                        result.root_call.as_ref().map(|row| row.activation.id().clone())));
                    if kind == Contract::Narrow {
                        result.narrow_discards.extend(state.path.refine(&formula, false).into_iter().map(|path| NarrowDiscard {
                            root: root.clone(), occurrence, path, trace: state.trace.clone(),
                        }));
                    }
                    let (survivors, output_states) = match kind.transfer([ArrivingCondition {
                        path: state.path.clone(), condition: formula,
                    }]) {
                        ContractPaths::Continue(paths) => (paths, Vec::new()),
                        ContractPaths::Failure { continuing, output_states } => (continuing, output_states),
                        ContractPaths::Unreachable => (Vec::new(), Vec::new()),
                    };
                    if kind == Contract::Narrow && !survivors.is_empty() {
                        narrowed_through.insert(scope.clone());
                    }
                    // A saved ancestor gate means this calculation is
                    // part of an erased predicate/report, not an ordinary
                    // path through the selected requirement policy.
                    let ordinary_requirement = kind == Contract::Require
                        && state.frames.split_last().is_some_and(|(current, ancestors)|
                            current.contracts.len() == 1 && ancestors.iter().all(|frame| frame.contracts.is_empty()));
                    let reached_target_requirement = ordinary_requirement
                        && result.selected_target_requirement == Some(occurrence)
                        && state.frames.len() == 1 && root == &result.entry_root;
                    let reached_access_requirement = ordinary_requirement.then(||
                        state.frames.iter().rposition(|frame|
                            matches!(frame.returns_to, Some(Resume::CheckedAccess { .. })))).flatten();
                    for path in survivors {
                        let mut next = state.clone();
                        next.path = path;
                        if reached_target_requirement {
                            next.trace.push(TraceStep::TargetRequirementSatisfied { root: root.clone(), occurrence });
                        }
                        next.memory = entry.memory.clone();
                        next.modules = entry.modules.clone();
                        next.initialized = entry.initialized.clone();
                        if let Some(guard) = reached_access_requirement {
                            next.frames[guard].access_requirement_satisfied = true;
                        }
                        let owner = next.frames.last_mut().expect("analysis continuation");
                        owner.locals = entry.locals.clone();
                        owner.contracts.remove(&occurrence);
                        owner.values.insert(Node::Expression(occurrence), vec![Value::Unit]);
                        work.schedule((success.to, next), current_activation.as_ref());
                    }
                    // A survivor in this same activation already proves
                    // this narrow gate does not need its authored output.
                    // Discards remain recorded above for proof observation.
                    let needs_report = kind != Contract::Narrow || !narrowed_through.contains(&scope);
                    for path in output_states.into_iter().filter(|_| needs_report) {
                        let mut next = state.clone();
                        next.path = path;
                        next.trace.push(TraceStep::Contract { root: root.clone(), occurrence, kind });
                        if kind == Contract::Narrow {
                            narrowed_away.push((scope.clone(), report.to, next));
                        } else {
                            work.schedule((report.to, next), current_activation.as_ref());
                        }
                    }
                    break 'step;
                }
                if let Point::AnalysisReport { occurrence, output } = point {
                    let kind = frame.contracts.get(&occurrence).map(|(kind, _)| *kind);
                    let value = one(&frame.values, Node::Expression(output)).cloned();
                    let output_type = match self.operation(root, output) {
                        SemanticLookup::Found(operation) => operation.ty.substitute_arguments(
                            frame.instance.as_ref().map_or(&[], ActivationTarget::type_arguments)),
                        _ => None,
                    };
                    let observations = PlaceObservations::capture_for_report(&state, self.prepared);
                    match (kind, value, output_type) {
                        (Some(kind), Some(value @ (Value::AnalysisRecord(_) | Value::Record(_))), Some(ty)) =>
                            result.contract_failures.push(ContractFailure {
                                root: root.clone(), occurrence, kind, path: state.path, trace: state.trace,
                                output: AnalysisOperand { ty, value }, observations,
                            }),
                        _ => result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path }),
                    }
                    break 'step;
                }
                // Callable selection precedes evaluation of its arguments.
                if let Point::SelectInvocation { occurrence } = point {
                    let SemanticLookup::Found(invocation) = self.invocation(root, occurrence) else {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    };
                    let substitutions = frame.instance.as_ref().map_or(&[][..], |instance| instance.type_arguments());
                    let instantiate_types = |types: &[SemanticType]| types.iter()
                        .map(|ty| ty.substitute_arguments(substitutions)).collect::<Option<Vec<_>>>();
                    let Some(outputs) = instantiate_types(&invocation.signature.outputs) else {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    };
                    let selected = match invocation.target.clone() {
                        SemanticInvocationTarget::Indirect => {
                            let selected = (|| {
                                let SemanticLookup::Found(operation) = self.operation(root, occurrence) else { return None; };
                                if operation.operation != Op::InvokePlace { return None; }
                                let SemanticLookup::Found(operands) = self.operands(root, Node::Expression(occurrence))
                                    else { return None; };
                                let mut places = operands.iter().filter(|row| row.role == Role::IndexedCallablePlace);
                                let place = places.next()?.child;
                                if places.next().is_some() { return None; }
                                let Value::Place(place) = one(&frame.values, place)? else { return None; };
                                let [after] = graph.successors(point) else { return None; };
                                if after.guard != Guard::Next { return None; }
                                let signature = SemanticType::Callable {
                                    parameters: instantiate_types(&invocation.signature.inputs)?,
                                    outputs: outputs.clone(),
                                };
                                let read = self.read_place_from_prepare(place, &state.path, &state.memory, &state.initial_arrays, ids)?;
                                Some((*after, signature, read))
                            })();
                            let Some((after, signature, selected)) = selected else {
                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                break 'step;
                            };
                            result.pending.extend(selected.outside.into_iter().map(|path| PendingExecution {
                                root: root.clone(), trace: state.trace.clone(), point, path,
                            }));
                            for (path, value, initial_arrays) in selected.values {
                                let Some(callee) = callable_value(&value, &signature) else {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace.clone(), point, path });
                                    continue;
                                };
                                let mut next = state.clone();
                                next.path = path;
                                next.initial_arrays = initial_arrays;
                                // Freeze this actual callable before any
                                // argument can replace its array slot.
                                next.frames.last_mut().expect("indexed callable frame").selected.insert(occurrence,
                                    Selected::Concrete { callee, selector: SemanticInvocationTarget::Indirect, outputs: outputs.clone() });
                                work.schedule((after.to, next), current_activation.as_ref());
                            }
                            break 'step;
                        }
                        ref selector @ SemanticInvocationTarget::Instance(ref instance) => Selected::Concrete {
                            callee: SelectedCallee::Nominal(instance.clone()), selector: selector.clone(), outputs,
                        },
                        selector @ SemanticInvocationTarget::Template { .. } => {
                            let SemanticInvocationTarget::Template { target, arguments } = &selector else { unreachable!() };
                            let Some(callee) = (|| {
                                let resolved = instantiate_types(arguments)?;
                                if let Some(instance) = target.instance(resolved.clone()) {
                                    return Some(SelectedCallee::Nominal(instance));
                                }
                                // The frame, not the evaluation purpose, owns
                                // these scoped type binders. A proof observation
                                // can use a prepared parametric lexical frame
                                // without turning it into a concrete call.
                                if matches!(purpose, EvalPurpose::RuntimeObservation | EvalPurpose::SummaryProbe)
                                    || !substitutions.iter().any(SemanticType::has_type_parameters)
                                    || resolved.len() != target.generic_arity
                                {
                                    return None;
                                }
                                let SemanticType::Callable { parameters, outputs: selected_outputs } =
                                    target.signature.substitute_arguments(&resolved)? else { return None; };
                                if selected_outputs != outputs || parameters != instantiate_types(&invocation.signature.inputs)? {
                                    return None;
                                }
                                Some(SelectedCallee::Parametric { template: target.clone(), type_arguments: resolved.into() })
                            })() else {
                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                break 'step;
                            };
                            Selected::Concrete { callee, selector, outputs }
                        }
                        SemanticInvocationTarget::External { symbol, link } => {
                            let Some(inputs) = instantiate_types(&invocation.signature.inputs) else {
                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                break 'step;
                            };
                            Selected::External { symbol, link, inputs, outputs }
                        }
                        SemanticInvocationTarget::Core(CoreOperationId::CompParam) => {
                            // Compile-time inputs are selected from the
                            // admitted package snapshot; never execute the
                            // name/default as a runtime call argument.
                            let resolved = (|| {
                                let prepared = self.prepared_compile_parameter(root, occurrence, substitutions)?;
                                let selection = resolver.compile_parameter(prepared.site())?;
                                let selected = prepared.resolve(self, selection);
                                if let Some(diagnostic) = prepared.diagnostic(&selected) {
                                    if !result.parameter_diagnostics.contains(&diagnostic) {
                                        result.parameter_diagnostics.push(diagnostic);
                                    }
                                }
                                let value = match selected {
                                    SelectedCompileParameter::Constant(value) => value,
                                    SelectedCompileParameter::EvaluateDefault { occurrence: default } => {
                                        let scope = match purpose {
                                            EvalPurpose::RuntimeObservation | EvalPurpose::StaticParameter =>
                                                StaticDefaultScope::Ordinary,
                                            EvalPurpose::IndependentStaticParameter =>
                                                StaticDefaultScope::IndependentContinuation,
                                            EvalPurpose::Check | EvalPurpose::ParametricRoot
                                            | EvalPurpose::SnapshotObservation | EvalPurpose::ProofConditioned => {
                                                let current = resolver.current_artifact(PreparedSourceSite {
                                                    root, occurrence, canonical: &prepared.location,
                                                });
                                                let site = || CompileParameterDefaultSite {
                                                    root, occurrence, type_arguments: substitutions, expected: &prepared.expected,
                                                    location: &prepared.location,
                                                };
                                                // Independent package certificates cover ordinary
                                                // roots and their live calls, not arbitrary logical
                                                // snapshots of the same function/body.
                                                let ordinary_package_site = matches!(purpose, EvalPurpose::Check | EvalPurpose::ParametricRoot)
                                                    && !matches!(root, Root::ModuleInitialization(_));
                                                if current.is_some() || ordinary_package_site {
                                                    if let Some(receipt) = resolver.compiled_parameter_default(site()) {
                                                        let value = receipt.resolve(self.prepared, site(), current.as_deref())?;
                                                        return compile_parameter_value(&prepared.expected, value);
                                                    }
                                                }
                                                if current.is_some() || matches!(root, Root::ModuleInitialization(_)) { return None; }
                                                StaticDefaultScope::Independent
                                            }
                                            _ => return None,
                                        };
                                        let node = Node::Expression(default);
                                        let start = Point::Enter(node);
                                        if frame.graph.successors(start).is_empty() { return None; }
                                        default_request = Some((start, Point::Leave(node), RuntimeResolvedParameterSite {
                                            root: root.clone(), occurrence, type_arguments: substitutions.to_vec(),
                                            location: prepared.location.clone(), name: prepared.name.clone(),
                                            expected: prepared.expected.clone(),
                                        }, scope));
                                        return None;
                                    }
                                    _ => return None,
                                };
                                compile_parameter_value(&prepared.expected, value)
                            })();
                            if let Some((start, finish, site, scope)) = default_request.take() {
                                let key = site.key();
                                let depth = suspended.len();
                                let repeated = default_sites.get(&key).is_some_and(|depths|
                                    depths.iter().rev().filter_map(|&index| {
                                        if index == depth { parent.as_ref() }
                                        else { suspended.get(index).and_then(|island| island.parent.as_ref()) }
                                    }).any(|prior| prior.repeats(point, &state)));
                                if repeated {
                                    // This actual compile-time dependency returned to its own
                                    // unchanged demand. Do not spin, hand it an invented value,
                                    // or claim a language diagnostic without one authored.
                                    result.pending.push(PendingExecution { root: site.root, trace: state.trace,
                                        point, path: state.path });
                                    break 'step;
                                }
                                default_sites.entry(key).or_default().push(depth + 1);
                                let child = ExecutionIsland::parameter_default(state, point, start, finish, site,
                                    self.prepared.live_snapshot_token().clone(), scope);
                                suspended.push(std::mem::replace(&mut island, child));
                                continue 'islands;
                            }
                            if let Some(value) = resolved {
                                let node = Node::Expression(occurrence);
                                state.frames.last_mut().expect("compiled parameter caller").values.insert(node, vec![value]);
                                work.schedule((Point::Leave(node), state), current_activation.as_ref());
                            } else {
                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace,
                                    point, path: state.path });
                            }
                            break 'step;
                        }
                        SemanticInvocationTarget::Core(op @ (CoreOperationId::Require | CoreOperationId::Narrow)) => {
                            if let Some(continuation) = purpose.erased_contract_continuation(op, occurrence) {
                                frame.values.insert(Node::Expression(occurrence), vec![Value::Unit]);
                                work.schedule((continuation, state), current_activation.as_ref());
                                break 'step;
                            }
                            let kind = if op == CoreOperationId::Require { Contract::Require } else { Contract::Narrow };
                            frame.contracts.insert(occurrence, (kind, SavedContractEntry {
                                memory: state.memory.clone(), modules: state.modules.clone(), locals: frame.locals.clone(),
                                initialized: state.initialized.clone(),
                            }));
                            match graph.successors(point) {
                                [edge] if edge.guard == Guard::Next => work.schedule((edge.to, state), current_activation.as_ref()),
                                _ => result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path }),
                            }
                            break 'step;
                        }
                        SemanticInvocationTarget::Core(operation) => {
                            let ty = match outputs.as_slice() {
                                [] => SemanticType::Primitive(SemanticPrimitive::Unit),
                                [ty] => ty.clone(),
                                _ => {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                    break 'step;
                                }
                            };
                            let Some((type_arguments, inputs)) = instantiate_types(&invocation.type_arguments)
                                .zip(instantiate_types(&invocation.signature.inputs)) else {
                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                break 'step;
                            };
                            Selected::Core { operation, ty, inputs, type_arguments }
                        }
                        selector => {
                            let Some(callee) = self.observed_callable(&invocation, frame, &state.path, &state.modules, &state.memory) else {
                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                break 'step;
                            };
                            Selected::Concrete { callee, selector, outputs }
                        }
                    };
                    frame.selected.insert(occurrence, selected);
                } else if let Point::Execute(Node::Expression(ordinal)) = point {
                    frame.match_views.remove(&ordinal);
                    if graph.successors(Point::Leave(Node::Expression(ordinal))).iter().any(|edge|
                        edge.to == (Point::MaterializeQualifiedArray { value: ordinal }) && edge.guard == Guard::Next)
                    {
                        if let Some(place) = self.fixed_widen_source_place(root, ordinal, frame,
                            &state.modules, &state.memory, &state.path, &state.initial_arrays)
                        {
                            // The source producer evaluates its address at
                            // this point. The allocator runs before Copy
                            // actually reads the source array bytes.
                            let node = Node::Expression(ordinal);
                            frame.values.insert(node, vec![Value::Place(place)]);
                            work.schedule((Point::Leave(node), state), current_activation.as_ref());
                            break 'step;
                        }
                    }
                    let mut missing_shift_policy = false;
                    let selected = frame.selected.remove(&ordinal).or_else(|| {
                        if !self.prepared.has_integer_mode_bindings() { return None; }
                        let SemanticLookup::Found(op) = self.operation(root, ordinal) else { return None; };
                        if !matches!(op.operation, Op::Binary(operator)
                            if crate::scalar::integer_mode_policy::binary_policy(operator).is_some())
                        { return None; }
                        let type_arguments = frame.instance.as_ref().map_or(&[][..], ActivationTarget::type_arguments);
                        let target = match self.selected_integer_mode(root, ordinal, type_arguments) {
                            SemanticLookup::Found(target) => target,
                            SemanticLookup::Absent => return None,
                            _ => {
                                missing_shift_policy = matches!(op.operation, Op::Binary(Bin::ShiftLeft | Bin::ShiftRight));
                                return None;
                            }
                        };
                        let SemanticType::Callable { outputs, .. } = &target.template.signature else { return None; };
                        let outputs = outputs.clone();
                        Some(Selected::IntegerMode { target, outputs })
                    });
                    if missing_shift_policy {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        break 'step;
                    }
                    if let Some(selected) = selected {
                        let args = if let Some(generation) = frame.generations.get(&ordinal) {
                            Some(vec![Value::Integer(Term::constant(generation.next))])
                        } else if matches!(&selected, Selected::IntegerMode { .. }) {
                            (|| {
                                let SemanticLookup::Found(operands) = self.operands(root, Node::Expression(ordinal))
                                    else { return None; };
                                let value = |role| {
                                    let node = operands.iter().find(|operand| operand.role == role)?.child;
                                    one(&frame.values, node).cloned()
                                };
                                Some(vec![value(Role::BinaryLeft)?, value(Role::BinaryRight)?])
                            })()
                        } else {
                            self.call_arguments(root, ordinal, frame)
                        };
                        let Some(mut args) = args else {
                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                            break 'step;
                        };
                        let projected_release = if !purpose.observes_snapshot()
                            && matches!(&selected, Selected::Core { operation: CoreOperationId::Free, .. })
                        {
                            self.direct_backed_field_release(root, ordinal, frame, &state.path, &state.memory, &args)
                        } else { None };
                        let mut callback_allocator = None;
                        let (callee, selector, output_types) = match selected {
                            Selected::Concrete { callee, selector, outputs } => (callee, selector, outputs),
                            Selected::IntegerMode { target, outputs } => (
                                SelectedCallee::Nominal(target.clone()), SemanticInvocationTarget::Instance(target), outputs,
                            ),
                            Selected::External { symbol, link, inputs, outputs } => {
                                if purpose.observes_snapshot() {
                                    result.observation_effects.push(ObservationEffect {
                                        root: root.clone(), point, trace: state.trace.clone(), path: state.path.clone(),
                                        kind: ObservationEffectKind::External,
                                    });
                                    result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace, path: state.path });
                                    break 'step;
                                }
                                if inputs.len() != args.len() {
                                    result.pending.push(PendingExecution { root: root.clone(), point, trace: state.trace, path: state.path });
                                    break 'step;
                                }
                                let (admitted, mut open_rows) = if link.requires_unsafe {
                                    (Vec::new(), vec![state.path.clone()])
                                } else {
                                    partition_scalar_boundary(&state.path, &inputs, &args, &outputs)
                                };
                                let mut domains = Vec::new();
                                let mut classified = Vec::new();
                                for path in admitted {
                                    if let Some(rows) = self.complete_inputs(&outputs, path.clone(), ids) {
                                        domains.extend(rows);
                                        classified.push(path);
                                    } else {
                                        open_rows.push(path);
                                    }
                                }
                                state.trace.push(TraceStep::External { caller: root.clone(), occurrence: ordinal,
                                    target: symbol.clone() });
                                let selector = SemanticInvocationTarget::External { symbol: symbol.clone(), link: link.clone() };
                                let target = ActivationTarget::External { symbol, link };
                                let activation = CallActivation::new(ids, target, args, (), state.path.clone(), &state.memory);
                                let id = activation.id().clone();
                                let observation = result.calls.len();
                                result.register_call(ObservedCall {
                                    caller: root.clone(), site: ObservedCallSite::Expression(ordinal), selector, activation,
                                    parent_activation: current_activation.clone().or_else(||
                                        result.root_call.as_ref().map(|row| row.activation.id().clone())),
                                    observations: PlaceObservations::capture(&state), trace: state.trace.clone(),
                                });
                                // The typed invocation is one activation on
                                // these original arguments. Unclassified rows
                                // have no fabricated return or memory snapshot.
                                let open = !open_rows.is_empty() || in_analysis_argument && !classified.is_empty();
                                for path in open_rows {
                                    result.pending.push(PendingExecution { root: root.clone(), point,
                                        path, trace: state.trace.clone() });
                                }
                                let mut parked = Vec::new();
                                let node = Node::Expression(ordinal);
                                for (path, values) in domains {
                                    let mut next = state.clone();
                                    next.path = path;
                                    let row = result.call_returns.len();
                                    result.call_returns.push(ReturningState {
                                        activation: id.clone(), outputs: values.clone(), path: next.path.clone(),
                                        memory: next.memory.clone(), observations: PlaceObservations::capture(&next),
                                        trace: next.trace.clone(),
                                    });
                                    next.frames.last_mut().expect("external result frame").values.insert(node, values);
                                    parked.push((row, (Point::Leave(node), next)));
                                }
                                // An ABI declaration does not promise that
                                // its implementation returns. Keep this
                                // possibility only on the classified rows.
                                let terminating = if in_analysis_argument { 0 } else { classified.len() };
                                for path in classified {
                                    if in_analysis_argument {
                                        result.pending.push(PendingExecution { root: root.clone(), point,
                                            path, trace: state.trace.clone() });
                                    } else {
                                        result.terminal_paths.push((path, state.trace.clone()));
                                    }
                                }
                                immediate = Some(work.classified_boundary(id, current_activation.as_ref(), observation,
                                    parked, terminating, open));
                                break 'step;
                            }
                            Selected::Core { operation: CoreOperationId::Free, .. }
                                if !purpose.observes_snapshot() && (projected_release.is_some() || has_owned_backing(&args, &state.memory)) =>
                            {
                                let Some((release, raw, descriptor)) = projected_release.or_else(|| owned_backing_release(&args, &state.memory)) else {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                    break 'step;
                                };
                                frame.release_on_return.insert(ordinal, descriptor);
                                args = vec![Value::Place(raw)];
                                (release, SemanticInvocationTarget::Core(CoreOperationId::Free),
                                    vec![SemanticType::Primitive(SemanticPrimitive::Unit)])
                            }
                            Selected::Core { operation: CoreOperationId::FreeAll, inputs, .. }
                                if !purpose.observes_snapshot() =>
                            {
                                let Some(callee) = self.observed_free_all(&inputs, &args) else {
                                    result.pending.push(PendingExecution {
                                        root: root.clone(), trace: state.trace, point, path: state.path,
                                    });
                                    break 'step;
                                };
                                // The checked allocator argument selects the
                                // callable field. The actual callback has no
                                // implicit positional receiver or arguments.
                                if let SemanticLookup::Found(operands) = self.operands(root, Node::Expression(ordinal)) {
                                    if let Some(Node::Expression(operand)) = operands.iter().find(|row|
                                        row.role == Role::CallArgument(0)).map(|row| row.child)
                                    {
                                        callback_allocator = self.allocator_slot_at(root, operand, frame, &state.path, &state.modules, &state.memory, true);
                                    }
                                }
                                let owner = callback_allocator.as_ref().map(ObservedAllocatorSlot::region_origin);
                                let Some(close) = state.memory.prepare_region_close(owner.as_ref()) else {
                                    result.pending.push(PendingExecution {
                                        root: root.clone(), trace: state.trace, point, path: state.path,
                                    });
                                    break 'step;
                                };
                                if let Some(close) = close {
                                    if !state.memory.begin_region_close(&close) {
                                        result.pending.push(PendingExecution {
                                            root: root.clone(), trace: state.trace, point, path: state.path,
                                        });
                                        break 'step;
                                    }
                                    frame.region_close_on_return.insert(ordinal, close);
                                }
                                args.clear();
                                (callee, SemanticInvocationTarget::Core(CoreOperationId::FreeAll),
                                    vec![SemanticType::Primitive(SemanticPrimitive::Unit)])
                            }
                            Selected::Core { operation, ty, inputs, type_arguments } => {
                                if purpose.observes_snapshot() && matches!(operation,
                                    CoreOperationId::Store | CoreOperationId::Free | CoreOperationId::FreeAll
                                    | CoreOperationId::Alloc | CoreOperationId::Rebind | CoreOperationId::Invalidate
                                    | CoreOperationId::SystemPanic | CoreOperationId::DeclareArtifact)
                                {
                                    result.observation_effects.push(ObservationEffect {
                                        root: root.clone(), point, trace: state.trace.clone(), path: state.path.clone(),
                                        kind: ObservationEffectKind::Explicit(operation),
                                    });
                                    result.pending.push(PendingExecution { root: root.clone(), point,
                                        trace: state.trace, path: state.path });
                                    break 'step;
                                }
                                if operation == CoreOperationId::Source {
                                    let location = match self.location(root, ordinal) {
                                        SemanticLookup::Found(location) if args.is_empty() && in_analysis_argument => Some(location),
                                        _ => None,
                                    };
                                    let source = location.as_ref().and_then(|canonical| {
                                        let metadata = resolver.source_metadata(PreparedSourceSite {
                                            root, occurrence: ordinal, canonical,
                                        })?;
                                        (metadata.original.source == canonical.source
                                            && metadata.original.range.start <= metadata.original.range.end
                                            && !metadata.ast_selector.is_empty()
                                            && !metadata.language_version.is_empty()
                                            && !metadata.file_hash.is_empty()).then_some(metadata)
                                    });
                                    if let Some(source) = source {
                                        let node = Node::Expression(ordinal);
                                        frame.values.insert(node, vec![source.into_value()]);
                                        work.schedule((Point::Leave(node), state), current_activation.as_ref());
                                    } else {
                                        result.pending.push(PendingExecution { root: root.clone(), point,
                                            path: state.path, trace: state.trace });
                                    }
                                    break 'step;
                                }
                                if matches!(operation, CoreOperationId::ThisArtifactId | CoreOperationId::DeclareArtifact) {
                                    let name = match (operation, args.as_slice()) {
                                        (CoreOperationId::DeclareArtifact, [value]) => {
                                            let name = match inputs.as_slice() {
                                                [ty] => self.observed_utf8_text(ty, value, &state.path),
                                                _ => None,
                                            };
                                            name.map(|name| {
                                                result.declared_artifacts.entry((root.clone(), ordinal)).and_modify(|known| {
                                                    if known.as_ref().is_some_and(|before| before != &name) { *known = None; }
                                                }).or_insert_with(|| Some(Arc::clone(&name)));
                                                name
                                            })
                                        }
                                        (CoreOperationId::ThisArtifactId, []) => match self.location(root, ordinal) {
                                            SemanticLookup::Found(location) => resolver.current_artifact(PreparedSourceSite {
                                                root, occurrence: ordinal, canonical: &location,
                                            }),
                                            _ => None,
                                        },
                                        _ => None,
                                    };
                                    if let Some(name) = name {
                                        let node = Node::Expression(ordinal);
                                        frame.values.insert(node, vec![Value::ArtifactId(name)]);
                                        work.schedule((Point::Leave(node), state), current_activation.as_ref());
                                    } else {
                                        result.pending.push(PendingExecution {
                                            root: root.clone(), point, trace: state.trace, path: state.path,
                                        });
                                    }
                                    break 'step;
                                }
                                if operation == CoreOperationId::SystemPanic && args.is_empty() {
                                    if terminal_observation_is_open(&state, purpose) {
                                        result.pending.push(PendingExecution { root: root.clone(), point,
                                            path: state.path, trace: state.trace });
                                    } else {
                                        result.terminal_paths.push((state.path, state.trace));
                                    }
                                    break 'step;
                                }
                                if let Some(transfer) = super::raw::transfer(self, root, operation, &ty,
                                    &type_arguments, &args, &state.path, &state.memory, ids)
                                {
                                    let node = Node::Expression(ordinal);
                                    for path in transfer.open {
                                        result.pending.push(PendingExecution { root: root.clone(), point,
                                            trace: state.trace.clone(), path });
                                    }
                                    for (path, value, memory) in transfer.values {
                                        let mut next = state.clone();
                                        next.path = path;
                                        next.memory = memory;
                                        next.frames.last_mut().expect("raw operation frame").values.insert(node, vec![value]);
                                        work.schedule((Point::Leave(node), next), current_activation.as_ref());
                                    }
                                    break 'step;
                                }
                                if operation == CoreOperationId::Load {
                                    let loaded = match args.as_slice() {
                                        [Value::Place(place)] => self.read_place_from_prepare(place, &state.path, &state.memory, &state.initial_arrays, ids),
                                        _ => None,
                                    };
                                    match loaded {
                                        Some(loaded) => {
                                            let node = Node::Expression(ordinal);
                                            for path in loaded.outside {
                                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace.clone(), point, path });
                                            }
                                            for (path, value, observations) in loaded.values {
                                                let mut next = state.clone();
                                                next.path = path;
                                                next.initial_arrays = observations;
                                                next.frames.last_mut().expect("core load").values.insert(node, vec![value]);
                                                work.schedule((Point::Leave(node), next), current_activation.as_ref());
                                            }
                                        }
                                        None => result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path }),
                                    }
                                    break 'step;
                                }
                                if operation == CoreOperationId::Rebind {
                                    let prepared = (|| {
                                        let [Value::Place(place),
                                             Value::Place(SymbolicPlace::Raw { allocation, offset }),
                                             length] = args.as_slice() else { return None; };
                                        let length = ArrayIndex::observed(&state.path, length)?;
                                        let [SemanticType::CheckedReference { inner, .. }, _, _] = inputs.as_slice()
                                            else { return None; };
                                        let SemanticType::RuntimeArray { element } = inner.as_ref() else { return None; };
                                        let mut release = None;
                                        let mut region = None;
                                        let mut previous_generation = None;
                                        let actual_element = match place {
                                            SymbolicPlace::ArrayView { .. } => {
                                                let backing = observe_place(place, &state.memory)?;
                                                previous_generation = array_generation(backing).cloned();
                                                if let Value::ReboundArray(backing) = backing {
                                                    // Rebinding changes the address and generation, not the
                                                    // allocator owner already captured at materialization.
                                                    release = backing.release.clone();
                                                    region = backing.region.clone();
                                                }
                                                live_array_element(backing)?
                                            },
                                            // Reacquiring &binding is different from using a
                                            // stale view, even after manual invalidation.
                                            SymbolicPlace::Cell(_) | SymbolicPlace::Field { .. } | SymbolicPlace::Payload { .. } => {
                                                let previous = invalidated_descriptor(place, &state.memory)?;
                                                release = previous.release.clone();
                                                region = previous.region.clone();
                                                &previous.element
                                            }
                                            _ => return None,
                                        };
                                        if actual_element != element.as_ref() || region.as_ref().is_some_and(|region| !state.memory.region_view_is_available(region)) { return None; }
                                        let Value::RawAllocation(data) = initialized_cell(allocation, &state.memory)?
                                            else { return None; };
                                        let SemanticLookup::Found(layout) = self.type_layout(root, element) else { return None; };
                                        let range = data.backing_range_for_value(&state.path, offset, &length.value(), &layout)?;
                                        Some((range, place.clone(), allocation.clone(), offset.clone(), length,
                                            element.as_ref().clone(), layout, release, region, previous_generation))
                                    })();
                                    let Some((range, place, allocation, address, extent, element, layout, release, region, previous_generation)) = prepared else {
                                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                        break 'step;
                                    };
                                    for path in state.path.refine(&range, false) {
                                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace.clone(), point, path });
                                    }
                                    for path in state.path.refine(&range, true) {
                                        let mut next = state.clone();
                                        next.path = path;
                                        let value = Value::ReboundArray(Arc::new(ReboundArray {
                                            generation: ids.array_instance(), region: region.clone(), extent: extent.clone(), element: element.clone(), layout: layout.clone(),
                                            allocation: allocation.clone(), address: address.clone(), release: release.clone(),
                                        }));
                                        let frame = next.frames.last_mut().expect("rebind frame");
                                        let installed = match &place {
                                            // The request already checked this exact invalid slot
                                            // and the newly supplied raw extent and type.
                                            SymbolicPlace::Cell(cell) => next.memory.write(ids, cell, value),
                                            _ => update_place(self, place.clone(), value, frame, &mut next.modules, &mut next.memory, &next.initial_arrays, &next.path, ids),
                                        };
                                        if installed && previous_generation.as_ref().is_none_or(|generation|
                                            next.memory.retire_allocation_view(generation.clone()))
                                        {
                                            let node = Node::Expression(ordinal);
                                            frame.values.insert(node, vec![Value::Unit]);
                                            work.schedule((Point::Leave(node), next), current_activation.as_ref());
                                        } else {
                                            result.pending.push(PendingExecution {
                                                root: root.clone(), trace: next.trace, point, path: next.path,
                                            });
                                        }
                                    }
                                    break 'step;
                                }
                                if matches!(operation, CoreOperationId::Store | CoreOperationId::Free
                                    | CoreOperationId::Invalidate)
                                {
                                    let written = match (operation, args.as_slice()) {
                                        (CoreOperationId::Store, [Value::Place(place), value]) => update_place(self,
                                            place.clone(), value.clone(), frame, &mut state.modules,
                                            &mut state.memory, &state.initial_arrays, &state.path, ids,
                                        ),
                                        (CoreOperationId::Free | CoreOperationId::Invalidate, [Value::Place(SymbolicPlace::Cell(cell))]) =>
                                            state.memory.observe(cell).is_some_and(|row|
                                                !matches!(row.state, CellState::Initialized(Value::InvalidatedArray(_))))
                                                && state.memory.release(ids, cell),
                                        (CoreOperationId::Invalidate,
                                            [Value::Place(place @ SymbolicPlace::ArrayView { source, .. })]) => {
                                            let invalidation = observe_place(place, &state.memory).and_then(|value| {
                                                let element = live_array_element(value)?.clone();
                                                let release = match value {
                                                    Value::ReboundArray(array) => array.release.clone(),
                                                    _ => None,
                                                };
                                                let region = match value { Value::ReboundArray(array) => array.region.clone(), _ => None };
                                                Some((InvalidatedArray { element, region, release }, array_generation(value)?.clone()))
                                            });
                                            if let Some((invalidation, generation)) = invalidation {
                                                let value = Value::InvalidatedArray(Arc::new(invalidation));
                                                let installed = match source.as_ref() {
                                                    SymbolicPlace::Cell(cell) => state.memory.write(ids, cell, value),
                                                    SymbolicPlace::Field { .. } | SymbolicPlace::Payload { .. } =>
                                                        update_place(self, source.as_ref().clone(), value, frame,
                                                            &mut state.modules, &mut state.memory, &state.initial_arrays, &state.path, ids),
                                                    _ => false,
                                                };
                                                installed && state.memory.retire_allocation_view(generation)
                                            } else { false }
                                        }
                                        (CoreOperationId::Free,
                                            [Value::Place(place @ SymbolicPlace::ArrayView { source, .. })])
                                            if matches!(observe_place(place, &state.memory), Some(Value::SparseArray(_))) => {
                                            matches!(source.as_ref(), SymbolicPlace::Cell(cell) if state.memory.release(ids, cell))
                                        }
                                        _ => false,
                                    };
                                    if written {
                                        let node = Node::Expression(ordinal);
                                        frame.values.insert(node, vec![Value::Unit]);
                                        work.schedule((Point::Leave(node), state), current_activation.as_ref());
                                    } else {
                                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                    }
                                    break 'step;
                                }
                                if matches!(operation, CoreOperationId::SizeOf | CoreOperationId::AlignOf) {
                                    let observed = match type_arguments.as_slice() {
                                        [requested] if args.is_empty() => {
                                            match self.type_layout(root, requested) {
                                                SemanticLookup::Found(layout) => Some(Value::Integer(Term::constant(match operation {
                                                    CoreOperationId::SizeOf => layout.size, _ => layout.alignment,
                                                }))),
                                                SemanticLookup::Unavailable => (|| {
                                                    let SemanticType::TypeParameter(parameter) = requested.layout_measure_operand(operation) else { return None; };
                                                    let scope = state.layout_scope.as_ref()?.clone();
                                                    let SemanticLookup::Found(target) = self.target_layout(root) else { return None; };
                                                    Some(Value::DependentLayout(DependentLayout {
                                                        scope, target, parameter: *parameter, operation, wrapping_offset: 0,
                                                    }))
                                                })(),
                                                _ => None,
                                            }
                                        },
                                        _ => None,
                                    };
                                    if let Some(value) = observed {
                                        let node = Node::Expression(ordinal);
                                        frame.values.insert(node, vec![value]);
                                        work.schedule((Point::Leave(node), state), current_activation.as_ref());
                                    } else {
                                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                    }
                                    break 'step;
                                }
                                let backed_raw_cast = if operation == CoreOperationId::PointerCast
                                    && matches!(ty, SemanticType::RawPointer(_)) {
                                    match args.as_slice() {
                                        [Value::Place(place)] => backed_place_geometry(self, root, place, &state.path, &state.memory)
                                            .map(|(object, _, _, offset)| Value::Place(SymbolicPlace::Raw {
                                                allocation: object.allocation.clone(), offset,
                                            })),
                                        _ => None,
                                    }
                                } else { None };
                                let outcomes = if let Some(value) = backed_raw_cast {
                                    Some(vec![(state.path.clone(), value)])
                                } else if operation == CoreOperationId::ArrayLen {
                                    self.observed_array_extent(root, &state.path, &args, &state.memory, &state.initial_arrays)
                                        .map(|extent| vec![(state.path.clone(), extent)])
                                } else if operation == CoreOperationId::Bitcast
                                    && (matches!(ty, SemanticType::Struct { .. }) || matches!(inputs.as_slice(), [SemanticType::Struct { .. }]))
                                {
                                    match (inputs.as_slice(), args.as_slice()) {
                                        ([source], [value]) => self.bitcast_packed_value(source, &ty, value, &state.path)
                                            .map(|value| vec![(state.path.clone(), value)]),
                                        _ => None,
                                    }
                                } else {
                                    mechanical_core(operation, &ty, &inputs, &state.path, &args, &state.memory)
                                };
                                let Some((outcomes, unresolved)) = outcomes.map(|rows| (rows, Vec::new()))
                                    .or_else(|| partition_defined_division(operation, &ty, &inputs, &state.path, &args, &state.memory))
                                    .or_else(|| partition_null_pointer_cast(operation, &ty, &state.path, &args))
                                else {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                    break 'step;
                                };
                                for path in unresolved {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace.clone(), point, path });
                                }
                                let node = Node::Expression(ordinal);
                                for (path, value) in outcomes {
                                    let mut next = state.clone();
                                    next.path = path;
                                    next.frames.last_mut().expect("core invocation frame").values.insert(node, vec![value]);
                                    work.schedule((Point::Leave(node), next), current_activation.as_ref());
                                }
                                break 'step;
                            }
                        };
                        let selected_target = callee.target();
                        let target = selected_target.root();
                        // A recursive call may change its types without changing
                        // the underlying template. Track the exact application;
                        // an open growing-type recurrence is not an execution of
                        // arbitrarily many guessed concrete specializations.
                        let parameterized = selected_target.parametric_application();
                        let mut prior = None;
                        let mut changed_binders = false;
                        // A lexical slice borrows frame data but does
                        // not call that frame's body. Counting the carrier
                        // as an active invocation would cut a real inner
                        // call (possibly of the same template with a new
                        // argument) before its default state is observed.
                        let first_invocation = usize::from(slice_finish.is_some());
                        for ancestor in state.frames[first_invocation..].iter().rev() {
                            if ancestor.instance.as_ref() == Some(&selected_target) {
                                prior = Some(ancestor);
                                break;
                            }
                            if let (Some((template, arguments)), Some((active, args))) =
                                (parameterized, ancestor.instance.as_ref().and_then(ActivationTarget::parametric_application))
                            {
                                if template == active {
                                    if arguments == args { prior = Some(ancestor); }
                                    else { changed_binders = true; }
                                    break;
                                }
                            }
                        }
                        if changed_binders {
                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                            break 'step;
                        }
                        // Reaching the same application alone is not a return,
                        // failure, or a certified repeated state.
                        if let Some(prior) = prior {
                            let previous = match &prior.returns_to {
                                Some(Resume::Call { activation, .. } | Resume::Compound { activation, .. } | Resume::Allocation { activation, .. } | Resume::CheckedAccess { activation, .. }) => Some(activation.clone()),
                                _ => result.root_call.as_ref().map(|call| call.activation.id().clone()),
                            };
                            let same_arguments = args.len() == prior.arguments.len()
                                && args.iter().zip(prior.arguments.iter()).all(|(entered, prior)|
                                    prior.ready().is_some_and(|earlier| state.path.same_observed_value(entered, earlier)));
                            let unchanged_entry = same_arguments && !in_analysis_argument && previous.as_ref().and_then(|previous| {
                                result.root_call.as_ref().map(|call| &call.activation)
                                    .filter(|activation| activation.id() == previous)
                                    .or_else(|| result.observed_call(previous).map(|(_, call)| &call.activation))
                            }).is_some_and(|earlier| state.memory.preserves_entry_cells(earlier.entry_memory())
                                && repeat_inputs_are_stable(&state, earlier.id()));
                            let cycle = DeferredCycle {
                                caller: root.clone(), occurrence: ordinal,
                                caller_activation: current_activation.clone().or_else(||
                                    result.root_call.as_ref().map(|call| call.activation.id().clone())),
                                previous, selector, output_types,
                                activation: CallActivation::new(ids, selected_target.clone(), args, (),
                                    state.path.clone(), &state.memory),
                                observations: PlaceObservations::capture(&state), trace: state.trace.clone(),
                            };
                            let nonreturn = unchanged_entry.then(|| match &selected_target {
                                ActivationTarget::Nominal(callee)
                                    if matches!(purpose, EvalPurpose::Check | EvalPurpose::RuntimeObservation | EvalPurpose::SnapshotObservation)
                                        && selected_exact_nominal_repeat(&cycle.selector, callee,
                                            state.frames.last().and_then(|caller| caller.instance.as_ref())
                                                .map_or(&[], ActivationTarget::type_arguments)) =>
                                {
                                    let group = repeated_cycle_groups.entry(callee.clone()).or_insert_with(||
                                        self.readonly_template_applications(
                                            (callee.template.clone(), callee.type_arguments.clone()), false, false, true, selected_access,
                                        )).as_ref()?;
                                    (matches!(purpose, EvalPurpose::RuntimeObservation | EvalPurpose::SnapshotObservation)
                                        || resolver.permits_proven_nonreturn(group))
                                        .then(|| TraceStep::ProvenNonReturn { caller: root.clone(), occurrence: ordinal, target: callee.clone() })
                                }
                                ActivationTarget::ParametricCall { template, type_arguments }
                                    if matches!(purpose, EvalPurpose::Check | EvalPurpose::ParametricRoot | EvalPurpose::SnapshotObservation)
                                        && matches!(&cycle.selector, SemanticInvocationTarget::Template { target, .. } if target == template) =>
                                {
                                    let key = (template.clone(), type_arguments.to_vec());
                                    let group = repeated_parametric_groups.entry(key.clone()).or_insert_with(||
                                        self.readonly_template_applications(key, false, true, true, selected_access)).as_ref()?;
                                    (purpose == EvalPurpose::SnapshotObservation || resolver.permits_proven_nonreturn(group))
                                        .then(|| TraceStep::ParametricNonReturn {
                                        caller: root.clone(), occurrence: ordinal, template: template.clone(),
                                        type_arguments: Arc::clone(type_arguments),
                                    })
                                }
                                _ => None,
                            }).flatten();
                            if let Some(trace) = nonreturn {
                                // The exact repeated deterministic path has no
                                // result, and never supplies a proof conclusion.
                                state.trace.push(trace);
                                let activation = cycle.activation;
                                let id = activation.id().clone();
                                let observation = result.calls.len();
                                result.register_call(ObservedCall {
                                    caller: root.clone(), site: ObservedCallSite::Expression(ordinal), selector: cycle.selector, activation,
                                    parent_activation: cycle.caller_activation,
                                    observations: PlaceObservations::capture(&state), trace: state.trace.clone(),
                                });
                                let slot = result.register_completion(CallCompletion { activation: id, observation,
                                    returning: 0, return_rows: vec![], terminating: 1, open: false });
                                if matches!(purpose, EvalPurpose::Check | EvalPurpose::ParametricRoot) {
                                    resolver.call_completed(self, &result, &result.call_completions[slot], ids);
                                }
                                result.terminal_paths.push((state.path, state.trace));
                                break 'step;
                            }
                            if let Some(callee) = selected_target.nominal().filter(|callee|
                                purpose == EvalPurpose::Check && matches!(&cycle.selector,
                                    SemanticInvocationTarget::Instance(original) if original == *callee))
                            {
                                let proved = exact_cycles.entry(callee.template.clone()).or_insert_with(||
                                    prove_exact_cycle(self, &callee.template, ids));
                                if let Some((values, repeat_count)) = proved.as_ref().and_then(|model| {
                                    let values = model.outputs_for(&cycle.activation.arguments)?;
                                    let repeat = model.structural_repeat_count(&cycle.activation.arguments);
                                    (resolver.permits_exact_cycle_summary(model.covered_templates())
                                        || resolver.permits_proved_cycle(self, &result, &cycle, model, ids)).then_some((values, repeat))
                                }) {
                                    let activation = cycle.activation;
                                    let id = activation.id().clone();
                                    let observation = result.calls.len();
                                    state.trace.push(TraceStep::ExactInduction {
                                        caller: root.clone(), occurrence: ordinal, target: callee.clone(), repeat_count,
                                    });
                                    result.register_call(ObservedCall {
                                        caller: root.clone(), site: ObservedCallSite::Expression(ordinal), selector: cycle.selector, activation,
                                        parent_activation: current_activation.clone().or_else(||
                                            result.root_call.as_ref().map(|call| call.activation.id().clone())),
                                        observations: PlaceObservations::capture(&state), trace: state.trace.clone(),
                                    });
                                    let row = result.call_returns.len();
                                    result.call_returns.push(ReturningState {
                                        activation: id.clone(), outputs: values.clone(), memory: state.memory.clone(),
                                        path: state.path.clone(), observations: PlaceObservations::capture(&state),
                                        trace: state.trace.clone(),
                                    });
                                    let completion = CallCompletion {
                                        activation: id, observation, returning: 1, return_rows: vec![row],
                                        terminating: 0, open: false,
                                    };
                                    let completion_slot = result.register_completion(completion);
                                    // A certified exact group has no proof refinements; expose
                                    // its actual call event without accepting a second summary.
                                    resolver.call_completed(self, &result, &result.call_completions[completion_slot], ids);
                                    let node = Node::Expression(ordinal);
                                    state.frames.last_mut().expect("certified caller").values.insert(node, values);
                                    work.schedule((Point::Leave(node), state), current_activation.as_ref());
                                    break 'step;
                                }
                            }
                            result.deferred_cycles.push(cycle);
                            if let Some(callee) = selected_target.nominal().filter(|callee|
                                purpose == EvalPurpose::ProofConditioned
                                    && *checked_cycle_purity.entry((*callee).clone())
                                        .or_insert_with(|| self.readonly_instances((*callee).clone(), false).is_some()))
                            {
                                let cycle = result.deferred_cycles.last().expect("recorded cycle observation");
                                if let Some((path, outputs)) = arbitrary_scalars(&cycle.output_types, &state.path, ids) {
                                    let seed = ConditionalReturnSeed {
                                        prepared: Arc::clone(&result.prepared),
                                        cycle: result.deferred_cycles.len() - 1,
                                        outcome: ReturningState {
                                            activation: cycle.activation.id().clone(),
                                            outputs,
                                            memory: state.memory.clone(),
                                            path,
                                            observations: cycle.observations.clone(),
                                            trace: cycle.trace.clone(),
                                        },
                                    };
                                    if let Some(assumed) = resolver.conditional_cycle(self, &result, cycle, &seed, ids) {
                                        let seed = seed.outcome();
                                        let mut feasible = false;
                                        for fact in assumed {
                                            let Some(path) = seed.path.intersection(&fact.path) else { continue; };
                                            let Some(initial_arrays) = merge_initial_arrays(
                                                &state.initial_arrays, &fact.observations.initial_arrays,
                                            ) else {
                                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace.clone(), point, path });
                                                continue;
                                            };
                                            feasible = true;
                                            let node = Node::Expression(ordinal);
                                            let mut next = state.clone();
                                            next.path = path.clone();
                                            next.initial_arrays = initial_arrays;
                                            merge_evidence(&mut next.evidence, &fact.observations.evidence);
                                            next.trace.push(TraceStep::ConditionalReturn {
                                                caller: root.clone(), occurrence: ordinal, target: callee.clone(),
                                            });
                                            next.frames.last_mut().expect("conditioned continuation").values.insert(node, seed.outputs.clone());
                                            result.conditional_returns.push(ConditionedReturn {
                                                child: seed.activation.clone(),
                                                outcome: ReturningState { activation: seed.activation.clone(), outputs: seed.outputs.clone(),
                                                    memory: next.memory.clone(), path, observations: PlaceObservations::capture(&next),
                                                    trace: next.trace.clone() },
                                            });
                                            work.schedule((Point::Leave(node), next), current_activation.as_ref());
                                        }
                                        if feasible { break 'step; }
                                    }
                                }
                            }
                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                            break 'step;
                        }
                        let SemanticLookup::Found(callee_graph) = self.graph(&target) else {
                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                            break 'step;
                        };
                        let start = callee_graph.entry();
                        state.trace.push(match &selected_target {
                            ActivationTarget::Nominal(instance) => TraceStep::Call {
                                caller: root.clone(), occurrence: ordinal, target: instance.clone(),
                            },
                            ActivationTarget::External { .. } => unreachable!("external target is scheduled by its ABI boundary"),
                            ActivationTarget::ParametricRoot { .. } => unreachable!("parametric roots are not invocation targets"),
                            ActivationTarget::ParametricCall { template, type_arguments } => TraceStep::ParametricCall {
                                caller: root.clone(), occurrence: ordinal, template: template.clone(),
                                type_arguments: Arc::clone(type_arguments),
                            },
                            ActivationTarget::Lexical { root: target, type_arguments, .. } => TraceStep::LexicalCall {
                                caller: root.clone(), occurrence: ordinal, target: target.clone(),
                                type_arguments: Arc::clone(type_arguments),
                            },
                        });
                        let activation = CallActivation::new(ids, selected_target.clone(), args.clone(), (),
                            state.path.clone(), &state.memory);
                        let selected = activation.id().clone();
                        let observation_row = result.calls.len();
                        result.register_call(ObservedCall { caller: root.clone(), site: ObservedCallSite::Expression(ordinal), activation, selector, trace: state.trace.clone(),
                            parent_activation: current_activation.clone().or_else(||
                                result.root_call.as_ref().map(|row| row.activation.id().clone())),
                            observations: PlaceObservations::capture(&state),
                        });
                        if let Some(allocator) = callback_allocator {
                            result.allocator_slots.insert(selected.clone(), allocator);
                        }
                        let mut child = Frame::new(callee_graph, ready_inputs(&args),
                            Some(Resume::Call { occurrence: ordinal, activation: selected.clone() }), Arc::clone(demand_authority));
                        child.instance = Some(selected_target);
                        if let SelectedCallee::Lexical(closure) = callee {
                            child.attach_captures(Arc::clone(&closure.captures));
                        }
                        state.frames.push(child);
                        work.start(selected, current_activation.as_ref(), observation_row, (start, state));
                        break 'step;
                    }
                    if let SemanticLookup::Found(op) = self.operation(root, ordinal) {
                        if op.operation == Op::ProjectField {
                            if let Some(projected) = self.indexed_value_field(root, ordinal, frame, &state.path,
                                &state.memory, &state.initial_arrays, ids)
                            {
                                let Some(projected) = projected else {
                                    result.pending.push(PendingExecution { root: root.clone(),
                                        trace: state.trace, point, path: state.path });
                                    break 'step;
                                };
                                let node = Node::Expression(ordinal);
                                for path in projected.outside {
                                    result.pending.push(PendingExecution { root: root.clone(),
                                        trace: state.trace.clone(), point, path });
                                }
                                for (path, value, initial_arrays) in projected.values {
                                    let mut next = state.clone();
                                    next.path = path;
                                    next.initial_arrays = initial_arrays;
                                    next.frames.last_mut().expect("field index frame").values.insert(node, vec![value]);
                                    work.schedule((Point::Leave(node), next), current_activation.as_ref());
                                }
                                break 'step;
                            }
                        }
                        let proof_coordinate = purpose == EvalPurpose::SnapshotObservation && frame.returns_to.is_none()
                            && root == &result.entry_root && matches!(root, Root::InstantiatedProofTerm { .. });
                        if let Some(operator) = partitioned_binary_operator(&op, frame, proof_coordinate) {
                            let node = Node::Expression(ordinal);
                            match self.transfer_observed_binary(root, node, operator, frame, &state.path) {
                                Some(super::pure::ObservedBinaryTransfer::Represented(transfer)) => {
                                    for path in transfer.arithmetic_violation {
                                        result.pending.push(PendingExecution {
                                            root: root.clone(), trace: state.trace.clone(), point, path,
                                        });
                                    }
                                    for (path, value) in transfer.values {
                                        let mut next = state.clone();
                                        next.path = path;
                                        next.frames.last_mut().expect("partitioned binary frame")
                                            .values.insert(node, vec![value]);
                                        work.schedule((Point::Leave(node), next), current_activation.as_ref());
                                    }
                                }
                                missing => {
                                    if matches!(missing, Some(super::pure::ObservedBinaryTransfer::TotalWithoutComparisonValue))
                                        && proof_coordinate
                                        && self.is_direct_proof_output(root, &graph, node)
                                    {
                                        result.total_only_proof_coordinates.insert(result.pending.len());
                                    }
                                    result.pending.push(PendingExecution {
                                        root: root.clone(), trace: state.trace, point, path: state.path,
                                    });
                                }
                            }
                            break 'step;
                        }
                        if op.operation == Op::ReadName && frame.record_reads.contains_key(&ordinal) {
                            Arc::make_mut(&mut frame.record_reads).remove(&ordinal);
                        }
                        if matches!(op.operation, Op::ReadName | Op::ReadMember) {
                            if let Some(result_at) = self.backed_read_request(
                                root, ordinal, &op, frame, &state.modules, &state.memory,
                            ) {
                                let (values, outside) = match result_at.and_then(|(stored, ty, layout, offset)| {
                                    let Value::RawAllocation(data) = initialized_cell(&stored.allocation, &state.memory)?
                                        else { return None; };
                                    data.read_in_context(self, &state.path, &offset, &ty, &layout)
                                }) {
                                    Some(rows) => rows,
                                    None => (Vec::new(), vec![state.path.clone()]),
                                };
                                for path in outside {
                                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace.clone(), point, path });
                                }
                                let node = Node::Expression(ordinal);
                                let observed = if op.operation == Op::ReadName {
                                    match self.storage(root, ordinal) {
                                        SemanticLookup::Found(storage) => materialized_storage_cell(&storage, frame, &state.modules)
                                            .and_then(|cell| observe_record_version(cell, &state.memory)),
                                        _ => None,
                                    }
                                } else { None };
                                for (path, value) in values {
                                    let mut next = state.clone();
                                    next.path = path;
                                    let frame = next.frames.last_mut().expect("backed read frame");
                                    if matches!(value, Value::Record(_)) {
                                        if let Some(observed) = &observed {
                                            Arc::make_mut(&mut frame.record_reads).insert(ordinal, observed.clone());
                                        }
                                    }
                                    frame.values.insert(node, vec![value]);
                                    work.schedule((Point::Leave(node), next), current_activation.as_ref());
                                }
                                break 'step;
                            }
                        }
                        if matches!(op.operation, Op::LoadPlace | Op::LoadIndexedPlace) {
                            let Some(projection) = self.read_at(root, ordinal, frame, &state.path, &state.memory, &state.initial_arrays, ids) else {
                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                                break 'step;
                            };
                            let node = Node::Expression(ordinal);
                            for path in projection.outside {
                                result.pending.push(PendingExecution { root: root.clone(), trace: state.trace.clone(), point, path });
                            }
                            for (path, value, initial_arrays) in projection.values {
                                let mut next = state.clone();
                                next.path = path;
                                next.initial_arrays = initial_arrays;
                                next.frames.last_mut().expect("load frame").values.insert(node, vec![value]);
                                work.schedule((Point::Leave(node), next), current_activation.as_ref());
                            }
                            break 'step;
                        }
                    }
                    if !self.transfer(root, point, frame, &state.path, &mut state.memory, &mut state.modules, &state.initial_arrays, ids) {
                        let node = Node::Expression(ordinal);
                        if let Some((rows, unresolved)) = self.partition_opaque_pointer_nullity(root, ordinal, frame, &state.path, &state.memory) {
                            for path in unresolved {
                                result.pending.push(PendingExecution {
                                    root: root.clone(), trace: state.trace.clone(), point, path,
                                });
                            }
                            for (path, value) in rows {
                                let mut next = state.clone();
                                next.path = path;
                                next.frames.last_mut().expect("pointer result frame").values.insert(node, vec![value]);
                                work.schedule((Point::Leave(node), next), current_activation.as_ref());
                            }
                        } else {
                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                        }
                        break 'step;
                    }
                } else if !self.transfer(root, point, frame, &state.path, &mut state.memory, &mut state.modules, &state.initial_arrays, ids) {
                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                    break 'step;
                }
                let finish = if state.frames.len() == 1 { slice_finish.unwrap_or_else(|| graph.completion()) }
                    else { graph.completion() };
                if point == finish {
                    let Point::Leave(node) = point else { unreachable!("Prepare completion is a leave"); };
                    let mut returned = state.frames.pop().expect("returning frame");
                    let outputs = returned.values.remove(&node).expect("successful block exit has outputs");
                    match returned.returns_to {
                        Some(Resume::Call { occurrence: ordinal, activation }) => {
                        let ownership_operation = result.observed_call(&activation).is_some_and(|(_, call)|
                            matches!(call.selector, SemanticInvocationTarget::Core(CoreOperationId::Free | CoreOperationId::FreeAll)));
                        let outputs = if ownership_operation {
                            match outputs.as_slice() {
                                [] => vec![Value::Unit],
                                [Value::Unit] => outputs,
                                _ => {
                                    let parent = state.frames.last().expect("owner callback caller");
                                    result.pending.push(PendingExecution { root: parent.graph.root().clone(),
                                        point: Point::Leave(Node::Expression(ordinal)), trace: state.trace, path: state.path });
                                    break 'step;
                                }
                            }
                        } else { outputs };
                        let return_row = result.call_returns.len();
                        result.call_returns.push(ReturningState {
                            activation: activation.clone(), outputs: outputs.clone(),
                            memory: state.memory.clone(), path: state.path.clone(),
                            observations: PlaceObservations::capture(&state),
                            trace: state.trace.clone(),
                        });
                        let node = Node::Expression(ordinal);
                        let parent = state.frames.last_mut().expect("caller frame");
                        if let Some(descriptor) = parent.release_on_return.remove(&ordinal) {
                            let slot = descriptor.current(&state.memory).cloned();
                            if !state.memory.retire_allocation_view(descriptor.generation().clone())
                                || slot.is_some_and(|cell| !state.memory.release(ids, &cell))
                            {
                                result.pending.push(PendingExecution { root: parent.graph.root().clone(),
                                    point: Point::Leave(node), trace: state.trace, path: state.path });
                                break 'step;
                            }
                        }
                        if let Some(region) = parent.region_close_on_return.remove(&ordinal) {
                            if !state.memory.finish_region_close(&region) {
                                result.pending.push(PendingExecution { root: parent.graph.root().clone(),
                                    point: Point::Leave(node), trace: state.trace, path: state.path });
                                break 'step;
                            }
                        }
                        state.trace.push(TraceStep::Return { caller: parent.graph.root().clone(), occurrence: ordinal });
                        let destination = if let Some(generation) = parent.generations.get_mut(&ordinal) {
                            let [value] = outputs.as_slice() else {
                                result.pending.push(PendingExecution { root: parent.graph.root().clone(),
                                    point: Point::Iterate { generator: ordinal }, trace: state.trace, path: state.path });
                                break 'step;
                            };
                            generation.array.cells = generation.array.cells.written(Term::constant(generation.next), value.clone());
                            generation.next += 1;
                            Point::Iterate { generator: ordinal }
                        } else {
                            parent.values.insert(node, outputs);
                            Point::Leave(node)
                        };
                        work.returned(&activation, return_row, (destination, state));
                        }
                        Some(Resume::Compound { site, lane, activation }) => {
                            let parent = state.frames.last_mut().expect("compound caller");
                            let destination = match site {
                                SemanticAssignmentSite::Expression { occurrence } => Point::Execute(Node::Expression(occurrence)),
                                SemanticAssignmentSite::Block { block, item } => Point::Install { block, item },
                            };
                            let (Some(frozen), [value]) = (parent.expression_install.as_mut(), outputs.as_slice()) else {
                                result.pending.push(PendingExecution { root: parent.graph.root().clone(), point: destination,
                                    trace: state.trace, path: state.path });
                                break 'step;
                            };
                            assert_eq!((frozen.site, frozen.completed_lanes), (site, lane));
                            frozen.installs[lane].1 = value.clone();
                            frozen.completed_lanes += 1;
                            state.trace.push(TraceStep::CompoundReturn { caller: parent.graph.root().clone(), site, lane });
                            let row = result.call_returns.len();
                            result.call_returns.push(ReturningState {
                                activation: activation.clone(), outputs,
                                memory: state.memory.clone(), path: state.path.clone(),
                                observations: PlaceObservations::capture(&state), trace: state.trace.clone(),
                            });
                            work.returned(&activation, row, (destination, state));
                        }
                        Some(Resume::Allocation { slot, resume: destination, activation, region }) => {
                            let parent = state.frames.last_mut().expect("fallible allocation caller");
                            let [value] = outputs.as_slice() else {
                                result.pending.push(PendingExecution { root: parent.graph.root().clone(), point: destination,
                                    trace: state.trace, path: state.path });
                                break 'step;
                            };
                            parent.allocator_returns.insert(slot, (value.clone(), region));
                            let caller = parent.graph.root().clone();
                            state.trace.push(match slot {
                                AllocatorSlot::Binding { block, item } => TraceStep::AllocationReturn { caller, block, item },
                                AllocatorSlot::Field { literal, position, operand, .. } =>
                                    TraceStep::FieldAllocationReturn { caller, literal, position, operand },
                            });
                            let row = result.call_returns.len();
                            result.call_returns.push(ReturningState {
                                activation: activation.clone(), outputs,
                                memory: state.memory.clone(), path: state.path.clone(),
                                observations: PlaceObservations::capture(&state), trace: state.trace.clone(),
                            });
                            work.returned(&activation, row, (destination, state));
                        }
                        Some(Resume::CheckedAccess { occurrence, resume: destination, activation }) => {
                            if !matches!(outputs.as_slice(), [] | [Value::Unit])
                                || (!purpose.erases_analysis_contracts() && !returned.access_requirement_satisfied)
                            {
                                result.pending.push(PendingExecution { root: root.clone(), point,
                                    trace: state.trace, path: state.path });
                                break 'step;
                            }
                            // The selected helper's ABI was authenticated as
                            // Unit. A terminal statement can have no published
                            // value lane; normalize only that actual return,
                            // and keep the caller's prepared operands intact.
                            let outputs = if outputs.is_empty() { vec![Value::Unit] } else { outputs };
                            let parent = state.frames.last_mut().expect("checked-access caller");
                            parent.checked_access_after = Some(destination);
                            state.trace.push(TraceStep::CheckedAccessReturn { caller: parent.graph.root().clone(), occurrence });
                            let row = result.call_returns.len();
                            result.call_returns.push(ReturningState {
                                activation: activation.clone(), outputs,
                                memory: state.memory.clone(), path: state.path.clone(),
                                observations: PlaceObservations::capture(&state), trace: state.trace.clone(),
                            });
                            work.returned(&activation, row, (destination, state));
                        }
                        Some(Resume::Initialization { resume }) => {
                            work.schedule((resume, state), current_activation.as_ref());
                        }
                        None => result.returns.push(ClosedReturn {
                            path: state.path, outputs, memory: state.memory, trace: state.trace,
                            observations: PlaceObservations { initial_arrays: state.initial_arrays,
                                modules: state.modules, initialized: state.initialized, evidence: state.evidence,
                                operand_receipts: state.operand_receipts, layout_scope: state.layout_scope,
                                report_memory: None },
                        }),
                    }
                    break 'step;
                }
                if graph.successors(point).is_empty() {
                    result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path });
                    break 'step;
                }
                if let Point::Leave(Node::Expression(scrutinee)) = point {
                    let frame = state.frames.last().expect("match scrutinee frame");
                    let has_dispatch = graph.successors(point).iter().any(|edge|
                        matches!(edge.guard, Guard::Match { scrutinee: candidate, .. } if candidate == scrutinee));
                    if has_dispatch && !frame.match_views.contains_key(&scrutinee) {
                        if let Some(Value::Place(place)) = one(&frame.values, Node::Expression(scrutinee)) {
                            let read = self.read_place_from_prepare(place, &state.path, &state.memory, &state.initial_arrays, ids);
                            match read {
                                Some(read) => {
                                    for path in read.outside {
                                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace.clone(), point, path });
                                    }
                                    for (path, value, initial) in read.values {
                                        let Value::Enumeration(value) = value else {
                                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace.clone(), point, path });
                                            continue;
                                        };
                                        let mut next = state.clone();
                                        next.path = path;
                                        next.initial_arrays = initial;
                                        next.frames.last_mut().expect("match view frame").match_views.insert(scrutinee, value);
                                        work.schedule((point, next), current_activation.as_ref());
                                    }
                                }
                                None => result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point, path: state.path }),
                            }
                            break 'step;
                        }
                    }
                }
                let frame = state.frames.last().expect("active execution frame");
                let mut outgoing = Vec::new();
                for candidate in graph.partition(point, &state.path, |guard| match guard {
                    Guard::Boolean { condition, value } => {
                        let formula = one(&frame.values, Node::Expression(condition))?.as_bool()?.clone();
                        Some(if value { formula } else { Condition::Not(Box::new(formula)) })
                    }
                    guard @ Guard::Match { scrutinee, .. } => {
                        let value = match_view(frame, scrutinee)?;
                        Some(Condition::Constant(takes_match_arm(value, guard, graph.successors(point))))
                    }
                    _ => None,
                }) {
                    match candidate {
                        EdgePath::Feasible { edge, path } => outgoing.push((edge, path)),
                        EdgePath::Deferred { edge, path } =>
                            result.pending.push(PendingExecution { root: root.clone(), trace: state.trace.clone(), point: edge.from, path }),
                    }
                }
                if let Some((last, path)) = outgoing.pop() {
                    for (edge, path) in outgoing {
                        let mut split = state.clone();
                        split.path = path;
                        if edge.guard != Guard::Next {
                            split.trace.push(TraceStep::Branch { root: root.clone(), edge });
                        }
                        if self.bind_match_arm(root, edge, &mut split, ids, resolver,
                            current_activation.as_ref().or_else(|| result.root_call.as_ref().map(|call| call.activation.id())))
                        {
                            work.schedule((edge.to, split), current_activation.as_ref());
                        } else {
                            result.pending.push(PendingExecution { root: root.clone(), trace: split.trace, point: edge.to, path: split.path });
                        }
                    }
                    state.path = path;
                    if last.guard != Guard::Next {
                        state.trace.push(TraceStep::Branch { root: root.clone(), edge: last });
                    }
                    if self.bind_match_arm(root, last, &mut state, ids, resolver,
                        current_activation.as_ref().or_else(|| result.root_call.as_ref().map(|call| call.activation.id())))
                    {
                        work.schedule((last.to, state), current_activation.as_ref());
                    } else {
                        result.pending.push(PendingExecution { root: root.clone(), trace: state.trace, point: last.to, path: state.path });
                    }
                }
            }
            if purpose == EvalPurpose::RuntimeObservation {
                result.runtime_pending_origins.extend(result.pending[before.0..].iter().map(|row| {
                    match runtime_origin {
                        Some(RuntimePendingOrigin::OuterFrame) if row.root == result.entry_root => Some(row.point),
                        Some(RuntimePendingOrigin::SuspendedContinuation(outer_call)) => Some(outer_call),
                        _ => None,
                    }
                }));
            }
            let attributed_to_boundary = immediate.is_some();
            let ended = work.finish(current_activation, !attributed_to_boundary && result.pending.len() != before.0,
                if attributed_to_boundary { 0 } else { result.terminal_paths.len() - before.1 });
            debug_assert!(immediate.is_none() || ended.is_none());
            let mut settled = immediate.or(ended);
            while let Some(group) = settled {
                let open = group.completion.open;
                let terminating = group.completion.terminating;
                let placement = result.register_completion(group.completion);
                result.drained_observation = group.drained;
                let completion = &result.call_completions[placement];
                let boundary = ids.input_boundary();
                let refinements = if matches!(purpose, EvalPurpose::Check | EvalPurpose::ParametricRoot | EvalPurpose::ProofConditioned) {
                    resolver.call_completed(self, &result, completion, ids)
                } else {
                    Vec::new()
                };
                result.drained_observation = None;
                // Discard the whole request on a wrong row ID or duplicate;
                // partial work must not remove a continuation by accident.
                let mut by_row = HashMap::new();
                if !open {
                    for refinement in refinements {
                        if completion.return_rows.binary_search(&refinement.return_row).is_err()
                            || by_row.insert(refinement.return_row, refinement.partitions).is_some()
                        {
                            by_row.clear();
                            break;
                        }
                    }
                }
                for (row, (point, state)) in group.parked {
                    if let Some(refined) = by_row.remove(&row).filter(|partitions| !partitions.is_empty()) {
                        let observations = PlaceObservations::capture(&state);
                        let baseline = observation_coverage_domain(&state.path, &observations, &boundary,
                            refined.iter().map(|facts| &facts.observations));
                        let mut successors = Vec::new();
                        let mut compatible = true;
                        for facts in refined {
                            if let Some(path) = state.path.intersection(&facts.path) {
                                let Some(initial_arrays) = merge_initial_arrays(
                                    &state.initial_arrays, &facts.observations.initial_arrays,
                                ) else {
                                    compatible = false;
                                    break;
                                };
                                let mut next = state.clone();
                                next.path = path;
                                next.initial_arrays = initial_arrays;
                                merge_evidence(&mut next.evidence, &facts.observations.evidence);
                                successors.push(next);
                            }
                        }
                        if compatible && baseline.is_some_and(|baseline|
                            baseline.uncovered_by(successors.iter().map(|next| &next.path)).is_empty())
                        {
                            for next in successors {
                                work.schedule((point, next), group.parent.as_ref());
                            }
                            continue;
                        }
                        // This is the actual unrefined return, not a
                        // synthetic replacement for an incompatible row.
                    }
                    work.schedule((point, state), group.parent.as_ref());
                }
                // Release the parent's parked call as a single classified
                // flight; closing a chain never recurses on the host.
                settled = work.finish(group.parent, open, terminating);
            }
        }
        let result = island.result;
        if matches!(purpose, EvalPurpose::Check | EvalPurpose::ParametricRoot) {
            if let Some(root) = &result.root_call {
                resolver.root_completed(self, &result, root, ids);
            }
        }
        SemanticLookup::Found(result)
    }

    pub fn mechanically_readonly_callable(&mut self, template: &SemanticTemplateId) -> bool {
        self.readonly_template_group(template).is_some()
    }

    /// Readonly eligibility for an exact instantiated ABI. This is only
    /// an admission predicate: observing the result still requires the
    /// complete, explicitly effect-free snapshot execution.
    pub fn mechanically_readonly_instance(&mut self, instance: &SemanticInstanceId) -> bool {
        self.readonly_instances(instance.clone(), true).is_some()
    }

    fn readonly_template_group(&mut self, template: &SemanticTemplateId) -> Option<Vec<SemanticTemplateId>> {
        self.readonly_instances(template.instance(vec![])?, false)
    }

    fn readonly_instances(
        &mut self, initial: SemanticInstanceId, observation: bool,
    ) -> Option<Vec<SemanticTemplateId>> {
        let selected_access = self.requires_checked_access_policy || self.prepared.checked_access_policy().is_some();
        self.readonly_template_applications((initial.template, initial.type_arguments), observation, false, false, selected_access)
    }

    fn readonly_template_applications(
        &mut self, initial: (SemanticTemplateId, Vec<SemanticType>),
        observation: bool, parametric: bool, observed_repeat: bool, selected_access: bool,
    ) -> Option<Vec<SemanticTemplateId>> {
        enum Visit { Enter(SemanticTemplateId, Vec<SemanticType>), Leave(SemanticTemplateId) }
        let mut work = vec![Visit::Enter(initial.0, initial.1)];
        let mut seen = BTreeMap::<SemanticTemplateId, BTreeSet<Vec<SemanticType>>>::new();
        // Never silently use one instantiation as evidence for another
        // type-changing recursion. Independent contexts remain separate.
        let mut active = BTreeMap::<SemanticTemplateId, Vec<SemanticType>>::new();
        while let Some(task) = work.pop() {
            let (template, arguments) = match task {
                Visit::Enter(template, arguments) => (template, arguments),
                Visit::Leave(template) => { active.remove(&template); continue; }
            };
            let arguments = arguments.as_slice();
            if let Some(other) = active.get(&template) {
                if other != arguments { return None; }
                continue;
            }
            if !seen.entry(template.clone()).or_default().insert(arguments.to_vec()) { continue; }
            active.insert(template.clone(), arguments.to_vec());
            work.push(Visit::Leave(template.clone()));
            let root = Root::Callable(template.clone());
            let SemanticType::Callable { outputs, .. } = template.signature.substitute_arguments(arguments)? else { return None; };
            if outputs.iter().any(|ty| !(matches!(ty, SemanticType::Primitive(
                SemanticPrimitive::Unit | SemanticPrimitive::Bool | SemanticPrimitive::I8 | SemanticPrimitive::I16
                | SemanticPrimitive::I32 | SemanticPrimitive::I64 | SemanticPrimitive::I128 | SemanticPrimitive::U8
                | SemanticPrimitive::U16 | SemanticPrimitive::U32 | SemanticPrimitive::U64 | SemanticPrimitive::U128
                | SemanticPrimitive::Char | SemanticPrimitive::F32 | SemanticPrimitive::F64
            )) || (parametric && matches!(ty, SemanticType::TypeParameter(_))))) { return None; }
            let SemanticLookup::Found(graph) = self.graph(&root) else { return None; };
            // Inspect every structurally possible branch from the real
            // entry. Descriptive-only occurrences (e.g. an allocation's
            // query placeholder) can have disconnected internal edges but
            // cannot contribute an effect to this execution.
            for point in graph.entry_points() {
                match point {
                    Point::Enter(Node::Expression(value)) if self.is_qualified_array_field_value(&root, value) != Some(false) =>
                        return None,
                    Point::SelectInvocation { occurrence } => {
                        let SemanticLookup::Found(call) = self.invocation(&root, occurrence) else { return None; };
                        match call.target {
                            SemanticInvocationTarget::Instance(instance) =>
                                work.push(Visit::Enter(instance.template, instance.type_arguments)),
                            // A concrete generic caller may itself invoke a generic
                            // callee. Resolve it with this instance's actual types;
                            // admission still checks every effect on every branch.
                            SemanticInvocationTarget::Template { target, arguments: selected }
                                if observation || parametric || observed_repeat || !arguments.is_empty() => {
                                let selected = selected.iter().map(|ty| ty.substitute_arguments(arguments))
                                    .collect::<Option<Vec<_>>>()?;
                                if selected.len() != target.generic_arity
                                    || (!parametric && selected.iter().any(SemanticType::has_type_parameters))
                                { return None; }
                                work.push(Visit::Enter(target, selected));
                            }
                            // A deterministic terminal instruction does not
                            // invalidate an already-observed repeated
                            // corridor that did not reach it. Abstract
                            // induction/entry observations stay stricter.
                            SemanticInvocationTarget::Core(CoreOperationId::SystemPanic)
                                if observed_repeat && !observation => {},
                            SemanticInvocationTarget::Core(CoreOperationId::ArrayLen)
                                if selected_access =>
                            {
                                match self.checked_access_site(&root, occurrence, arguments) {
                                    SemanticLookup::Found(access) => {
                                        let SemanticLookup::Found(policy) = self.effective_checked_access_policy() else { return None; };
                                        let helper = access.target(policy);
                                        work.push(Visit::Enter(helper.template, helper.type_arguments));
                                    }
                                    SemanticLookup::Absent => (),
                                    _ => return None,
                                }
                            }
                            SemanticInvocationTarget::Core(operation) if operation.integer_arithmetic().is_some()
                                || matches!(operation, CoreOperationId::ArrayLen | CoreOperationId::IntTrunc
                                    | CoreOperationId::IntExtend | CoreOperationId::Require | CoreOperationId::Narrow
                                    | CoreOperationId::SizeOf | CoreOperationId::AlignOf) => {},
                            _ => return None,
                        }
                    }
                    Point::Install { block, item } => {
                        let SemanticLookup::Found(binding) = self.binding_install(&root, block, item) else { return None; };
                        if binding.materialization != SemanticMaterialization::Infallible
                            || (!observation && !observed_repeat
                                && !matches!(binding.initialization, SemanticBindingStep::Values { .. }))
                            || binding.receivers.iter().any(|receiver| receiver.allocator.is_some()
                                || !matches!(receiver.storage, SemanticStorageFact::Local(_))) { return None; }
                    }
                    Point::Execute(Node::Expression(ordinal)) => {
                        let SemanticLookup::Found(operation) = self.operation(&root, ordinal) else { return None; };
                        let standalone_shift = !self.prepared.has_integer_mode_bindings()
                            && matches!(operation.operation, Op::Binary(Bin::ShiftLeft | Bin::ShiftRight));
                        if !standalone_shift && matches!(operation.operation, Op::Binary(operator)
                            if crate::scalar::integer_mode_policy::binary_policy(operator).is_some()
                                && matches!(operation.ty.substitute_arguments(arguments),
                                    Some(SemanticType::Primitive(ty)) if IntegerType::from_primitive(ty).is_some()))
                        {
                            // Authored integer modes execute the selected std
                            // helper, not an assumed pure primitive. It can
                            // participate only under its exact Prepare receipt.
                            match self.selected_integer_mode(&root, ordinal, arguments) {
                                SemanticLookup::Found(helper) =>
                                    work.push(Visit::Enter(helper.template, helper.type_arguments)),
                                SemanticLookup::Absent if matches!(operation.operation,
                                    Op::Binary(Bin::ShiftLeft | Bin::ShiftRight)) => (),
                                _ => return None,
                            }
                        }
                        if matches!(operation.operation, Op::Assign(_) | Op::ConstructCallable | Op::GenerateArray)
                            || (!observation && matches!(operation.operation, Op::RawAddress | Op::CheckedAddress(_)))
                        {
                            return None;
                        }
                    }
                    Point::Leave(Node::Expression(occurrence)) | Point::Execute(Node::Place(occurrence))
                        if selected_access =>
                    {
                        if matches!(point, Point::Leave(_)) && !self.is_checked_access_expression_leave(&root, occurrence)? {
                            continue;
                        }
                        match self.checked_access_site(&root, occurrence, arguments) {
                            SemanticLookup::Found(access) => {
                                let SemanticLookup::Found(policy) = self.effective_checked_access_policy() else { return None; };
                                let helper = access.target(policy);
                                work.push(Visit::Enter(helper.template, helper.type_arguments));
                            }
                            SemanticLookup::Absent => (),
                            _ => return None,
                        }
                    }
                    Point::Dispatch { .. } | Point::PreviousValues(_) | Point::MaterializeBinding { .. }
                    | Point::MaterializeGenerator { .. } | Point::MaterializeQualifiedArray { .. } => return None,
                    _ => {},
                }
            }
        }
        Some(seen.into_keys().collect())
    }

    fn bind_match_arm(
        &mut self, root: &Root, edge: SemanticFlowEdge, state: &mut Arrival, ids: &mut EvaluationIds,
        resolver: &mut dyn RegionInputs, activation: Option<&ActivationId>,
    ) -> bool {
        let Guard::Match { scrutinee, tag, .. } = edge.guard else { return true; };
        let Point::Enter(Node::Block(block)) = edge.to else { return false; };
        let SemanticLookup::Found(slots) = self.match_payload(root, block) else { return false; };
        let observe = resolver.wants_match_observation(root, block);
        if tag.is_none() && (!observe || !slots.is_empty()) { return slots.is_empty(); }
        let frame = state.frames.last_mut().expect("pattern frame");
        let Some(value) = match_view(frame, scrutinee).cloned() else { return false; };
        let address = match one(&frame.values, Node::Expression(scrutinee)) {
            Some(Value::Place(place)) => Some(place.clone()),
            Some(Value::Enumeration(_)) => None,
            _ => return false,
        };
        let mut bindings = observe.then(|| Vec::with_capacity(slots.len()));
        for slot in slots {
            let SemanticLocalSlot::Pattern { position, .. } = slot else { return false; };
            let Some(operand) = value.payload.get(position) else { return false; };
            let binding = match &address {
                Some(place) => Value::Place(SymbolicPlace::Payload {
                    source: Box::new(place.clone()), owner: value.owner.clone(), tag: value.tag, position,
                }),
                None => operand.clone(),
            };
            let cell = state.memory.reserve(ids);
            if !state.memory.write(ids, &cell, binding) { return false; }
            if let Some(bindings) = &mut bindings { bindings.push((slot, cell.clone())); }
            Arc::make_mut(&mut frame.locals).insert(slot, cell);
        }
        if let Some(bindings) = bindings {
            let id = ids.operand_observation();
            Arc::make_mut(&mut state.operand_receipts).insert(id.clone());
            resolver.observe_match(RegionMatchObservation {
                id: &id, root, edge, owner: &value.owner, tag: value.tag, source: address.as_ref(),
                bindings: &bindings, activation, path: &state.path, trace: &state.trace, memory: &state.memory,
                observations: &PlaceObservations::capture(state),
            });
        }
        true
    }

    fn demanded_input(&mut self, root: &Root, point: Point, frame: &Frame, memory: &Memory<Value>) -> Option<DemandedInput> {
        if frame.demand_count == 0 && !frame.has_capture_demands {
            return None;
        }
        let storage = match point {
            Point::Execute(Node::Expression(ordinal) | Node::Place(ordinal)) => {
                let SemanticLookup::Found(operation) = self.operation(root, ordinal) else { return None; };
                if !matches!(operation.operation, Op::ReadName | Op::NamedPlace | Op::ReadMember | Op::FieldPlace) {
                    return None;
                }
                let SemanticLookup::Found(storage) = self.storage(root, ordinal) else { return None; };
                storage
            }
            Point::SelectInvocation { occurrence } => {
                let SemanticLookup::Found(invocation) = self.invocation(root, occurrence) else { return None; };
                match invocation.target {
                    SemanticInvocationTarget::Local(slot) => SemanticStorageFact::Local(slot),
                    SemanticInvocationTarget::Capture { slot } => SemanticStorageFact::Capture { slot },
                    SemanticInvocationTarget::Field { receiver, .. } => receiver,
                    _ => return None,
                }
            }
            _ => return None,
        };
        match storage {
            SemanticStorageFact::Local(local @ SemanticLocalSlot::Parameter { position }) => {
                let RegionInput::Demand(key) = frame.arguments.get(position)? else { return None; };
                let cell = frame.locals.get(&local);
                if let Some(cell) = cell {
                    if !matches!(memory.observe(cell)?.state, CellState::Unwritten) { return None; }
                }
                Some(DemandedInput::Parameter { position, key: *key, cell: cell.cloned() })
            }
            SemanticStorageFact::Capture { slot } => {
                let capture = frame.captures.get(slot)?;
                let CaptureSource::Cell { cell, deferred: Some(lexical) } = &capture.source else { return None; };
                if !matches!(memory.observe(cell)?.state, CellState::Unwritten) { return None; }
                if !Arc::ptr_eq(&lexical.authority, &frame.demand_authority) { return None; }
                Some(DemandedInput::Capture { lexical: Arc::clone(lexical), cell: cell.clone() })
            }
            _ => None,
        }
    }

    /// Outer None is ordinary storage. Inner None is an unsupported
    /// projection of a known backing and must not return its descriptor.
    fn backed_read_request(
        &mut self, root: &Root, ordinal: usize, op: &ObservedOperation,
        frame: &Frame, modules: &ModuleCells, memory: &Memory<Value>,
    ) -> Option<Option<(Arc<BackedStorage>, SemanticType, super::super::ScalarLayout, super::RawByteAddress)>> {
        let SemanticLookup::Found(storage) = self.storage(root, ordinal) else { return None; };
        let value = stored_value(&storage, frame, modules, memory)?;
        let value = match value {
            Value::Place(place) if op.operation == Op::ReadMember => observe_place(place, memory)?,
            value => value,
        };
        let Value::BackedStorage(backed) = value else { return None; };
        let stored = Arc::clone(backed);
        Some((|| {
            let args = frame.instance.as_ref().map_or(&[][..], ActivationTarget::type_arguments);
            let ty = op.ty.substitute_arguments(args)?;
            match (op.operation, self.value_projection(root, ordinal)) {
                (Op::ReadName, _) | (Op::ReadMember, SemanticLookup::Absent) if ty == stored.ty =>
                    Some((Arc::clone(&stored), ty, stored.layout.clone(), stored.address.clone())),
                (Op::ReadMember, SemanticLookup::Found(SemanticProjection::Field {
                    owner, name, bits: None, raw_receiver: false,
                })) => {
                    let SemanticType::Struct { module, name: struct_name } = &stored.ty else { return None; };
                    if module != &owner.module || struct_name != &owner.name { return None; }
                    let offset = self.raw_field_offset(root, &owner, &name)?;
                    let SemanticLookup::Found(layout) = self.type_layout(root, &ty) else { return None; };
                    Some((Arc::clone(&stored), ty, layout, stored.address.translated(offset)))
                }
                _ => None,
            }
        })())
    }

    /// Project the original by-value receiver after its authored index
    /// operands and selected guard calls. The same array-cell projection
    /// handles compiler places and ordinary nested value fields.
    fn indexed_value_field(
        &mut self, root: &Root, ordinal: usize, frame: &Frame, path: &PathCondition,
        memory: &Memory<Value>, initial_arrays: &InitialArrays, ids: &mut EvaluationIds,
    ) -> Option<Option<PlaceRead>> {
        let SemanticLookup::Found(operands) = self.operands(root, Node::Expression(ordinal)) else { return None; };
        let mut indices = operands.iter().filter_map(|operand| match operand.role {
            Role::ValueFieldIndex(position) => Some((position, operand.child)),
            _ => None,
        }).collect::<Vec<_>>();
        if indices.is_empty() { return None; }
        indices.sort_unstable();
        Some((|| {
            let SemanticLookup::Found(SemanticProjection::Field { owner, name, bits: None, raw_receiver: false }) =
                self.value_projection(root, ordinal) else { return None; };
            let receiver = operands.iter().find(|operand| operand.role == Role::ValueFieldReceiver)?.child;
            let Value::Record(receiver) = one(&frame.values, receiver)? else { return None; };
            let mut read = PlaceRead {
                values: vec![(path.clone(), receiver.field(&owner, &name)?.clone(), initial_arrays.clone())],
                outside: Vec::new(),
            };
            for (position, (lane, operand)) in indices.into_iter().enumerate() {
                if lane != position { return None; }
                let index = ArrayIndex::observed(path, one(&frame.values, operand)?)?;
                read = project_array_values(read, &index, memory, ids, &mut Some(self))?;
            }
            Some(read.with_region_visibility(memory))
        })())
    }

    fn read_at(
        &mut self, root: &Root, ordinal: usize, frame: &Frame, path: &PathCondition,
        memory: &Memory<Value>, initial_arrays: &InitialArrays, ids: &mut EvaluationIds,
    ) -> Option<PlaceRead> {
        let SemanticLookup::Found(operands) = self.operands(root, Node::Expression(ordinal))
            else { return None; };
        let place = operands.into_iter().find(|operand| operand.role == Role::ExpressionPlace)?;
        let Value::Place(place) = one(&frame.values, place.child)? else { return None; };
        if matches!(place, SymbolicPlace::Field { .. } | SymbolicPlace::Index { .. }) {
            if let Some((object, ty, layout, offset)) = backed_place_geometry(self, root, place, path, memory) {
                let Value::RawAllocation(data) = initialized_cell(&object.allocation, memory)? else { return None; };
                let (observed, outside) = data.read_in_context(self, path, &offset, &ty, &layout)?;
                return Some(PlaceRead {
                    values: observed.into_iter().map(|(path, value)| (path, value, initial_arrays.clone())).collect(),
                    outside,
                });
            }
        }
        let raw = match place {
            SymbolicPlace::Raw { allocation, offset } => Some((allocation, offset, None)),
            SymbolicPlace::Index { source, index } => match source.as_ref() {
                SymbolicPlace::Raw { allocation, offset } => Some((allocation, offset, Some(index))),
                _ => None,
            },
            _ => None,
        };
        if let Some((allocation, offset, index)) = raw {
            let Value::RawAllocation(allocation) = initialized_cell(allocation, memory)? else { return None; };
            let SemanticLookup::Found(op) = self.operation(root, ordinal) else { return None; };
            let ty = op.ty.substitute_arguments(frame.instance.as_ref().map_or(&[], ActivationTarget::type_arguments))?;
            let SemanticLookup::Found(layout) = self.type_layout(root, &ty) else { return None; };
            let offset = match index {
                Some(index) => offset.index(path, &index.value(), layout.size)?,
                None => offset.clone(),
            };
            let (observed, outside) = allocation.read_in_context(self, path, &offset, &ty, &layout)?;
            return Some(PlaceRead {
                values: observed.into_iter().map(|(path, value)| (path, value, initial_arrays.clone())).collect(),
                outside,
            });
        }
        self.read_place_from_prepare(place, path, memory, initial_arrays, ids)
    }

    fn read_place_from_prepare(
        &mut self, place: &SymbolicPlace, path: &PathCondition, memory: &Memory<Value>,
        initial_arrays: &InitialArrays, ids: &mut EvaluationIds,
    ) -> Option<PlaceRead> {
        read_place(place, path, memory, initial_arrays, ids, &mut Some(self))
            .map(|read| read.with_region_visibility(memory))
    }

    fn generation_inputs(&mut self, root: &Root, ordinal: usize, frame: &Frame, path: &PathCondition) -> Option<GenerationInputs> {
        let node = Node::Expression(ordinal);
        let SemanticLookup::Found(operands) = self.operands(root, node) else { return None; };
        let source = |role| operands.iter().find(|row| row.role == role).map(|row| row.child);
        let factory = source(Role::GeneratedArrayFactory)?;
        let Node::Expression(factory_ordinal) = factory else { return None; };
        let effect = match one(&frame.values, factory)? {
            Value::Callable(instance) => SelectedCallee::Nominal(instance.clone()),
            Value::Closure(closure) => SelectedCallee::Lexical(Arc::clone(closure)),
            _ => return None,
        };
        let extent_value = one(&frame.values, source(Role::GeneratedArrayExtent)?)?;
        let extent = ArrayIndex::observed(path, extent_value)?;
        let selector = match self.storage(root, factory_ordinal) {
            SemanticLookup::Found(SemanticStorageFact::Module(symbol)) => SemanticInvocationTarget::Symbol(symbol),
            SemanticLookup::Found(SemanticStorageFact::Local(slot)) => SemanticInvocationTarget::Local(slot),
            SemanticLookup::Found(SemanticStorageFact::Capture { slot }) => SemanticInvocationTarget::Capture { slot },
            _ => SemanticInvocationTarget::Indirect,
        };
        let SemanticLookup::Found(op) = self.operation(root, ordinal) else { return None; };
        let ty = op.ty.substitute_arguments(frame.instance.as_ref().map_or(&[], ActivationTarget::type_arguments))?;
        let element = match ty {
            SemanticType::Array { element, .. } | SemanticType::RuntimeArray { element } => *element,
            _ => return None,
        };
        Some(GenerationInputs { factory: effect, selector, element, extent })
    }

    /// This closed family is an exact transfer for every represented index.
    /// Trace records a compact family; failure reporting must refine that
    /// family before publishing a concrete structural path.
    fn exact_generator_initial(&mut self, instance: &SemanticInstanceId, expected: &SemanticType) -> Option<ArrayInitial> {
        let SemanticType::Callable { parameters, outputs } = &instance.template.signature else { return None; };
        let index_type = SemanticType::Primitive(SemanticPrimitive::U64);
        if parameters.as_slice() != [index_type.clone()] { return None; }
        let [output] = outputs.as_slice() else { return None; };
        if &output.substitute_arguments(&instance.type_arguments)? != expected { return None; }
        let root = Root::Callable(instance.template.clone());
        let SemanticLookup::Found(graph) = self.graph(&root) else { return None; };
        let Point::Enter(Node::Block(block)) = graph.entry() else { return None; };
        let SemanticLookup::Found(outputs) = self.published_outputs(&root, block) else { return None; };
        let [output] = outputs.as_slice() else { return None; };
        let Node::Expression(ordinal) = output.producer else { return None; };
        if output.position != 0 || output.projection != 0 { return None; }
        let SemanticLookup::Found(operation) = self.operation(&root, ordinal) else { return None; };
        if &operation.ty.substitute_arguments(&instance.type_arguments)? != expected { return None; }
        let quotient = if expected == &index_type && operation.operation == Op::InvokeName {
            self.generator_index_quotient(&root, ordinal, &index_type)
        } else { None };

        // Entire reachable corridor, not a pattern on a function's last
        // expression. No effect, authored call, branch, gate, loop or other
        // value may be discarded by replacing its evaluation with the
        // family fact. A mechanically total Core operation is permitted
        // only as the identified result and argument instructions.
        let mut visited = HashSet::new();
        let mut point = graph.entry();
        let mut evaluated = false;
        let mut selected_core = false;
        let mut evaluated_arguments = [false; 2];
        while point != graph.completion() {
            if !visited.insert(point) { return None; }
            match point {
                Point::Enter(_) | Point::Leave(_) => (),
                Point::Item { block, item } if matches!(self.local_closure_binding(&root, block, item), SemanticLookup::Absent) => (),
                Point::Execute(Node::Expression(value)) if value == ordinal && !evaluated => evaluated = true,
                Point::SelectInvocation { occurrence } if occurrence == ordinal && quotient.is_some() && !selected_core =>
                    selected_core = true,
                Point::Execute(Node::Expression(argument)) if quotient.is_some() => {
                    let (_, arguments) = quotient.as_ref()?;
                    let slot = arguments.iter().position(|ordinal| *ordinal == argument)?;
                    if std::mem::replace(&mut evaluated_arguments[slot], true) { return None; }
                }
                _ => return None,
            }
            let [edge] = graph.successors(point) else { return None; };
            if edge.guard != Guard::Next { return None; }
            point = edge.to;
        }
        if !evaluated { return None; }
        if let Some((divisor, _)) = quotient {
            if !selected_core || !evaluated_arguments.iter().all(|evaluated| *evaluated) { return None; }
            return Some(ArrayInitial::IndexQuotient(divisor));
        }
        if let Some(constant) = operation.constant {
            let value = compile_parameter_value(expected, CompileParameterValue::Scalar(constant))?;
            return Some(ArrayInitial::Constant(Arc::new(value)));
        }
        (expected == &index_type && operation.operation == Op::ReadName
            && matches!(self.storage(&root, ordinal), SemanticLookup::Found(
                SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position: 0 })
            ))).then_some(ArrayInitial::Index)
    }

    fn generator_index_quotient(
        &mut self, root: &Root, output: usize, index_type: &SemanticType,
    ) -> Option<(std::num::NonZeroU64, [usize; 2])> {
        let SemanticLookup::Found(invocation) = self.invocation(root, output) else { return None; };
        if invocation.target != SemanticInvocationTarget::Core(CoreOperationId::DivTrunc)
            || invocation.signature.inputs.as_slice() != [index_type.clone(), index_type.clone()]
            || invocation.signature.outputs.as_slice() != [index_type.clone()]
        { return None; }
        let SemanticLookup::Found(operands) = self.operands(root, Node::Expression(output)) else { return None; };
        let mut args = [None; 2];
        for operand in operands {
            let (Role::CallArgument(slot), Node::Expression(argument)) = (operand.role, operand.child)
                else { return None; };
            let cell = args.get_mut(slot)?;
            if cell.replace(argument).is_some() { return None; }
        }
        let [Some(index), Some(divisor)] = args else { return None; };
        let SemanticLookup::Found(index_op) = self.operation(root, index) else { return None; };
        if index_op.operation != Op::ReadName || index_op.ty != *index_type ||
            !matches!(self.storage(root, index), SemanticLookup::Found(
                SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position: 0 })
            ))
        { return None; }
        let SemanticLookup::Found(divisor_op) = self.operation(root, divisor) else { return None; };
        if divisor_op.ty != *index_type || divisor_op.operation != Op::Integer { return None; }
        let Some(SemanticConstant::Integer(value)) = divisor_op.constant else { return None; };
        Some((std::num::NonZeroU64::new(u64::try_from(value).ok()?)?, [index, divisor]))
    }

    fn nominal_callable(&mut self, symbol: &SemanticSymbolId, signature: &SemanticType) -> Option<SemanticInstanceId> {
        if symbol.kind != SemanticSymbolKind::Function { return None; }
        let id = SemanticBodyId { module: symbol.module.clone(), name: symbol.name.clone() };
        let SemanticLookup::Found(templates) = self.callable_templates(id) else { return None; };
        let mut candidates = templates.into_iter().filter(|template|
            template.generic_arity == 0 && &template.signature == signature);
        let instance = candidates.next()?.instance(vec![])?;
        candidates.next().is_none().then_some(instance)
    }

    /// Length comes from the same live descriptor or prepared layout
    /// as the checked place. It does not read or initialize any element.
    fn observed_array_extent(&mut self, root: &Root, path: &PathCondition, args: &[Value],
        memory: &Memory<Value>, initial: &InitialArrays,
    ) -> Option<Value> {
        let [Value::Place(place)] = args else { return None; };
        match observed_aggregate_ancestor(place, path, memory, initial) {
            Some(Value::Array(array)) => return Some(Value::Integer(array.length())),
            Some(Value::SparseArray(array)) => return Some(array.extent.value()),
            Some(Value::ReboundArray(array)) => return Some(array.extent.value()),
            _ => (),
        }
        let (object, SemanticType::Array { length, .. }, layout, address) =
            backed_place_geometry(self, root, place, path, memory)? else { return None; };
        let Some(Value::RawAllocation(raw)) = initialized_cell(&object.allocation, memory) else { return None; };
        let inside = raw.span(path, &address, &layout)?;
        (path.fact(&inside) == ConditionFact::AlwaysTrue).then(|| Value::Integer(Term::constant(length)))
    }

    /// Direct checked address of an owned field in an allocation-backed
    /// record. This is not authority to release any raw projection or to
    /// retarget a previously stored checked reference to the new field.
    fn direct_backed_field_release(
        &mut self, root: &Root, occurrence: usize, frame: &Frame, path: &PathCondition,
        memory: &Memory<Value>, arguments: &[Value],
    ) -> Option<(SelectedCallee, SymbolicPlace, ReleasedDescriptor)> {
        let [Value::Place(place @ SymbolicPlace::Field { .. })] = arguments else { return None; };
        let SemanticLookup::Found(operands) = self.operands(root, Node::Expression(occurrence)) else { return None; };
        let Node::Expression(operand) = operands.iter().find(|row| row.role == Role::CallArgument(0))?.child else { return None; };
        let SemanticLookup::Found(operation) = self.operation(root, operand) else { return None; };
        if !matches!(operation.operation, Op::CheckedAddress(_)) { return None; }
        let (owner, ty @ SemanticType::RuntimeArray { .. }, layout, address) =
            backed_place_geometry(self, root, place, path, memory)? else { return None; };
        let Value::RawAllocation(raw) = initialized_cell(&owner.allocation, memory)? else { return None; };
        let (mut candidates, outside) = raw.read_in_context(self, path, &address, &ty, &layout)?;
        if candidates.len() != 1 || !outside.is_empty() { return None; }
        let (covered, value @ Value::ReboundArray(_)) = candidates.pop()? else { return None; };
        if !covered.covers(path) || !observed_region_available(&value, memory) { return None; }
        let Value::ReboundArray(array) = value else { unreachable!(); };
        if !matches!(initialized_cell(&array.allocation, memory), Some(Value::RawAllocation(_))) { return None; }
        let release = array.release.as_ref()?.clone();
        let raw = SymbolicPlace::Raw { allocation: array.allocation.clone(), offset: array.address.clone() };
        Some((release, raw, ReleasedDescriptor::Subplace { generation: array.generation.clone() }))
    }

    fn prepare_checked_access_call(
        &mut self, site: super::super::SemanticCheckedAccessSite, occurrence: usize, point: Point, state: &Arrival,
    ) -> Option<ImplicitCall> {
        let frame = state.frames.last()?;
        let arguments = checked_access_arguments(site, occurrence, frame, &state.path, &state.memory, &state.initial_arrays)?;
        let SemanticLookup::Found(binding) = self.effective_checked_access_policy() else { return None; };
        let callee = site.target(binding);
        let target = ActivationTarget::Nominal(callee.clone());
        // An implicit policy invocation is not permission to bypass an
        // already-active policy body or manufacture a re-entrant result.
        if state.frames.iter().any(|frame| frame.instance.as_ref() == Some(&target)) { return None; }
        let SemanticLookup::Found(graph) = self.graph(&target.root()) else { return None; };
        Some(ImplicitCall { site: ObservedCallSite::CheckedAccess { occurrence }, graph,
            callee: SelectedCallee::Nominal(callee.clone()), selector: SemanticInvocationTarget::Instance(callee),
            arguments, resume_at: Some(point), allocator: None, region: RegionAcquisition::NotApplicable })
    }

    fn prepare_allocator_access(
        &mut self, root: &Root, operand: usize, point: Point, state: &Arrival,
    ) -> SemanticLookup<ImplicitCall> {
        let Some(frame) = state.frames.last() else { return SemanticLookup::Unavailable; };
        let arguments = frame.instance.as_ref().map_or(&[][..], ActivationTarget::type_arguments);
        match self.checked_access_site(root, operand, arguments) {
            SemanticLookup::Found(site @ super::super::SemanticCheckedAccessSite::AllocatorNonNull { .. })
                if site.continuation(operand) == point =>
                self.prepare_checked_access_call(site, operand, point, state)
                    .map_or(SemanticLookup::Unavailable, SemanticLookup::Found),
            SemanticLookup::Absent => SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => SemanticLookup::AmbiguousModule,
            _ => SemanticLookup::Unavailable,
        }
    }

    fn fixed_widen_source_place(
        &mut self, root: &Root, value: usize, frame: &Frame, modules: &ModuleCells, memory: &Memory<Value>, path: &PathCondition, initial: &InitialArrays,
    ) -> Option<SymbolicPlace> {
        let SemanticLookup::Found(operation) = self.operation(root, value) else { return None; };
        let cell_place = |storage: &SemanticStorageFact| {
            let cell = match storage {
                SemanticStorageFact::Local(slot) => frame.locals.get(slot)?,
                SemanticStorageFact::Module(symbol) => modules.get(symbol)?,
                SemanticStorageFact::Capture { slot } => {
                    let CaptureSource::Cell { cell, deferred: None } = &frame.captures.get(*slot)?.source else { return None; };
                    cell
                }
                _ => return None,
            };
            Some(SymbolicPlace::Cell(cell.clone()))
        };
        // A fixed value lowers as an address. Hold the already selected
        // address through allocation, without assigning a place to a
        // temporary, Ready formal, or ambiguous backing.
        let place = match operation.operation {
            Op::ReadName => {
                let SemanticLookup::Found(storage) = self.storage(root, value) else { return None; };
                cell_place(&storage)?
            }
            Op::ReadMember => {
                let SemanticLookup::Found(storage) = self.storage(root, value) else { return None; };
                match self.value_projection(root, value) {
                    SemanticLookup::Absent => cell_place(&storage)?,
                    SemanticLookup::Found(SemanticProjection::Field { owner, name, bits: None, raw_receiver: false }) => {
                        let receiver = match stored_value(&storage, frame, modules, memory)? {
                            Value::Place(address) => address.clone(),
                            Value::Record(_) => cell_place(&storage)?,
                            _ => return None,
                        };
                        SymbolicPlace::Field { source: Box::new(receiver), owner, name }
                    }
                    _ => return None,
                }
            }
            Op::LoadPlace | Op::LoadIndexedPlace => {
                let SemanticLookup::Found(operands) = self.operands(root, Node::Expression(value)) else { return None; };
                let source = operands.iter().find(|row| row.role == Role::ExpressionPlace)?.child;
                let Value::Place(address) = one(&frame.values, source)? else { return None; };
                address.clone()
            }
            _ => return None,
        };
        let established = if includes_indexed_projection(&place) {
            indexed_address_is_in_range(self, root, &place, path, memory, initial)
        } else { place.has_address() };
        (established && observed_pointer_operand(&Value::Place(place.clone()), memory))
            .then(|| freeze_array_place(&place, memory, matches!(place, SymbolicPlace::Index { .. } | SymbolicPlace::Field { .. })))
    }

    fn selected_allocator_value<'a>(
        &mut self, root: &Root, operand: usize, frame: &'a Frame,
        path: &PathCondition, modules: &ModuleCells, memory: &'a Memory<Value>,
    ) -> Option<(SemanticType, std::borrow::Cow<'a, Value>)> {
        let observed = one(&frame.values, Node::Expression(operand))?;
        let SemanticLookup::Found(operation) = self.operation(root, operand) else { return None; };
        if operation.operation != Op::ReadName { return None; }
        let args = frame.instance.as_ref().map_or(&[][..], ActivationTarget::type_arguments);
        let (ty, stored) = match operation.ty.substitute_arguments(args)? {
            SemanticType::CheckedReference { inner, .. } => {
                // Selection freezes a borrowed allocator's address before
                // factory/extent evaluation, not the record at that address.
                let Value::Place(place) = observed else { return None; };
                (*inner, observe_place(place, memory)?)
            }
            ty @ SemanticType::Struct { .. } => {
                // Ordinary selection of an owned allocator holds its slot.
                // The actual callbacks are loaded at acquisition, after an
                // extent or factory expression could have replaced them.
                let SemanticLookup::Found(storage) = self.storage(root, operand) else { return None; };
                (ty, stored_value(&storage, frame, modules, memory)?)
            }
            _ => return None,
        };
        let value = match stored {
            Value::BackedStorage(object) if object.ty == ty => {
                let Value::RawAllocation(raw) = initialized_cell(&object.allocation, memory)? else { return None; };
                let (mut values, open) = raw.read_in_context(self, path, &object.address, &ty, &object.layout)?;
                if !open.is_empty() || values.len() != 1 { return None; }
                let (covered, value @ Value::Record(_)) = values.pop()? else { return None; };
                if !covered.covers(path) { return None; }
                std::borrow::Cow::Owned(value)
            }
            Value::Record(_) => std::borrow::Cow::Borrowed(stored),
            _ => return None,
        };
        Some((ty, value))
    }

    fn allocator_slot_at(&mut self, root: &Root, operand: usize, frame: &Frame,
        path: &PathCondition, modules: &ModuleCells, memory: &Memory<Value>, forwarded: bool,
    ) -> Option<ObservedAllocatorSlot> {
        let argument = Node::Expression(operand);
        let mut source = argument;
        let mut visited = HashSet::new();
        let (operand, operation) = loop {
            if !visited.insert(source) { return None; }
            // A source is admissible only if that exact frame already
            // produced its unique output. No array/place or call replay.
            one(&frame.values, source)?;
            source = match source {
                Node::Block(block) => {
                    let SemanticLookup::Found(outputs) = self.published_outputs(root, block) else { return None; };
                    let [output] = outputs.as_slice() else { return None; };
                    if output.position != 0 || output.projection != 0 { return None; }
                    output.producer
                }
                Node::Expression(ordinal) => {
                    let SemanticLookup::Found(operation) = self.operation(root, ordinal) else { return None; };
                    if operation.operation == Op::ReadName { break (ordinal, operation); }
                    let SemanticLookup::Found(operands) = self.operands(root, source) else { return None; };
                    let child = |role| operands.iter().find(|entry| entry.role == role).map(|entry| entry.child);
                    match operation.operation {
                        Op::Block => child(Role::BlockBody)?,
                        Op::SelectValue => {
                            let condition = one(&frame.values, child(Role::Condition)?)?.as_bool()?;
                            child(selected_if_role(path, condition)?)?
                        }
                        Op::Match => selected_match_arm(frame, child(Role::MatchScrutinee)?)?,
                        _ => return None,
                    }
                }
                Node::Place(_) => return None,
            };
        };
        if forwarded {
            let observed = frame.record_reads.get(&operand)?;
            return Some(ObservedAllocatorSlot {
                operand: argument, source, cell: observed.cell.clone(), version: observed.version.clone(),
                backing_version: observed.backing_version.clone(),
            });
        }
        let arguments = frame.instance.as_ref().map_or(&[][..], ActivationTarget::type_arguments);
        let cell = match operation.ty.substitute_arguments(arguments)? {
            SemanticType::CheckedReference { .. } => {
                let Value::Place(place) = one(&frame.values, Node::Expression(operand))? else { return None; };
                match place {
                    SymbolicPlace::Cell(cell) => cell,
                    SymbolicPlace::ArrayView { source, .. } => {
                        let SymbolicPlace::Cell(cell) = source.as_ref() else { return None; };
                        observe_place(place, memory)?;
                        cell
                    }
                    _ => return None,
                }
            }
            SemanticType::Struct { .. } => {
                let SemanticLookup::Found(storage) = self.storage(root, operand) else { return None; };
                materialized_storage_cell(&storage, frame, modules)?
            }
            _ => return None,
        };
        let observed = observe_record_version(cell, memory)?;
        Some(ObservedAllocatorSlot { operand: argument, source, cell: observed.cell,
            version: observed.version, backing_version: observed.backing_version })
    }

    fn observed_free_all(&mut self, inputs: &[SemanticType], arguments: &[Value]) -> Option<SelectedCallee> {
        let ([ty], [instance]) = (inputs, arguments) else { return None; };
        self.allocator_callback(ty, instance, AllocatorField::FreeAll)
    }

    fn allocator_supports_free_all(&mut self, ty: &SemanticType) -> bool {
        let SemanticType::Struct { module, name } = ty else { return true; };
        let owner = SemanticNominalId { module: module.clone(), name: name.clone(),
            kind: super::super::SemanticNominalKind::Struct };
        match self.allocator_protocol(&owner) {
            SemanticLookup::Found(protocol) => protocol.free_all.is_some(),
            _ => true, // Unclassified protocol cannot prove absence.
        }
    }

    fn allocator_callback(&mut self, ty: &SemanticType, instance: &Value, field: AllocatorField) -> Option<SelectedCallee> {
        let (SemanticType::Struct { module, name }, Value::Record(instance)) = (ty, instance) else { return None; };
        let id = SemanticNominalId { module: module.clone(), name: name.clone(),
            kind: super::super::SemanticNominalKind::Struct };
        let SemanticLookup::Found(protocol) = self.allocator_protocol(&id) else { return None; };
        let (projection, parameters, outputs) = match field {
            AllocatorField::Allocate => (
                protocol.allocate, vec![SemanticType::Primitive(SemanticPrimitive::U64); 2],
                vec![SemanticType::RawPointer(Box::new(SemanticType::Primitive(SemanticPrimitive::U8)))],
            ),
            AllocatorField::Free => (
                protocol.free?,
                vec![SemanticType::RawPointer(Box::new(SemanticType::Primitive(SemanticPrimitive::U8)))],
                vec![SemanticType::Primitive(SemanticPrimitive::Unit)],
            ),
            AllocatorField::FreeAll => (protocol.free_all?, vec![], vec![SemanticType::Primitive(SemanticPrimitive::Unit)]),
        };
        let SemanticProjection::Field { owner, name, bits: None, raw_receiver: false } = projection else { return None; };
        let callback = instance.field(&owner, &name)?;
        callable_value(callback, &SemanticType::Callable { parameters, outputs })
    }

    /// The exact common flow supplies a reachability proof for a narrow
    /// gate only within its same live root activation. Unknown dispatch,
    /// other frames and implicit lifecycle operations are not local edges.
    fn reachable_pending_gates(&mut self, execution: &ExecutionPartition) -> Option<PendingGateReachability> {
        let (root, activation) = match execution.root_call.as_ref() {
            Some(call) => (call.activation.target.root(), Some(call.activation.id().clone())),
            None if matches!(execution.entry_root, Root::ModuleInitialization(_)) => {
                let root = execution.entry_root.clone();
                let SemanticLookup::Found(graph) = self.graph(&root) else { return None; };
                // A startup region has no ActivationId. Do not collapse
                // any other module entry routed by namespace dispatch.
                if graph.entry_points().any(|point| matches!(point, Point::Dispatch { .. }))
                { return None; }
                (root, None)
            }
            None => return None,
        };
        if !execution.deferred_cycles.is_empty()
            || execution.pending.iter().any(|pending| pending.root != root)
            || execution.calls.iter().enumerate().any(|(observation, child)|
                !execution.completed_call(observation, child.activation.id()).is_some_and(|completion| !completion.open))
        { return None; }
        let SemanticLookup::Found(graph) = self.graph(&root) else { return None; };
        let mut work = execution.pending.iter().map(|pending| pending.point).collect::<Vec<_>>();
        let mut visited = HashSet::new();
        let mut gates = HashSet::new();
        while let Some(point) = work.pop() {
            if !visited.insert(point) { continue; }
            if let Point::AnalysisGate { occurrence, .. } = point { gates.insert(occurrence); }
            if !self.flow_point_stays_in_frame(&root, point) { return None; }
            let successors = graph.successors(point);
            if successors.is_empty() && point != graph.completion() && point != Point::Terminal {
                return None;
            }
            work.extend(successors.iter().map(|edge| edge.to));
        }
        Some(PendingGateReachability { root, activation, gates })
    }

    pub(super) fn flow_point_stays_in_frame(&mut self, root: &Root, point: Point) -> bool {
        let local_core = |this: &mut Self, occurrence| matches!(this.invocation(root, occurrence),
            SemanticLookup::Found(invocation) if matches!(invocation.target,
                SemanticInvocationTarget::Core(CoreOperationId::SizeOf | CoreOperationId::AlignOf
                    | CoreOperationId::UintToFloat | CoreOperationId::SintToFloat
                    | CoreOperationId::FloatToSintTrunc | CoreOperationId::FloatToUintTrunc
                    | CoreOperationId::FloatTrunc | CoreOperationId::FloatExtend
                    | CoreOperationId::FloatFloor | CoreOperationId::FloatCeil | CoreOperationId::FloatRoundNearest)));
        match point {
            Point::Leave(Node::Expression(occurrence)) =>
                match self.is_checked_access_expression_leave(root, occurrence) {
                    Some(false) => true,
                    Some(true) => matches!(self.checked_access_site(root, occurrence, &[]), SemanticLookup::Absent),
                    None => false,
                },
            Point::Leave(Node::Place(occurrence)) | Point::Execute(Node::Place(occurrence)) => {
                // Typed place formation may be unfinished, but cannot have
                // entered another frame at this point unless the selected
                // access receipt's scheduler transition belongs here.
                if !matches!(self.operation(root, occurrence), SemanticLookup::Found(operation)
                    if matches!(operation.operation, Op::NamedPlace | Op::FieldPlace | Op::IndexedPlace
                        | Op::IndirectPlace { .. })) { return false; }
                match self.checked_access_site(root, occurrence, &[]) {
                    SemanticLookup::Absent => true,
                    SemanticLookup::Found(access) => access.continuation(occurrence) != point,
                    _ => false,
                }
            }
            Point::Enter(Node::Expression(value)) if self.is_qualified_array_field_value(root, value) != Some(false) =>
                false,
            Point::Enter(_) | Point::Leave(_) | Point::Item { .. } | Point::Terminal
            | Point::AnalysisGate { .. } | Point::AnalysisReport { .. } => true,
            Point::SelectInvocation { occurrence } => local_core(self, occurrence),
            Point::Execute(Node::Expression(ordinal)) => {
                let SemanticLookup::Found(operation) = self.operation(root, ordinal) else { return false; };
                match operation.operation {
                    // A typed ordinary IEEE binary operation cannot
                    // dispatch to the separately prepared integer std policy.
                    Op::Binary(Bin::Add | Bin::Subtract | Bin::Multiply | Bin::Divide | Bin::Remainder)
                        if matches!(operation.ty, SemanticType::Primitive(SemanticPrimitive::F32 | SemanticPrimitive::F64)) => true,
                    Op::Binary(operator) if crate::scalar::integer_mode_policy::binary_policy(operator).is_some() => false,
                    Op::InvokeName | Op::InvokePlace => local_core(self, ordinal),
                    Op::Assign(_) | Op::ConstructCallable | Op::GenerateArray => false,
                    _ => true,
                }
            }
            _ => false,
        }
    }

    fn observed_callable(
        &mut self, invocation: &SemanticInvocation, frame: &Frame,
        path: &PathCondition, modules: &ModuleCells, memory: &Memory<Value>,
    ) -> Option<SelectedCallee> {
        let signature = SemanticType::Callable {
            parameters: invocation.signature.inputs.clone(),
            outputs: invocation.signature.outputs.clone(),
        }.substitute_arguments(frame.instance.as_ref().map_or(&[], ActivationTarget::type_arguments))?;
        let value = match &invocation.target {
            SemanticInvocationTarget::Symbol(symbol) if !modules.contains_key(symbol) =>
                return self.nominal_callable(symbol, &signature).map(SelectedCallee::Nominal),
            SemanticInvocationTarget::Symbol(symbol) =>
                stored_value(&SemanticStorageFact::Module(symbol.clone()), frame, modules, memory)?,
            SemanticInvocationTarget::Local(slot) =>
                stored_value(&SemanticStorageFact::Local(slot.clone()), frame, modules, memory)?,
            SemanticInvocationTarget::Capture { slot } =>
                stored_value(&SemanticStorageFact::Capture { slot: *slot }, frame, modules, memory)?,
            SemanticInvocationTarget::Field {
                receiver, field: SemanticProjection::Field { owner, name, bits: None, raw_receiver: false },
            } => {
                let record = match stored_value(receiver, frame, modules, memory)? {
                    Value::Record(record) => record,
                    Value::BackedStorage(object) => {
                        // Capture this *one* typed field now, before any
                        // argument runs. Unrelated fields or later writes
                        // cannot change the already selected callable.
                        let SemanticType::Struct { module, name: record } = &object.ty else { return None; };
                        if module != &owner.module || record != &owner.name { return None; }
                        let Value::RawAllocation(raw) = initialized_cell(&object.allocation, memory)? else { return None; };
                        let geometry = super::raw::prepared_record_geometry(self, raw.target_layout(), owner)?;
                        let (field, offset, layout) = geometry.into_iter().find(|(field, _, _)| &field.name == name)?;
                        if field.ty != signature { return None; }
                        let (mut selected, outside) = raw.read_in_context(self, path, &object.address.translated(offset),
                            &signature, &layout)?;
                        if !outside.is_empty() || selected.len() != 1 { return None; }
                        let (covered, value) = selected.pop()?;
                        return if covered.covers(path) { callable_value(&value, &signature) } else { None };
                    }
                    Value::Place(place) => match observe_place(place, memory)? {
                        Value::Record(record) => record,
                        _ => return None,
                    },
                    _ => return None,
                };
                record.field(owner, name)?
            }
            _ => return None,
        };
        // Keep the original selector separately from the observed body.
        callable_value(value, &signature)
    }


    fn call_arguments(&mut self, root: &Root, ordinal: usize, frame: &Frame) -> Option<Vec<Value>> {
        let SemanticLookup::Found(operands) = self.operands(root, Node::Expression(ordinal))
            else { return None; };
        let mut inputs = operands.into_iter().filter_map(|operand| match operand.role {
            Role::CallArgument(slot) => Some((slot, operand.child)), _ => None,
        }).collect::<Vec<_>>();
        inputs.sort_unstable_by_key(|(slot, _)| *slot);
        inputs.into_iter().map(|(_, child)| one(&frame.values, child).cloned()).collect()
    }

    fn transfer(
        &mut self, root: &Root, point: Point, state: &mut Frame, path: &PathCondition,
        memory: &mut Memory<Value>, modules: &mut ModuleCells, initial: &InitialArrays, ids: &mut EvaluationIds,
    ) -> bool {
        match point {
            Point::Enter(_) => true,
            Point::PublishQualifiedArray { value } => {
                let args = state.instance.as_ref().map_or(&[][..], ActivationTarget::type_arguments);
                let SemanticLookup::Found(field) = self.qualified_array_field(root, value, args) else { return false; };
                field.widened_length.is_some() && one(&state.values, Node::Expression(value)).and_then(array_generation)
                    .is_some_and(|generation| state.qualified_array_commits.get(&field.authored_initializer) == Some(generation))
            }
            Point::MaterializationFailed { block, item } => state.materialized.get(&(block, item)) == Some(&false),
            Point::Item { block, item } => {
                let (slot, signature) = match self.local_closure_binding(root, block, item) {
                    SemanticLookup::Found(row) => row,
                    SemanticLookup::Absent => return true,
                    _ => return false,
                };
                let Some(signature) = signature.substitute_arguments(
                    state.instance.as_ref().map_or(&[], ActivationTarget::type_arguments)) else { return false; };
                // A self-reference is the very cell installed by this
                // declaration, not a later declaration or another frame.
                let cell = memory.reserve(ids);
                Arc::make_mut(&mut state.locals).insert(slot, cell.clone());
                let Some(closure) = self.construct_closure(root, SemanticClosureSite::LocalFunction { block, item },
                    &signature, state, modules, memory, ids) else { return false; };
                memory.write(ids, &cell, Value::Closure(closure))
            }
            Point::Leave(node @ Node::Block(block)) => {
                let SemanticLookup::Found(outputs) = self.published_outputs(root, block) else { return false; };
                let mut values = Vec::with_capacity(outputs.len());
                for output in outputs {
                    let Some(value) = state.values.get(&output.producer)
                        .and_then(|observed| observed.get(output.projection)) else { return false; };
                    if output.position != values.len() { return false; }
                    values.push(value.clone());
                }
                state.values.insert(node, values);
                true
            }
            Point::Leave(_) => true,
            Point::PreviousValues(SemanticAssignmentSite::Block { block, item }) => {
                // The compound case additionally observes old destination
                // values here; it is not handled by plain installation.
                matches!(self.assignment_group(root, block, item),
                    SemanticLookup::Found(assignment) if assignment.compound.is_none()
                        && assignment.unresolved_producer_arities.is_empty())
            }
            Point::Install { block, item } => {
                if let Some(frozen) = state.expression_install.take() {
                    if frozen.site != (SemanticAssignmentSite::Block { block, item }) ||
                        !frozen.compound || frozen.completed_lanes != frozen.installs.len()
                    { return false; }
                    for (place, value) in frozen.installs {
                        if !update_place(self, place, value, state, modules, memory, initial, path, ids) { return false; }
                    }
                    return true;
                }
                match self.assignment_group(root, block, item) {
                    SemanticLookup::Found(assignment) => {
                        if assignment.compound.is_some() || !assignment.unresolved_producer_arities.is_empty()
                            || assignment.outputs.len() != assignment.destinations.len()
                        {
                            return false;
                        }
                        // Freeze every target and RHS projection before the
                        // first published memory update (D-0028).
                        let installs = assignment.outputs.into_iter().zip(assignment.destinations).map(
                            |((producer, slot), destination)| {
                                let value = state.values.get(&Node::Expression(producer))?.get(slot)?.clone();
                                let Value::Place(place) = one(&state.values, Node::Place(destination))?
                                    else { return None; };
                                Some((place.clone(), value))
                            }
                        ).collect::<Option<Vec<_>>>();
                        let Some(installs) = installs else { return false; };
                        for (place, value) in installs {
                            if !update_place(self, place, value, state, modules, memory, initial, path, ids) { return false; }
                        }
                        return true;
                    }
                    SemanticLookup::Absent => (),
                    SemanticLookup::Unavailable | SemanticLookup::AmbiguousModule => return false,
                }

                let SemanticLookup::Found(binding) = self.binding_install(root, block, item) else {
                    return false;
                };
                match binding.materialization {
                    SemanticMaterialization::Infallible => (),
                    SemanticMaterialization::BeforeInitializer => match state.materialized.remove(&(block, item)) {
                        Some(true) => (),
                        Some(false) => return true, // no initializer executed on this edge
                        None => return false,
                    },
                    SemanticMaterialization::GeneratedArray => {
                        let SemanticBindingStep::Values { primary, .. } = binding.initialization else { return false; };
                        let Some(Value::SparseArray(_) | Value::NoAllocation) =
                            one(&state.values, Node::Expression(primary)) else { return false; };
                    }
                }
                let mut raw_initializer = state.raw_array_initializers.remove(&(block, item));
                let mut raw_object = state.raw_object_initializers.remove(&(block, item));
                let generated_failed = binding.materialization == SemanticMaterialization::GeneratedArray
                    && matches!(binding.initialization, SemanticBindingStep::Values { primary, .. }
                        if matches!(one(&state.values, Node::Expression(primary)), Some(Value::NoAllocation)));
                if binding.receivers.iter().any(|r| r.allocator.is_some()) && !generated_failed
                    && (binding.receivers.len() != 1 || (raw_initializer.is_none() && raw_object.is_none()))
                { return false; }
                for receiver in binding.receivers {
                    let mut initial = match &binding.initialization {
                        SemanticBindingStep::Uninitialized => None,
                        SemanticBindingStep::Values { primary, secondary } => {
                            let primary = Node::Expression(*primary);
                            let value = if receiver.position == 0 {
                                state.values.get(&primary).and_then(|values| values.first())
                            } else {
                                match secondary.get(receiver.position - 1) {
                                    Some(SemanticBindingValue::Project { output }) =>
                                        state.values.get(&primary).and_then(|values| values.get(*output)),
                                    Some(SemanticBindingValue::Evaluate { occurrence, .. }) =>
                                        one(&state.values, Node::Expression(*occurrence)),
                                    None => None,
                                }
                            };
                            let Some(value) = value else { return false; };
                            Some(value.clone())
                        }
                        SemanticBindingStep::AllocationExtent(lengths) => {
                            let (element, extent) = match &receiver.ty {
                                SemanticType::Array { element, length } => (element, Term::constant(*length).into()),
                                SemanticType::RuntimeArray { element } => {
                                    let Some((_, ordinal)) = lengths.iter().find(|(slot, _)| *slot == receiver.position)
                                        else { return false; };
                                    let Some(extent) = one(&state.values, Node::Expression(*ordinal))
                                        .and_then(|value| ArrayIndex::observed(path, value))
                                        else { return false; };
                                    (element, extent)
                                }
                                _ => return false,
                            };
                            Some(Value::SparseArray(SparseArray::unwritten(
                                ids.array_instance(), element.as_ref().clone(), extent,
                            )))
                        },
                    };
                    if let Some(backing) = raw_initializer.take() {
                        let Some(initialized) = initial.as_ref() else { return false; };
                        let Some(value) = initialize_raw_array(backing, initialized, path, memory, ids)
                            else { return false; };
                        initial = Some(value);
                    }
                    if let Some(backed) = raw_object.take() {
                        let Some(initialized) = initial.as_ref() else { return false; };
                        let Some(Value::RawAllocation(data)) = initialized_cell(&backed.allocation, memory)
                            else { return false; };
                        let Some((mut accepted, outside)) = data.written(path, &backed.address, &backed.ty, &backed.layout, initialized)
                            else { return false; };
                        if !outside.is_empty() || accepted.len() != 1 { return false; }
                        let (_, updated) = accepted.pop().expect("one exact backing row");
                        if !memory.write(ids, &backed.allocation, Value::RawAllocation(updated)) { return false; }
                        initial = Some(Value::BackedStorage(Arc::new(backed)));
                    }
                    let old = match &receiver.storage {
                        SemanticStorageFact::Local(local) => state.locals.get(local).cloned(),
                        SemanticStorageFact::Module(symbol) => modules.get(symbol).cloned(),
                        _ => return false,
                    };
                    let cell = old.unwrap_or_else(|| memory.reserve(ids));
                    if initial.is_some_and(|value| !memory.write(ids, &cell, value)) { return false; }
                    match receiver.storage {
                        SemanticStorageFact::Local(local) => { Arc::make_mut(&mut state.locals).insert(local, cell); }
                        SemanticStorageFact::Module(symbol) => { Arc::make_mut(modules).insert(symbol, cell); }
                        _ => unreachable!("storage rejected before installation"),
                    }
                }
                true
            },
            Point::Execute(node @ (Node::Expression(ordinal) | Node::Place(ordinal))) => {
                if matches!(node, Node::Expression(_)) {
                    if let Some(frozen) = state.expression_install.take() {
                        if frozen.site != (SemanticAssignmentSite::Expression { occurrence: ordinal }) ||
                            (frozen.compound && frozen.completed_lanes != frozen.installs.len())
                        { return false; }
                        for (place, value) in frozen.installs {
                            if !update_place(self, place, value, state, modules, memory, initial, path, ids) { return false; }
                        }
                        state.values.insert(node, frozen.previous);
                        return true;
                    }
                }
                let SemanticLookup::Found(op) = self.operation(root, ordinal) else { return false; };
                if op.operation == Op::NamedPlace {
                    let Some(place) = self.select_named_place(root, ordinal, state, memory, modules, ids)
                        else { return false; };
                    state.values.insert(node, vec![Value::Place(place)]);
                    return true;
                }
                let Some(ty) = op.ty.substitute_arguments(state.instance.as_ref().map_or(&[], ActivationTarget::type_arguments))
                    else { return false; };
                let op = ObservedOperation { ty, ..op };
                if op.operation == Op::ConstructCallable {
                    let Node::Expression(occurrence) = node else { return false; };
                    let Some(closure) = self.construct_closure(root, SemanticClosureSite::Literal { occurrence },
                        &op.ty, state, modules, memory, ids) else { return false; };
                    state.values.insert(node, vec![Value::Closure(closure)]);
                    return true;
                }
                let Some(values) = self.eval_observed(root, node, &op, state, path, memory, modules, initial)
                else { return false; };
                if op.operation == Op::ReadName && matches!(values.as_slice(), [Value::Record(_)]) {
                    if let SemanticLookup::Found(storage) = self.storage(root, ordinal) {
                        if let Some(observed) = materialized_storage_cell(&storage, state, modules)
                            .and_then(|cell| observe_record_version(cell, memory))
                        {
                            Arc::make_mut(&mut state.record_reads).insert(ordinal, observed);
                        }
                    }
                }
                state.values.insert(node, values);
                true
            }
            _ => false,
        }
    }

    fn construct_closure(
        &mut self, owner: &Root, site: SemanticClosureSite, signature: &SemanticType, parent: &mut Frame,
        modules: &ModuleCells, memory: &mut Memory<Value>, ids: &mut EvaluationIds,
    ) -> Option<Arc<SymbolicClosure>> {
        if !matches!(signature, SemanticType::Callable { .. }) { return None; }
        let lexical = super::prepared::closure_address(owner, site)?;
        if !matches!(self.flow(&lexical), SemanticLookup::Found(_)) { return None; }
        let mut captures = Vec::new();
        loop {
            let origin = match self.capture(&lexical, captures.len()) {
                SemanticLookup::Found(origin) => origin,
                SemanticLookup::Absent => break,
                SemanticLookup::Unavailable | SemanticLookup::AmbiguousModule => return None,
            };
            let source = match &origin.storage {
                SemanticStorageFact::Module(symbol) => CaptureSource::Cell { cell: modules.get(symbol)?.clone(), deferred: None },
                SemanticStorageFact::Local(slot) if &origin.owner == owner => {
                    let cell = match parent.locals.get(slot) {
                        Some(cell) => cell.clone(),
                        None => {
                            let SemanticLocalSlot::Parameter { position } = slot else { return None; };
                            let input = parent.arguments.get(*position)?;
                            let cell = memory.reserve(ids);
                            if let RegionInput::Ready(value) = input {
                                if !memory.write(ids, &cell, value.clone()) { return None; }
                            }
                            Arc::make_mut(&mut parent.locals).insert(slot.clone(), cell.clone());
                            cell
                        }
                    };
                    let deferred = match slot {
                        SemanticLocalSlot::Parameter { position } => match parent.arguments.get(*position)? {
                            RegionInput::Demand(key) =>
                                Some(LexicalInputs::live(owner, parent).retain(*key)),
                            RegionInput::Ready(_) => None,
                        },
                        _ => None,
                    };
                    CaptureSource::Cell { cell, deferred }
                }
                SemanticStorageFact::Local(_) => {
                    let inherited = parent.captures.iter().find(|capture|
                        capture.origin.owner == origin.owner && capture.origin.storage == origin.storage)?;
                    inherited.source.clone()
                }
                _ => return None,
            };
            captures.push(CapturedCell { origin, source });
        }
        // Capturing several parameters may reserve several cells.
        // Snapshot their final common lexical descriptors, not the partial
        // map seen while visiting an earlier capture in isolation.
        for capture in &mut captures {
            if &capture.origin.owner == owner {
                if let CaptureSource::Cell { deferred: Some(prior), .. } = &mut capture.source {
                    *prior = LexicalInputs::live(owner, parent).retain(prior.key);
                }
            }
        }
        Some(Arc::new(SymbolicClosure {
            target: ActivationTarget::Lexical {
                root: lexical, type_arguments: parent.instance.as_ref()
                    .map_or_else(|| Arc::from([]), |target| Arc::from(target.type_arguments())),
                identity: ids.closure(),
            },
            signature: signature.clone(), captures: captures.into(),
        }))
    }

    fn select_named_place(
        &mut self, root: &Root, ordinal: usize, frame: &mut Frame, memory: &mut Memory<Value>,
        modules: &ModuleCells, ids: &mut EvaluationIds,
    ) -> Option<SymbolicPlace> {
        let SemanticLookup::Found(origin) = self.storage(root, ordinal) else { return None; };
        Some(match origin {
            SemanticStorageFact::Local(local) => {
                if let Some(cell) = frame.locals.get(&local) {
                    SymbolicPlace::Cell(cell.clone())
                } else if let SemanticLocalSlot::Parameter { position } = local {
                    // A place must refer to the caller's cell after a
                    // call boundary, not the callee's equal slot number.
                    let value = frame.arguments.get(position)?.ready()?.clone();
                    let cell = memory.reserve(ids);
                    if !memory.write(ids, &cell, value) { return None; }
                    Arc::make_mut(&mut frame.locals).insert(local, cell.clone());
                    SymbolicPlace::Cell(cell)
                } else {
                    SymbolicPlace::Unbound(SemanticStorageFact::Local(local))
                }
            }
            SemanticStorageFact::Capture { slot } => SymbolicPlace::Cell(frame.captures.get(slot)?.cell()?.clone()),
            SemanticStorageFact::Module(symbol) => modules.get(&symbol).cloned().map_or_else(
                || SymbolicPlace::Unbound(SemanticStorageFact::Module(symbol)), SymbolicPlace::Cell,
            ),
            _ => return None,
        })
    }

    fn bitcast_packed_value(
        &mut self, source: &SemanticType, target: &SemanticType, value: &Value, path: &PathCondition,
    ) -> Option<Value> {
        use super::machine_scalar as scalar;
        let (record_type, backing_type, decode) = if matches!(target, SemanticType::Struct { .. }) {
            (target, source, true)
        } else { (source, target, false) };
        let SemanticType::Struct { module, name } = record_type else { return None; };
        let owner = SemanticNominalId { module: module.clone(), name: name.clone(), kind: SemanticNominalKind::Struct };
        let SemanticLookup::Found(SemanticDefinition::Struct { fields, bit_backing: Some(backing), .. }) =
            self.nominal_definition(&owner) else { return None; };
        if &backing != backing_type { return None; }
        let width = u32::try_from(scalar::byte_width(&backing)?.checked_mul(8)?).ok()?;
        let mut field_mask = 0_u128;
        let mut representation = if decode { scalar::observed_bits(path, &backing, value)? } else { 0 };
        let mut projected = BTreeMap::new();
        for field in &fields {
            let bits = field.bits?;
            if bits.width == 0 || bits.offset.checked_add(bits.width)? > width { return None; }
            let mask = scalar::width_mask(bits.width)?;
            let shifted = mask << bits.offset;
            if field_mask & shifted != 0 { return None; }
            field_mask |= shifted;
            if decode {
                let value = scalar::packed_field_value(&field.ty, bits.width, (representation >> bits.offset) & mask)?;
                if projected.insert(field.name.clone(), value).is_some() { return None; }
            } else {
                let Value::Record(record) = value else { return None; };
                let field_value = record.field(&owner, &field.name)?;
                representation |= scalar::packed_field_bits(path, &field.ty, field_value, bits.width)? << bits.offset;
            }
        }
        let padding_mask = scalar::width_mask(width)? & !field_mask;
        if decode {
            let packed = packed_domains(&fields, true)?;
            Some(Value::Record(SymbolicRecord {
                owner, fields: Arc::new(projected), packed, observed_padding: Some(representation & padding_mask),
            }))
        } else {
            let Value::Record(record) = value else { return None; };
            if record.owner != owner { return None; }
            if padding_mask != 0 { representation |= record.observed_padding? & padding_mask; }
            scalar::value_from_bits(&backing, representation)
        }
    }

    fn observed_utf8_text(&mut self, ty: &SemanticType, value: &Value, path: &PathCondition)
        -> Option<Arc<str>>
    {
        let SemanticType::Struct { module, name } = ty else { return None; };
        let owner = SemanticNominalId { module: module.clone(), name: name.clone(),
            kind: super::super::SemanticNominalKind::Struct };
        if !self.is_utf8_literal_layout(&owner) { return None; }
        let record = match value {
            Value::Text(text) => return Some(Arc::clone(text)),
            Value::Record(record) => record,
            _ => return None,
        };
        let length = usize::try_from(super::pure::exact_integer_value(path, record.field(&owner, "length")?)?).ok()?;
        let (text, offset) = match record.field(&owner, "data")? {
            Value::Null if length == 0 => return Some(Arc::from("")),
            Value::Place(SymbolicPlace::StaticUtf8 { text, offset }) => (text, offset),
            // A pointer to other storage does not itself prove its bytes.
            _ => return None,
        };
        let bounds = offset.difference_bounds(&super::RawByteAddress::zero(), path);
        let start = bounds.low.filter(|value| Some(value) == bounds.high.as_ref())?;
        let start = usize::try_from(start).ok()?;
        let bytes = text.as_bytes().get(start..start.checked_add(length)?)?;
        Some(std::str::from_utf8(bytes).ok()?.into())
    }

    fn observed_binary_operands<'frame>(&mut self, root: &Root, node: Node, frame: &'frame Frame)
        -> Option<[&'frame Value; 2]>
    {
        let SemanticLookup::Found(operands) = self.operands(root, node) else { return None; };
        let value = |role| one(&frame.values, operands.iter().find(|operand| operand.role == role)?.child);
        Some([value(Role::BinaryLeft)?, value(Role::BinaryRight)?])
    }

    fn transfer_observed_binary(&mut self, root: &Root, node: Node, operator: PureOp,
        frame: &Frame, path: &PathCondition,
    ) -> Option<super::pure::ObservedBinaryTransfer> {
        let values = self.observed_binary_operands(root, node, frame)?.map(Value::clone);
        operator.observed_binary(path, &values)
    }

    /// No checks, calls, guards or other work may remain after this
    /// producer. A total subexpression does not certify its enclosing term.
    fn is_direct_proof_output(&mut self, root: &Root, graph: &ExecutionGraph, node: Node) -> bool {
        let end = graph.completion();
        let Point::Leave(Node::Block(block)) = end else { return false; };
        let direct = |from, to| matches!(graph.successors(from), [edge] if edge.guard == Guard::Next && edge.to == to);
        direct(Point::Execute(node), Point::Leave(node)) && direct(Point::Leave(node), end)
            && matches!(self.published_outputs(root, block), SemanticLookup::Found(outputs)
                if matches!(outputs.as_slice(), [out] if out.producer == node && out.projection == 0 && out.position == 0))
    }

    /// A nonnull alias relation may still be unresolved. Its absence does
    /// not erase the exact both-null/one-null arrivals of this comparison.
    /// Two opaque raw addresses may acquire a correlated representation at
    /// the real target. It is never an ownership or liveness fact.
    fn partition_opaque_pointer_nullity(
        &mut self, root: &Root, ordinal: usize, frame: &Frame, path: &PathCondition, memory: &Memory<Value>,
    ) -> Option<(Vec<(PathCondition, Value)>, Vec<PathCondition>)> {
        let SemanticLookup::Found(operation) = self.operation(root, ordinal) else { return None; };
        let relation = match operation.operation {
            Op::Binary(Bin::Equal) => Relation::Eq,
            Op::Binary(Bin::NotEqual) => Relation::Ne,
            _ => return None,
        };
        let [left, right] = self.observed_binary_operands(root, Node::Expression(ordinal), frame)?;
        let opaque = |value: &Value| matches!(value, Value::OpaqueRawPointer(_) | Value::OpaqueCheckedReference(_));
        if (!opaque(left) && !opaque(right))
            || !observed_pointer_operand(left, memory) || !observed_pointer_operand(right, memory)
        { return None; }
        let is_null = |value: &Value| {
            let rows = PureOp::ComparePointers(Relation::Eq).transfer(path, &[value.clone(), Value::Null])?;
            match rows.values.as_slice() {
                [(_, Value::Bool(test))] => Some(test.clone()),
                _ => None,
            }
        };
        let (left_null, right_null) = (is_null(left)?, is_null(right)?);
        let raw_width = if matches!((left, right), (Value::OpaqueRawPointer(_), Value::OpaqueRawPointer(_))) {
            match self.target_layout(root) {
                SemanticLookup::Found(layout) => super::raw::standard_address_width(layout),
                _ => None,
            }
        } else { None };
        let args = [left.clone(), right.clone()];
        let operation = PureOp::ComparePointers(relation);
        let mut known = Vec::new();
        let mut unresolved = Vec::new();
        for left_is_null in [true, false] {
            for arrived in path.refine(&left_null, left_is_null) {
                for right_is_null in [true, false] {
                    for mut row in arrived.refine(&right_null, right_is_null) {
                        if !left_is_null && !right_is_null {
                            if let (Some(width), [Value::OpaqueRawPointer(left), Value::OpaqueRawPointer(right)]) =
                                (raw_width, &args)
                            {
                                let Some(represented) = row.with_raw_address(left, width)
                                    .and_then(|row| row.with_raw_address(right, width))
                                else { unresolved.push(row); continue; };
                                row = represented;
                            }
                        }
                        if let Some(result) = operation.transfer(&row, &args) {
                            known.extend(result.values);
                            unresolved.extend(result.arithmetic_violation);
                        } else {
                            unresolved.push(row);
                        }
                    }
                }
            }
        }
        Some((known, unresolved))
    }

    fn eval_observed(&mut self, root: &Root, node: Node, op: &ObservedOperation,
        state: &Frame, path: &PathCondition,
        memory: &Memory<Value>, modules: &ModuleCells, initial: &InitialArrays,
    ) -> Option<Vec<Value>> {
        if let Some(constant) = &op.constant {
            return match constant {
                SemanticConstant::Boolean(value) => Some(vec![Value::Bool(Condition::Constant(*value))]),
                SemanticConstant::Integer(value) => Some(vec![Value::Integer(Term::constant(value.clone()))]),
                SemanticConstant::Char(ch) => Some(vec![Value::Char(*ch)]),
                SemanticConstant::FloatBits(bits) => match op.ty {
                    SemanticType::Primitive(SemanticPrimitive::F32) => {
                        let value = f64::from_bits(*bits) as f32;
                        value.is_finite().then(|| vec![Value::Float32(value.to_bits())])
                    }
                    SemanticType::Primitive(SemanticPrimitive::F64) =>
                        f64::from_bits(*bits).is_finite().then(|| vec![Value::Float64(*bits)]),
                    _ => None,
                },
                SemanticConstant::Utf8(bytes) => Some(vec![Value::Text(std::str::from_utf8(bytes).ok()?.into())]),
            };
        }
        if let Node::Expression(ordinal) = node {
            if matches!(op.operation, Op::ConstructArray | Op::ConstructStruct) {
                if let SemanticLookup::Found(container) = self.analysis_container(root, ordinal) {
                    let SemanticLookup::Found(children) = self.operands(root, node) else { return None; };
                    let mut values = Vec::new();
                    for child in children {
                        let position = match child.role {
                            Role::AggregateField(position) | Role::AggregateElement(position) => position,
                            _ => return None,
                        };
                        let Node::Expression(ordinal) = child.child else { return None; };
                        let SemanticLookup::Found(operation) = self.operation(root, ordinal) else { return None; };
                        let ty = operation.ty.substitute_arguments(
                            state.instance.as_ref().map_or(&[], ActivationTarget::type_arguments))?;
                        values.push((position, AnalysisOperand { ty, value: one(&state.values, child.child)?.clone() }));
                    }
                    values.sort_unstable_by_key(|(position, _)| *position);
                    return match container {
                        AnalysisContainer::Record(names) if names.len() == values.len() =>
                            Some(vec![Value::AnalysisRecord(Arc::new(names.into_iter().zip(values.into_iter().map(|(_, v)| v)).collect()))]),
                        AnalysisContainer::List =>
                            Some(vec![Value::AnalysisList(values.into_iter().map(|(_, v)| v).collect())]),
                        _ => None,
                    };
                }
            }
        }
        if matches!(op.operation, Op::ReadMember | Op::ConstructEnum) {
            let Node::Expression(ordinal) = node else { return None; };
            if let SemanticLookup::Found(SemanticProjection::Variant { owner, tag, .. }) =
                self.variant_constructor(root, ordinal)
            {
                let SemanticLookup::Found(operands) = self.operands(root, node) else { return None; };
                let mut payload = operands.into_iter().filter_map(|operand| match operand.role {
                    Role::AggregateElement(position) => Some((position, operand.child)),
                    _ => None,
                }).collect::<Vec<_>>();
                payload.sort_unstable_by_key(|(position, _)| *position);
                let payload = payload.into_iter().map(|(_, child)| one(&state.values, child).cloned())
                    .collect::<Option<Vec<_>>>()?;
                return Some(vec![Value::Enumeration(SymbolicEnum { owner, tag, payload: payload.into() })]);
            }
        }
        if matches!(op.operation, Op::ReadName | Op::ReadMember) {
            let Node::Expression(ordinal) = node else { return None; };
            let SemanticLookup::Found(storage) = self.storage(root, ordinal) else { return None; };
            if storage == SemanticStorageFact::Null { return Some(vec![Value::Null]); }
            let value = match &storage {
                SemanticStorageFact::Module(symbol) if !modules.contains_key(symbol) => {
                    let instance = self.nominal_callable(symbol, &op.ty)?;
                    return match (op.operation, self.value_projection(root, ordinal)) {
                        (Op::ReadName, _) | (Op::ReadMember, SemanticLookup::Absent) =>
                            Some(vec![Value::Callable(instance)]),
                        _ => None,
                    };
                }
                _ => stored_value(&storage, state, modules, memory)?,
            };
            if op.operation == Op::ReadName { return Some(vec![value.clone()]); }
            return match self.value_projection(root, ordinal) {
                SemanticLookup::Found(SemanticProjection::Field { owner, name, raw_receiver: false, .. }) => {
                    let receiver = match value {
                        Value::Place(place) => observe_place(place, memory)?,
                        value => value,
                    };
                    match receiver {
                        Value::Record(record) => {
                            let field = record.field(&owner, &name)?;
                            observed_region_available(field, memory).then(|| vec![field.clone()])
                        }
                        Value::Text(text) if self.is_utf8_literal_layout(&owner) => match name.as_str() {
                            "length" if op.ty == SemanticType::Primitive(SemanticPrimitive::U64) =>
                                Some(vec![Value::Integer(Term::constant(u64::try_from(text.len()).ok()?))]),
                            "data" if matches!(&op.ty, SemanticType::RawPointer(inner)
                                if **inner == SemanticType::Primitive(SemanticPrimitive::U8)) =>
                                Some(vec![Value::Place(SymbolicPlace::StaticUtf8 {
                                    text: Arc::clone(text), offset: super::RawByteAddress::zero(),
                                })]),
                            _ => None,
                        },
                        _ => None,
                    }
                }
                // A qualified ordinary module value is not a field projection.
                SemanticLookup::Absent if matches!(&storage, SemanticStorageFact::Module(_)) => Some(vec![value.clone()]),
                _ => None,
            };
        }
        let SemanticLookup::Found(operands) = self.operands(root, node) else { return None; };
        let child = |role| operands.iter().find(|operand| operand.role == role).map(|operand| operand.child);
        let boolean = |role| one(&state.values, child(role)?)?.as_bool();
        use ConditionFact::*;
        match op.operation {
            Op::Unary(UnaryOperator::LogicalNot) => {
                let operand = Value::Bool(boolean(Role::UnaryOperand)?.clone());
                let partition = PureOp::Not.transfer(path, &[operand])?;
                let [(_, value)] = partition.values.as_slice() else { return None; };
                Some(vec![value.clone()])
            },
            Op::Unary(operator @ (UnaryOperator::BitwiseNot | UnaryOperator::Negate)) => {
                let value = one(&state.values, child(Role::UnaryOperand)?)?;
                if operator == UnaryOperator::Negate {
                    if let SemanticType::Primitive(primitive) = op.ty {
                        if let Some(ty) = IntegerType::from_primitive(primitive) {
                            // This is only the common exact numerical
                            // result. Do not decide overflow policy here.
                            let partition = PureOp::SubChecked(ty).transfer(path,
                                &[Value::Integer(Term::constant(0)), value.clone()])?;
                            if !partition.arithmetic_violation.is_empty() { return None; }
                            let [(covered, result)] = partition.values.as_slice() else { return None; };
                            return covered.covers(path).then(|| vec![result.clone()]);
                        }
                    }
                }
                let operation = match (operator, &op.ty) {
                    (UnaryOperator::BitwiseNot, SemanticType::Primitive(primitive)) =>
                        PureOp::BitwiseNot(IntegerType::from_primitive(*primitive)?),
                    (UnaryOperator::Negate, SemanticType::Primitive(SemanticPrimitive::F32 | SemanticPrimitive::F64)) =>
                        PureOp::NegateFloat,
                    _ => return None,
                };
                let partition = operation.transfer(path, std::slice::from_ref(value))?;
                let [(_, result)] = partition.values.as_slice() else { return None; };
                Some(vec![result.clone()])
            },
            Op::Binary(operator @ (Bin::BitAnd | Bin::BitOr | Bin::BitXor)) => {
                let SemanticType::Primitive(primitive) = &op.ty else { return None; };
                let left = one(&state.values, child(Role::BinaryLeft)?)?;
                let right = one(&state.values, child(Role::BinaryRight)?)?;
                let partition = PureOp::Bitwise(operator, IntegerType::from_primitive(*primitive)?)
                    .transfer(path, &[left.clone(), right.clone()])?;
                let [(_, value)] = partition.values.as_slice() else { return None; };
                Some(vec![value.clone()])
            },
            Op::Binary(op @ (Bin::And | Bin::Or)) => {
                let left = boolean(Role::BinaryLeft)?.clone();
                let fact = path.fact(&left);
                let skipped = (op == Bin::And && fact == AlwaysFalse) || (op == Bin::Or && fact == AlwaysTrue);
                if skipped { return Some(vec![Value::Bool(left)]); }
                let right = boolean(Role::BinaryRight)?.clone();
                let operator = if op == Bin::And { PureOp::And } else { PureOp::Or };
                let partition = operator.transfer(path, &[Value::Bool(left), Value::Bool(right)])?;
                let [(_, value)] = partition.values.as_slice() else { return None; };
                Some(vec![value.clone()])
            }
            Op::Binary(op @ (Bin::Equal | Bin::NotEqual | Bin::Less | Bin::LessEqual | Bin::Greater | Bin::GreaterEqual)) => {
                let left = one(&state.values, child(Role::BinaryLeft)?)?;
                let right = one(&state.values, child(Role::BinaryRight)?)?;
                let relation = match op {
                    Bin::Equal => Relation::Eq, Bin::NotEqual => Relation::Ne,
                    Bin::Less => Relation::Lt, Bin::LessEqual => Relation::Le,
                    Bin::Greater => Relation::Gt, Bin::GreaterEqual => Relation::Ge,
                    _ => unreachable!("comparison operator"),
                };
                if matches!(relation, Relation::Eq | Relation::Ne) {
                    if let (address @ Value::Place(place), Value::Null)
                        | (Value::Null, address @ Value::Place(place)) = (left, right)
                    {
                        if observed_pointer_operand(address, memory) && indexed_address_is_in_range(self, root, place, path, memory, initial) {
                            return Some(vec![Value::Bool(Condition::Constant(relation == Relation::Ne))]);
                        }
                    }
                }
                if matches!(relation, Relation::Eq | Relation::Ne)
                    && super::raw::disjoint_live_addresses(path, memory, left, right)
                {
                    return Some(vec![Value::Bool(Condition::Constant(relation == Relation::Ne))]);
                }
                if let (Value::ArtifactId(a), Value::ArtifactId(b)) = (left, right) {
                    return Some(vec![Value::Bool(Condition::Constant(match relation {
                        Relation::Eq => a == b, Relation::Ne => a != b, _ => return None,
                    }))]);
                }
                let op = match (left, right) {
                    (left, right) if left.is_integer() && right.is_integer() =>
                        PureOp::CompareIntegers(relation),
                    (Value::Bool(_), Value::Bool(_)) => PureOp::CompareBooleans(relation),
                    (left, right) if FiniteOrder::of(left).is_some() && FiniteOrder::of(right).is_some() =>
                        PureOp::CompareScalars(relation),
                    (Value::Null | Value::Place(_) | Value::OpaqueRawPointer(_) | Value::OpaqueCheckedReference(_),
                     Value::Null | Value::Place(_) | Value::OpaqueRawPointer(_) | Value::OpaqueCheckedReference(_))
                        if observed_pointer_operand(left, memory) && observed_pointer_operand(right, memory) =>
                        PureOp::ComparePointers(relation),
                    _ => return None,
                };
                let partition = op.transfer(path, &[left.clone(), right.clone()])?;
                let [(_, answer)] = partition.values.as_slice() else { return None; };
                Some(vec![answer.clone()])
            }
            Op::Match => state.values.get(&selected_match_arm(state, child(Role::MatchScrutinee)?)?).cloned(),
            Op::SelectValue | Op::SelectUnit => {
                let selected = selected_if_role(path, boolean(Role::Condition)?)?;
                if op.operation == Op::SelectUnit { Some(vec![Value::Unit]) }
                else { state.values.get(&child(selected)?).cloned() }
            }
            Op::IndexedPlace => {
                let Value::Place(base) = one(&state.values, child(Role::PlaceBase)?)?
                    else { return None; };
                let value = one(&state.values, child(Role::PlaceIndex)?)?;
                let index = ArrayIndex::observed(path, value)?;
                Some(vec![Value::Place(SymbolicPlace::Index { source: Box::new(base.clone()), index })])
            }
            Op::IndirectPlace { .. } => {
                let value @ Value::Place(_) = one(&state.values, child(Role::DereferencePointer)?)?
                    else { return None; };
                Some(vec![value.clone()])
            }
            Op::CheckedAddress(_) | Op::RawAddress => {
                let Value::Place(place) = one(&state.values, child(Role::ExpressionPlace)?)?
                    else { return None; };
                if let SymbolicPlace::Cell(cell) = place {
                    if matches!(memory.observe(cell)?.state, CellState::Initialized(Value::NoAllocation)) {
                        return Some(vec![Value::Null]);
                    }
                }
                let place = if matches!(op.operation, Op::CheckedAddress(_)) {
                    freeze_array_place(place, memory, true)
                } else if let Some((object, _, _, offset)) = backed_place_geometry(self, root, place, path, memory) {
                    SymbolicPlace::Raw { allocation: object.allocation.clone(), offset }
                } else if contains_array_view(place) || rebound_storage(place, memory).is_some() {
                    rebound_raw_address(place, memory, path)?
                } else { place.clone() };
                Some(vec![Value::Place(place)])
            }
            Op::Block => {
                let result = state.values.get(&child(Role::BlockBody)?)?;
                if result.is_empty() && op.ty == SemanticType::Primitive(SemanticPrimitive::Unit) {
                    // The empty block is a logical Unit value in value
                    // position. Its physical storage size does not erase it.
                    Some(vec![Value::Unit])
                } else {
                    Some(result.clone())
                }
            },
            Op::ConstructStruct => {
                let Node::Expression(_) = node else { return None; };
                let SemanticType::Struct { module, name } = &op.ty else { return None; };
                let owner = SemanticNominalId { module: module.clone(), name: name.clone(), kind: SemanticNominalKind::Struct };
                for operand in operands.iter().filter(|operand| matches!(operand.role, Role::AggregateFieldAllocator(_))) {
                    let Role::AggregateFieldAllocator(position) = operand.role else { unreachable!(); };
                    let value = child(Role::AggregateField(position))?;
                    let Node::Expression(field) = value else { return None; };
                    let generation = one(&state.values, value).and_then(array_generation)?;
                    if state.qualified_array_commits.get(&field) != Some(generation) { return None; }
                }
                let mut fields = BTreeMap::new();
                let mut projected_bits = false;
                for operand in operands.iter().filter(|operand| matches!(operand.role, Role::AggregateField(_))) {
                    let Node::Expression(field_ordinal) = operand.child else { return None; };
                    let SemanticLookup::Found(SemanticProjection::Field { owner: destination, name, bits, .. }) =
                        self.literal_field(root, field_ordinal) else { return None; };
                    projected_bits |= bits.is_some();
                    if destination != owner || fields.insert(name, one(&state.values, operand.child)?.clone()).is_some() {
                        return None;
                    }
                }
                let packed = if projected_bits || fields.is_empty() {
                    let SemanticLookup::Found(SemanticDefinition::Struct { fields: declared, bit_backing, .. }) =
                        self.nominal_definition(&owner) else { return None; };
                    packed_domains(&declared, bit_backing.is_some())?
                } else { None };
                if let Some(domains) = &packed {
                    for (name, domain) in domains.iter() {
                        if path.fact(&domain.guard(fields.get(name)?)?) != ConditionFact::AlwaysTrue { return None; }
                    }
                }
                Some(vec![Value::Record(SymbolicRecord { owner, fields: Arc::new(fields), packed, observed_padding: None })])
            }
            Op::ProjectField | Op::FieldPlace => {
                let (Node::Expression(ordinal) | Node::Place(ordinal)) = node else { return None; };
                let SemanticLookup::Found(SemanticProjection::Field { owner, name, bits, raw_receiver }) =
                    self.value_projection(root, ordinal) else { return None; };
                if op.operation == Op::FieldPlace {
                    let Value::Place(place) = one(&state.values, child(Role::PlaceBase)?)? else { return None; };
                    let selected = match place {
                        SymbolicPlace::Raw { allocation, offset } if bits.is_none() => SymbolicPlace::Raw {
                            allocation: allocation.clone(), offset: offset.translated(self.raw_field_offset(root, &owner, &name)?),
                        },
                        _ if !raw_receiver =>
                            SymbolicPlace::Field { source: Box::new(place.clone()), owner, name },
                        _ => return None,
                    };
                    Some(vec![Value::Place(selected)])
                } else {
                    if raw_receiver || operands.iter().any(|operand| matches!(operand.role, Role::ValueFieldIndex(_))) {
                        return None;
                    }
                    let Value::Record(record) = one(&state.values, child(Role::ValueFieldReceiver)?)? else { return None; };
                    Some(vec![record.field(&owner, &name)?.clone()])
                }
            }
            Op::ConstructArray => {
                let length = match &op.ty {
                    SemanticType::Array { length, .. } => *length,
                    SemanticType::RuntimeArray { element } => {
                        let Node::Expression(value) = node else { return None; };
                        let RawArrayPayload::Literal { ty: SemanticType::Array { element: expected, length }, .. } =
                            &state.qualified_array_backings.get(&value)?.payload else { return None; };
                        if element != expected { return None; }
                        *length
                    }
                    _ => return None,
                };
                let mut elements = operands.iter().filter_map(|operand| match operand.role {
                    Role::AggregateElement(position) => Some((position, operand.child)), _ => None,
                }).collect::<Vec<_>>();
                elements.sort_unstable_by_key(|(slot, _)| *slot);
                if u64::try_from(elements.len()).ok()? != length { return None; }
                let elements = elements.into_iter().map(|(_, node)| one(&state.values, node).cloned())
                    .collect::<Option<Vec<_>>>()?;
                Some(vec![Value::Array(InitializedArray::from_values(elements))])
            }

            // Surface arithmetic must use the selected stdlib overload.
            _ => None,
        }
    }
}

/// Install into the exact backing the allocator returned. Both a binding
/// and a qualified aggregate field must preserve that array identity,
/// typed byte range, release callback and sparse generation history.
fn initialize_raw_array(
    backing: RawArrayInitialization, initialized: &Value, path: &PathCondition,
    memory: &mut Memory<Value>, ids: &mut EvaluationIds,
) -> Option<Value> {
    let RawArrayInitialization { view, payload } = backing;
    let Value::RawAllocation(data) = initialized_cell(&view.allocation, memory)? else { return None; };
    let updated = match (payload, initialized) {
        (RawArrayPayload::Literal { ty, layout } | RawArrayPayload::Widen { ty, layout }, Value::Array(_)) => {
            let (mut accepted, outside) = data.written(path, &view.address, &ty, &layout, initialized)?;
            if !outside.is_empty() || accepted.len() != 1 { return None; }
            accepted.pop()?.1
        }
        (RawArrayPayload::Generated | RawArrayPayload::Widen { .. }, Value::SparseArray(array)) => {
            if array.cells.element != view.element || !array.extent.condition(path, &view.extent, Relation::Eq)
                .is_some_and(|same| path.fact(&same) == ConditionFact::AlwaysTrue) { return None; }
            data.written_generated(path, &view.address, &view.layout, array)?
        }
        _ => return None,
    };
    memory.write(ids, &view.allocation, Value::RawAllocation(updated))
        .then(|| Value::ReboundArray(Arc::new(view)))
}

/// Inspect only operands at this exact prepared guard arrival, without
/// re-evaluating any pointer or logical array coordinate.
fn checked_access_arguments(
    site: super::super::SemanticCheckedAccessSite, occurrence: usize, frame: &Frame, path: &PathCondition,
    memory: &Memory<Value>, initial: &InitialArrays,
) -> Option<Vec<Value>> {
    use super::super::SemanticCheckedAccessSite as Access;
    match site {
        Access::NonNull { pointer } | Access::ArrayLengthNonNull { pointer } | Access::MatchNonNull { pointer } | Access::AllocatorNonNull { pointer, .. } => match one(&frame.values, pointer)? {
            observed @ (Value::Null | Value::Place(_) | Value::OpaqueCheckedReference(_)) =>
                Some(vec![observed.clone()]),
            _ => None,
        },
        Access::FixedAuthoredExtent { index, length, .. } | Access::FixedValueFieldExtent { index, length, .. } =>
            Some(vec![one(&frame.values, index)?.clone(), Value::Integer(Term::constant(length))]),
        Access::RuntimeExtent { .. } => {
            let Value::Place(SymbolicPlace::Index { source, index }) = one(&frame.values, Node::Place(occurrence))?
                else { return None; };
            let extent = match observed_aggregate_ancestor(source, path, memory, initial)? {
                Value::Array(array) => Value::Integer(array.length()),
                Value::SparseArray(array) => array.extent.value(),
                Value::ReboundArray(array) => array.extent.value(),
                _ => return None,
            };
            Some(vec![index.value(), extent])
        }
    }
}

fn selected_if_role(path: &PathCondition, condition: &Condition) -> Option<Role> {
    match path.fact(condition) {
        ConditionFact::AlwaysTrue => Some(Role::ThenBranch),
        ConditionFact::AlwaysFalse => Some(Role::ElseBranch),
        ConditionFact::BothPossible => None,
    }
}

fn selected_match_arm(frame: &Frame, scrutinee: Node) -> Option<Node> {
    let Node::Expression(ordinal) = scrutinee else { return None; };
    let value = match_view(frame, ordinal)?;
    let edges = frame.graph.successors(Point::Leave(scrutinee));
    let selected = edges.iter().find(|edge| takes_match_arm(value, edge.guard, edges))?;
    let Point::Enter(arm) = selected.to else { return None; };
    Some(arm)
}

fn match_view(frame: &Frame, ordinal: usize) -> Option<&SymbolicEnum> {
    match one(&frame.values, Node::Expression(ordinal))? {
        Value::Enumeration(value) => Some(value),
        Value::Place(_) => frame.match_views.get(&ordinal),
        _ => None,
    }
}

fn takes_match_arm(value: &SymbolicEnum, guard: Guard, siblings: &[SemanticFlowEdge]) -> bool {
    match guard {
        Guard::Match { tag: Some(tag), .. } => value.tag == tag,
        Guard::Match { scrutinee, tag: None, .. } => !siblings.iter().any(|edge| matches!(
            edge.guard, Guard::Match { scrutinee: peer, tag: Some(tag), .. } if peer == scrutinee && value.tag == tag
        )),
        _ => false,
    }
}

pub(super) fn arbitrary_scalars(
    types: &[SemanticType], entry: &PathCondition, ids: &mut EvaluationIds,
) -> Option<(PathCondition, Vec<Value>)> {
    let mut path = entry.clone();
    let mut values = Vec::with_capacity(types.len());
    for ty in types {
        let (next, value) = fresh_typed(ty, &path, ids)?;
        path = next;
        values.push(value);
    }
    Some((path, values))
}

/// Arbitrary values for a complete supported scalar domain. The freshness is
/// an input to analysis, not a substitute for an unresolved operation.
pub(super) fn fresh_typed(ty: &SemanticType, path: &PathCondition, ids: &mut EvaluationIds)
    -> Option<(PathCondition, Value)>
{
    match ty {
        SemanticType::Primitive(primitive) => bind_scalar(*primitive, path, || ids.next()),
        SemanticType::RawPointer(_) => Some((path.clone(), Value::OpaqueRawPointer(ids.next()))),
        SemanticType::TypeParameter(parameter) => Some((path.clone(), Value::Parametric {
            parameter: *parameter, origin: ids.next(),
        })),
        _ => None,
    }
}

pub(super) fn bind_scalar(
    primitive: SemanticPrimitive, path: &PathCondition, symbol: impl FnOnce() -> GeneratedSymbol,
) -> Option<(PathCondition, Value)> {
    if let Some(order) = FiniteOrder::for_primitive(primitive) { return order.bind(path, symbol()); }
    match primitive {
        SemanticPrimitive::Bool => Some((path.clone(), Value::Bool(Condition::Generated(symbol())))),
        SemanticPrimitive::Unit => Some((path.clone(), Value::Unit)),
        _ => {
            let ty = IntegerType::from_primitive(primitive)?;
            let value = Term::generated(symbol());
            let path = path.constrain_integer(&value, ty.low().clone(), ty.high().clone())?;
            Some((path, Value::Integer(value)))
        }
    }
}

fn has_owned_backing(arguments: &[Value], memory: &Memory<Value>) -> bool {
    matches!(arguments, [Value::Place(place)] if match observe_place(place, memory) {
        Some(Value::ReboundArray(array)) => array.release.is_some(),
        Some(Value::BackedStorage(object)) => object.release.is_some(),
        _ => false,
    })
}

fn owned_backing_release(
    arguments: &[Value], memory: &Memory<Value>,
) -> Option<(SelectedCallee, SymbolicPlace, ReleasedDescriptor)> {
    let [Value::Place(place)] = arguments else { return None; };
    match (place, observe_place(place, memory)?) {
        (SymbolicPlace::ArrayView { source, .. }, Value::ReboundArray(array)) => {
            let release = array.release.as_ref()?.clone();
            if !matches!(initialized_cell(&array.allocation, memory), Some(Value::RawAllocation(_))) { return None; }
            let raw = SymbolicPlace::Raw { allocation: array.allocation.clone(), offset: array.address.clone() };
            let generation = array.generation.clone();
            let descriptor = match source.as_ref() {
                SymbolicPlace::Cell(cell) => ReleasedDescriptor::Array { cell: cell.clone(), generation },
                SymbolicPlace::Field { .. } | SymbolicPlace::Payload { .. } =>
                    ReleasedDescriptor::Subplace { generation },
                _ => return None,
            };
            Some((release, raw, descriptor))
        }
        (SymbolicPlace::Cell(cell), Value::BackedStorage(object)) => {
            if !matches!(initialized_cell(&object.allocation, memory), Some(Value::RawAllocation(_))) { return None; }
            Some((object.release.as_ref()?.clone(), object.raw(),
                ReleasedDescriptor::Object { cell: cell.clone(), binding: Arc::clone(object) }))
        }
        (SymbolicPlace::ArrayView { source, .. }, Value::BackedStorage(object)) => {
            let SymbolicPlace::Cell(cell) = source.as_ref() else { return None; };
            if !matches!(initialized_cell(&object.allocation, memory), Some(Value::RawAllocation(_))) { return None; }
            Some((object.release.as_ref()?.clone(), object.raw(),
                ReleasedDescriptor::Object { cell: cell.clone(), binding: Arc::clone(object) }))
        }
        _ => None,
    }
}

fn mechanical_core(
    operation: CoreOperationId, ty: &SemanticType, input_types: &[SemanticType], path: &PathCondition, arguments: &[Value],
    memory: &Memory<Value>,
) -> Option<Vec<(PathCondition, Value)>> {
    if operation == CoreOperationId::GlobalRegion && arguments.is_empty()
        && ty == &SemanticType::Primitive(SemanticPrimitive::StorageRegion) {
        return Some(vec![(path.clone(), Value::GlobalRegion)]);
    }
    if operation == CoreOperationId::PointerCast {
        let [address @ (Value::Place(_) | Value::Null | Value::OpaqueRawPointer(_))] = arguments else { return None; };
        if matches!(address, Value::OpaqueRawPointer(_)) && !matches!(ty, SemanticType::RawPointer(_)) {
            return path.same_observed_value(address, &Value::Null)
                .then(|| vec![(path.clone(), Value::Null)]);
        }
        let selected = match address {
            Value::Place(place) if matches!(ty, SemanticType::RawPointer(_)) && contains_array_view(place) =>
                Value::Place(rebound_raw_address(place, memory, path)?),
            value => value.clone(),
        };
        return Some(vec![(path.clone(), selected)]);
    }
    if let ([input], [argument]) = (input_types, arguments) {
        if operation == CoreOperationId::Bitcast {
            return super::machine_scalar::bitcast_partition(path, input, ty, argument);
        }
        if let Some(value) = super::machine_scalar::transfer(operation, path, ty, argument) {
            return Some(vec![(path.clone(), value)]);
        }
    }
    let SemanticType::Primitive(primitive) = ty else { return None; };
    let ty = IntegerType::from_primitive(*primitive)?;
    let operator = match operation {
        CoreOperationId::AddWrapping => PureOp::AddWrapping(ty),
        CoreOperationId::SubWrapping => PureOp::SubWrapping(ty),
        CoreOperationId::MulWrapping => PureOp::MulWrapping(ty),
        CoreOperationId::DivTrunc => PureOp::DivTrunc(ty),
        CoreOperationId::Rem => PureOp::Remainder(ty),
        CoreOperationId::IntTrunc => PureOp::IntTrunc(ty),
        CoreOperationId::IntExtend => PureOp::IntExtend(ty),
        _ => return None,
    };
    let partition = operator.transfer(path, arguments)?;
    partition.arithmetic_violation.is_empty().then_some(partition.values)
}

fn partition_null_pointer_cast(
    operation: CoreOperationId, destination: &SemanticType, path: &PathCondition, arguments: &[Value],
) -> Option<(Vec<(PathCondition, Value)>, Vec<PathCondition>)> {
    if operation != CoreOperationId::PointerCast { return None; }
    let [pointer] = arguments else { return None; };
    if !matches!((pointer, destination), (Value::OpaqueRawPointer(_), SemanticType::CheckedReference { .. })) {
        return None;
    }
    // Preserve the real null representation across the typed cast.
    // A nonnull raw ABI value alone supplies no checked referent.
    let is_null = path.observed_equality_condition(pointer, &Value::Null)?;
    Some((path.refine(&is_null, true).into_iter().map(|row| (row, Value::Null)).collect(),
        path.refine(&is_null, false)))
}

/// Preserve defined subpartitions of one reached mechanical division
/// rather than losing them with an undefined part of its input domain.
/// A zero/overflow row has no fabricated result, ordinary termination,
/// or authored diagnostic; it remains unresolved at the same point.
fn partition_defined_division(
    operation: CoreOperationId, ty: &SemanticType, inputs: &[SemanticType], path: &PathCondition,
    args: &[Value], memory: &Memory<Value>,
) -> Option<(Vec<(PathCondition, Value)>, Vec<PathCondition>)> {
    if !matches!(operation, CoreOperationId::DivTrunc | CoreOperationId::Rem) { return None; }
    let (SemanticType::Primitive(primitive), [left, right]) = (ty, args) else { return None; };
    let integer = IntegerType::from_primitive(*primitive)?;
    let term = |value: num_bigint::BigInt| Value::Integer(Term::constant(value));
    let equals = |left: &Value, right: &Value| super::pure::integer_comparison(path, left, right, Relation::Eq);
    let zero = equals(right, &term(num_bigint::BigInt::ZERO))?;
    let overflow = if integer.low() < &num_bigint::BigInt::ZERO {
        let minus_one = equals(right, &term((-1_i8).into()))?;
        if path.fact(&minus_one) == ConditionFact::AlwaysFalse { Condition::Constant(false) }
        else {
            let minimum = equals(left, &term(integer.low().clone()))?;
            Condition::And(Box::new(minus_one), Box::new(minimum))
        }
    } else { Condition::Constant(false) };
    let undefined = Condition::Or(Box::new(zero), Box::new(overflow));
    let mut unresolved = path.refine(&undefined, true);
    if unresolved.is_empty() { return None; }
    let mut outcomes = Vec::new();
    for permitted in path.refine(&undefined, false) {
        if let Some(returns) = mechanical_core(operation, ty, inputs, &permitted, args, memory) {
            outcomes.extend(returns);
        } else {
            unresolved.push(permitted);
        }
    }
    Some((outcomes, unresolved))
}

/// These mechanical operators may return several exact arriving states.
/// Ordinary authored integer modes are selected by Prepare before here.
fn partitioned_binary_operator(operation: &ObservedOperation, frame: &Frame, proof_coordinate: bool) -> Option<PureOp> {
    if operation.constant.is_some() { return None; }
    let Op::Binary(operator) = operation.operation else { return None; };
    if operator == Bin::BitXor && !proof_coordinate { return None; }
    if !matches!(operator, Bin::BitXor | Bin::ShiftLeft | Bin::ShiftRight | Bin::Add | Bin::Subtract
        | Bin::Multiply | Bin::Divide | Bin::Remainder) { return None; }
    let SemanticType::Primitive(primitive) = operation.ty.substitute_arguments(
        frame.instance.as_ref().map_or(&[], ActivationTarget::type_arguments))? else { return None; };
    match operator {
        Bin::BitXor | Bin::ShiftLeft | Bin::ShiftRight =>
            Some(PureOp::Bitwise(operator, IntegerType::from_primitive(primitive)?)),
        _ if matches!(primitive, SemanticPrimitive::F32 | SemanticPrimitive::F64) => Some(PureOp::FloatBinary(operator)),
        _ => None,
    }
}

fn backed_place_geometry(
    evaluator: &mut PreparedExecution<'_>, root: &Root, place: &SymbolicPlace,
    path: &PathCondition, memory: &Memory<Value>,
) -> Option<(Arc<BackedStorage>, SemanticType, super::super::ScalarLayout, super::RawByteAddress)> {
    let mut projections = Vec::new();
    let mut current = place;
    while let SymbolicPlace::Field { source, .. } | SymbolicPlace::Index { source, .. } = current {
        projections.push(current);
        current = source;
    }
    let Some(Value::BackedStorage(object)) = observe_place(current, memory) else { return None; };
    let (mut ty, mut layout, mut address) =
        (object.ty.clone(), object.layout.clone(), object.address.clone());
    let Some(Value::RawAllocation(raw)) = initialized_cell(&object.allocation, memory) else { return None; };
    let target = raw.target_layout();
    for projection in projections.into_iter().rev() {
        match projection {
            SymbolicPlace::Field { owner, name, .. } => {
                let SemanticType::Struct { module, name: struct_name } = &ty else { return None; };
                if &owner.module != module || &owner.name != struct_name { return None; }
                let geometry = super::raw::prepared_record_geometry(evaluator, target, owner)?;
                let (field, offset, field_layout) = geometry.into_iter().find(|(field, _, _)| &field.name == name)?;
                ty = field.ty;
                layout = field_layout;
                address = address.translated(offset);
            }
            SymbolicPlace::Index { index, .. } => {
                let SemanticType::Array { element, length } = ty else { return None; };
                let inside = index.within(path, &Term::constant(length))?;
                if path.fact(&inside) != ConditionFact::AlwaysTrue { return None; }
                let SemanticLookup::Found(element_layout) = evaluator.type_layout(root, &element)
                    else { return None; };
                address = address.index(path, &index.value(), element_layout.size)?;
                ty = *element;
                layout = element_layout;
            }
            _ => return None,
        }
    }
    Some((Arc::clone(object), ty, layout, address))
}

/// Reconstruct an already-observed ancestor of an aggregate write.
/// No initial cell/input is minted, and no place producer is rerun.
fn observed_aggregate_ancestor(place: &SymbolicPlace, path: &PathCondition, memory: &Memory<Value>, initial: &InitialArrays) -> Option<Value> {
    if let Some(value) = observe_place(place, memory) { return Some(value.clone()); }
    let value = match place {
        SymbolicPlace::Index { source, index } => {
            match observed_aggregate_ancestor(source, path, memory, initial)? {
                Value::Array(array) => {
                    let mut selected = array.project_index(path, index);
                    if !selected.outside.is_empty() || !selected.unresolved.is_empty() || selected.values.len() != 1 {
                        return None;
                    }
                    let (covered, value) = selected.values.pop()?;
                    covered.covers(path).then_some(value)
                }
                Value::SparseArray(array) => {
                    let inside = index.within_extent(path, &array.extent)?;
                    if path.fact(&inside) != ConditionFact::AlwaysTrue { return None; }
                    let mut cells = array.cells.read_index(path, index);
                    if cells.len() != 1 { return None; }
                    let (covered, content) = cells.pop()?;
                    if !covered.covers(path) { return None; }
                    match content {
                        CellContent::Known(value) => Some(value),
                        CellContent::Unwritten { instance, element, index } =>
                            initial.get(&instance)?.known_index(path, &instance, &element, &index),
                        CellContent::Unresolved => None,
                    }
                }
                _ => None,
            }
        }
        SymbolicPlace::Field { source, owner, name } => {
            let Value::Record(record) = observed_aggregate_ancestor(source, path, memory, initial)? else { return None; };
            record.field(owner, name).cloned()
        }
        SymbolicPlace::Payload { source, owner, tag, position } => {
            let Value::Enumeration(value) = observed_aggregate_ancestor(source, path, memory, initial)? else { return None; };
            if &value.owner != owner || value.tag != *tag { return None; }
            value.payload.get(*position).cloned()
        }
        SymbolicPlace::ArrayView { source, generation } => {
            let view = observed_aggregate_ancestor(source, path, memory, initial)?;
            (projected_storage_generation(&view) == Some(generation)).then_some(view)
        }
        _ => None,
    }?;
    observed_region_available(&value, memory).then_some(value)
}

fn update_place(
    evaluator: &mut PreparedExecution<'_>, place: SymbolicPlace, value: Value,
    frame: &mut Frame, modules: &mut ModuleCells,
    memory: &mut Memory<Value>, initial: &InitialArrays, path: &PathCondition, ids: &mut EvaluationIds,
) -> bool {
    if let Some((object, ty, layout, offset)) = backed_place_geometry(evaluator, frame.graph.root(), &place, path, memory) {
        let Some(Value::RawAllocation(data)) = initialized_cell(&object.allocation, memory) else { return false; };
        let Some((mut rows, outside)) = data.written(path, &offset, &ty, &layout, &value)
            else { return false; };
        if !outside.is_empty() || rows.len() != 1 { return false; }
        let (_, updated) = rows.pop().expect("one exact backing row");
        return memory.write(ids, &object.allocation, Value::RawAllocation(updated));
    }
    if let SymbolicPlace::ArrayView { source, .. } = &place {
        if observed_aggregate_ancestor(&place, path, memory, initial).is_none() { return false; }
        return update_place(evaluator, source.as_ref().clone(), value, frame, modules, memory, initial, path, ids);
    }
    if let SymbolicPlace::Payload { source, owner, tag, position } = &place {
        let Some(Value::Enumeration(previous)) = observed_aggregate_ancestor(source, path, memory, initial) else { return false; };
        if &previous.owner != owner || previous.tag != *tag { return false; }
        let mut modified = previous;
        let Some(slot) = Arc::make_mut(&mut modified.payload).get_mut(*position) else { return false; };
        *slot = value;
        return update_place(evaluator, source.as_ref().clone(), Value::Enumeration(modified), frame, modules, memory, initial, path, ids);
    }
    if let SymbolicPlace::Field { source, owner, name } = &place {
        let Some(Value::Record(before)) = observed_aggregate_ancestor(source, path, memory, initial) else { return false; };
        let Some(updated) = before.replace(owner, name, value, path) else { return false; };
        return update_place(evaluator, source.as_ref().clone(), Value::Record(updated), frame, modules, memory, initial, path, ids);
    }
    if let SymbolicPlace::Index { source, index } = &place {
        let Some(before) = observed_aggregate_ancestor(source, path, memory, initial) else { return false; };
        let updated = match before {
            Value::Array(array) => {
                let Some(inside) = index.within(path, &array.length()) else { return false; };
                if path.fact(&inside) != ConditionFact::AlwaysTrue { return false; }
                Value::Array(array.written(index.clone(), value))
            }
            Value::SparseArray(array) => {
                let Some(inside) = index.within_extent(path, &array.extent) else { return false; };
                if path.fact(&inside) != ConditionFact::AlwaysTrue { return false; }
                Value::SparseArray(SparseArray {
                    extent: array.extent.clone(), cells: array.cells.written(index.clone(), value),
                })
            }
            Value::ReboundArray(array) => {
                let Some(inside) = index.within_extent(path, &array.extent) else { return false; };
                if path.fact(&inside) != ConditionFact::AlwaysTrue { return false; }
                let Some(Value::RawAllocation(data)) = initialized_cell(&array.allocation, memory) else { return false; };
                let Some(offset) = array.address.index(path, &index.value(), array.layout.size)
                    else { return false; };
                let Some((mut exact, open)) = data.written(path, &offset, &array.element, &array.layout, &value)
                    else { return false; };
                if !open.is_empty() || exact.len() != 1 { return false; }
                let cell = array.allocation.clone();
                let (_, data) = exact.pop().expect("one exact write");
                return memory.write(ids, &cell, Value::RawAllocation(data));
            }
            _ => return false,
        };
        return update_place(evaluator, source.as_ref().clone(), updated, frame, modules, memory, initial, path, ids);
    }
    let cell = match place {
        SymbolicPlace::Cell(cell) => cell,
        SymbolicPlace::Unbound(SemanticStorageFact::Local(local)) =>
            Arc::make_mut(&mut frame.locals).entry(local).or_insert_with(|| memory.reserve(ids)).clone(),
        SymbolicPlace::Unbound(SemanticStorageFact::Module(symbol)) => {
            if let Some(cell) = modules.get(&symbol) { cell.clone() } else {
                let cell = memory.reserve(ids);
                Arc::make_mut(modules).insert(symbol, cell.clone());
                cell
            }
        },
        SymbolicPlace::Unbound(_) | SymbolicPlace::Field { .. } | SymbolicPlace::Index { .. }
        | SymbolicPlace::Payload { .. } | SymbolicPlace::Raw { .. } | SymbolicPlace::ArrayView { .. }
        | SymbolicPlace::StaticUtf8 { .. } => return false,
    };
    if memory.observe(&cell).is_some_and(|row| matches!(
        row.state, CellState::Initialized(Value::InvalidatedArray(_))))
    {
        return false;
    }
    memory.write(ids, &cell, value)
}

fn concrete_root_parameters(root: &Root, instance: Option<&SemanticInstanceId>) -> Option<Vec<SemanticType>> {
    match (root, instance) {
        (Root::Callable(template), concrete) => {
            let arguments = match concrete {
                Some(concrete) if &concrete.template == template
                    && template.instance(concrete.type_arguments.clone()).as_ref() == Some(concrete) =>
                    concrete.type_arguments.as_slice(),
                None if template.generic_arity == 0 => &[],
                _ => return None,
            };
            let SemanticType::Callable { parameters, .. } = template.signature.substitute_arguments(arguments)?
                else { return None; };
            Some(parameters)
        }
        (Root::ModuleInitialization(_), None) => Some(vec![]),
        _ => None,
    }
}

fn observe_runtime_indices(
    frame: &mut Frame, path: &PathCondition, point: Point, request: &IndexRequest,
    observations: &mut Option<RuntimeIndexRelation>,
) {
    for (operand, frozen) in request.operands.iter().zip(&mut frame.frozen_indices) {
        let IndexOperand::Capture(capture, node) = operand else { continue; };
        if *capture != point { continue; }
        frozen.record(one(&frame.values, *node));
    }
    if request.at != point { return; }
    use RuntimeIndexRelation::*;
    let observed = request.operands.iter().zip(&frame.frozen_indices).map(|(operand, frozen)| match operand {
        IndexOperand::Literal(term) => Some(Value::Integer(term.clone())),
        IndexOperand::Capture(_, _) => frozen.value().cloned(),
    }).collect::<Option<Vec<_>>>().and_then(|operands| PureOp::CompareIntegers(Relation::Eq).transfer(path, &operands))
        .and_then(|partition| match partition.values.as_slice() {
            [(observed, Value::Bool(condition))] => Some(match observed.fact(condition) {
                ConditionFact::AlwaysTrue => Same, ConditionFact::AlwaysFalse => Distinct,
                ConditionFact::BothPossible => Unknown,
            }),
            _ => None,
        }).unwrap_or(Unknown);
    *observations = Some(match *observations {
        None => observed,
        Some(before) if before == observed => observed,
        Some(_) => Unknown,
    });
}

fn observe_record_version(cell: &CellId, memory: &Memory<Value>) -> Option<ObservedRecordVersion> {
    let row = memory.observe(cell)?;
    let backing_version = match row.state {
        CellState::Initialized(Value::Record(_)) => None,
        CellState::Initialized(Value::BackedStorage(record))
            if record.region.as_ref().is_none_or(|region| memory.region_view_is_available(region)) =>
        {
            let backing = memory.observe(&record.allocation)?;
            if !matches!(backing.state, CellState::Initialized(Value::RawAllocation(_))) { return None; }
            Some((record.allocation.clone(), backing.version.clone()))
        }
        _ => return None,
    };
    Some(ObservedRecordVersion { cell: cell.clone(), version: row.version.clone(), backing_version })
}

fn materialized_storage_cell<'a>(storage: &SemanticStorageFact, frame: &'a Frame,
    modules: &'a ModuleCells,
) -> Option<&'a CellId> {
    match storage {
        SemanticStorageFact::Local(slot) => frame.locals.get(slot),
        SemanticStorageFact::Module(symbol) => modules.get(symbol),
        SemanticStorageFact::Capture { slot } => {
            let CaptureSource::Cell { cell, deferred: None } = &frame.captures.get(*slot)?.source else { return None; };
            Some(cell)
        }
        _ => None,
    }
}

fn stored_value<'a>(
    storage: &SemanticStorageFact, frame: &'a Frame,
    modules: &ModuleCells, memory: &'a Memory<Value>,
) -> Option<&'a Value> {
    match storage {
        SemanticStorageFact::Local(slot) => match frame.locals.get(slot) {
            Some(cell) => initialized_cell(cell, memory),
            None => {
                let SemanticLocalSlot::Parameter { position } = slot else { return None; };
                frame.arguments.get(*position)?.ready()
            }
        },
        SemanticStorageFact::Module(symbol) => initialized_cell(modules.get(symbol)?, memory),
        SemanticStorageFact::Capture { slot } => frame.captures.get(*slot)?.known(memory),
        _ => None,
    }
}

fn callable_value(value: &Value, signature: &SemanticType) -> Option<SelectedCallee> {
    match value {
        Value::Callable(instance) if &instance.template.signature.substitute_arguments(&instance.type_arguments)? == signature =>
            Some(SelectedCallee::Nominal(instance.clone())),
        Value::Closure(closure) if &closure.signature == signature => Some(SelectedCallee::Lexical(Arc::clone(closure))),
        _ => None,
    }
}

fn invalidated_descriptor<'a>(place: &SymbolicPlace, memory: &'a Memory<Value>) -> Option<&'a InvalidatedArray> {
    match place {
        SymbolicPlace::Cell(cell) => match memory.observe(cell)?.state {
            CellState::Initialized(Value::InvalidatedArray(value)) => Some(value),
            _ => None,
        },
        SymbolicPlace::Field { .. } | SymbolicPlace::Payload { .. } => {
            let Value::InvalidatedArray(value) = observe_place_value(place, memory)? else { return None; };
            Some(value)
        }
        _ => None,
    }
}

fn observed_region_available(value: &Value, memory: &Memory<Value>) -> bool {
    let (generation, lifetime) = match value {
        Value::ReboundArray(array) => (&array.generation, array.region.as_ref()),
        Value::BackedStorage(object) => (&object.generation, object.region.as_ref()),
        Value::SparseArray(array) => (&array.cells.instance, None),
        Value::InvalidatedArray(_) => return false,
        _ => return true,
    };
    memory.allocation_view_is_available(generation)
        && lifetime.is_none_or(|region| memory.region_view_is_available(region))
}

fn initialized_cell<'m>(cell: &CellId, memory: &'m Memory<Value>) -> Option<&'m Value> {
    match memory.observe(cell)?.state {
        CellState::Initialized(Value::NoAllocation | Value::InvalidatedArray(_)) => None,
        CellState::Initialized(value) if observed_region_available(value, memory) => Some(value),
        _ => None,
    }
}

fn freeze_array_place(place: &SymbolicPlace, memory: &Memory<Value>, retain_record_backing: bool) -> SymbolicPlace {
    let selected = match place {
        SymbolicPlace::ArrayView { .. } => return place.clone(),
        SymbolicPlace::Index { source, index } => SymbolicPlace::Index {
            source: Box::new(freeze_array_place(source, memory, retain_record_backing)), index: index.clone(),
        },
        SymbolicPlace::Field { source, owner, name } => SymbolicPlace::Field {
            source: Box::new(freeze_array_place(source, memory, retain_record_backing)), owner: owner.clone(), name: name.clone(),
        },
        SymbolicPlace::Payload { source, owner, tag, position } => SymbolicPlace::Payload {
            source: Box::new(freeze_array_place(source, memory, retain_record_backing)), owner: owner.clone(), tag: *tag, position: *position,
        },
        other => other.clone(),
    };
    let generation = observe_place(&selected, memory).and_then(|value| {
        if retain_record_backing { projected_storage_generation(value) } else { array_generation(value) }
    });
    match generation {
        Some(generation) => SymbolicPlace::ArrayView { source: Box::new(selected), generation: generation.clone() },
        None => selected,
    }
}

fn includes_indexed_projection(mut place: &SymbolicPlace) -> bool {
    loop {
        place = match place {
            SymbolicPlace::Index { .. } => return true,
            SymbolicPlace::Field { source, .. } | SymbolicPlace::Payload { source, .. }
            | SymbolicPlace::ArrayView { source, .. } => source,
            _ => return false,
        };
    }
}

fn contains_array_view(place: &SymbolicPlace) -> bool {
    let mut current = place;
    loop {
        current = match current {
            SymbolicPlace::ArrayView { .. } => return true,
            SymbolicPlace::Field { source, .. } | SymbolicPlace::Payload { source, .. }
            | SymbolicPlace::Index { source, .. } => source.as_ref(),
            _ => return false,
        };
    }
}

fn rebound_storage<'a>(
    place: &'a SymbolicPlace, memory: &'a Memory<Value>,
) -> Option<(&'a ReboundArray, Option<&'a ArrayIndex>)> {
    let (storage, index) = match place {
        SymbolicPlace::Index { source, index } => (source.as_ref(), Some(index)),
        _ => (place, None),
    };
    let Value::ReboundArray(array) = observe_place(storage, memory)? else { return None; };
    Some((array, index))
}

fn rebound_raw_address(place: &SymbolicPlace, memory: &Memory<Value>, path: &PathCondition) -> Option<SymbolicPlace> {
    let (array, index) = rebound_storage(place, memory)?;
    let offset = if let Some(index) = index {
        if path.fact(&index.within_extent(path, &array.extent)?) != ConditionFact::AlwaysTrue {
            return None;
        }
        array.address.index(path, &index.value(), array.layout.size)?
    } else { array.address.clone() };
    Some(SymbolicPlace::Raw { allocation: array.allocation.clone(), offset })
}

/// Apply the existing ordinary scalar boundary only where every raw argument
/// is proved null. Non-null pointers remain an effects question. Each row is
/// removed once, at its first unclassified operand, without enumerating the
/// product of pointer nullities or observing any argument a second time.
fn partition_scalar_boundary(
    path: &PathCondition, inputs: &[SemanticType], values: &[Value], outputs: &[SemanticType],
) -> (Vec<PathCondition>, Vec<PathCondition>) {
    let scalar = |ty: &SemanticType| matches!(ty, SemanticType::Primitive(p)
        if !matches!(p, SemanticPrimitive::ArtifactId | SemanticPrimitive::StorageRegion));
    let admitted_type = |ty: &SemanticType| scalar(ty) || matches!(ty, SemanticType::RawPointer(_));
    if !inputs.iter().chain(outputs).all(admitted_type) {
        return (Vec::new(), vec![path.clone()]);
    }
    let mut active = vec![path.clone()];
    let mut open = Vec::new();
    for (ty, value) in inputs.iter().zip(values) {
        if scalar(ty) { continue; }
        active = active.into_iter().flat_map(|row| {
            if let Some(is_null) = row.observed_equality_condition(value, &Value::Null) {
                open.extend(row.refine(&is_null, false));
                row.refine(&is_null, true)
            } else {
                open.push(row);
                Vec::new()
            }
        }).collect();
        if active.is_empty() { break; }
    }
    (active, open)
}

fn observed_pointer_operand(value: &Value, memory: &Memory<Value>) -> bool {
    fn live(place: &SymbolicPlace, memory: &Memory<Value>) -> bool {
        match place {
            SymbolicPlace::Cell(cell) | SymbolicPlace::Raw { allocation: cell, .. } => memory.observe(cell).is_some_and(|row|
                match row.state {
                    CellState::Released | CellState::Initialized(Value::InvalidatedArray(_)) => false,
                    CellState::Initialized(value) => observed_region_available(value, memory),
                    _ => true,
                }),
            SymbolicPlace::Field { source, .. } | SymbolicPlace::Payload { source, .. }
            | SymbolicPlace::Index { source, .. } => live(source, memory)
                && observe_place_value(place, memory).is_none_or(|value| observed_region_available(value, memory)),
            SymbolicPlace::ArrayView { .. } => observe_place(place, memory).is_some(),
            SymbolicPlace::StaticUtf8 { .. } => true,
            SymbolicPlace::Unbound(_) => false,
        }
    }
    // Opaque operands only enable the comparison, not address use.
    match value { Value::Null | Value::OpaqueRawPointer(_) | Value::OpaqueCheckedReference(_) => true,
        Value::Place(place) => live(place, memory), _ => false }
}

/// A typed index is not inherently a non-null address.  Check the actual
/// frozen array descriptor and both logical bounds without reading the
/// selected element or assuming the authored std helper's condition.
fn indexed_address_is_in_range(evaluator: &mut PreparedExecution<'_>, root: &Root,
    place: &SymbolicPlace, path: &PathCondition, memory: &Memory<Value>, initial: &InitialArrays,
) -> bool {
    if !includes_indexed_projection(place) { return false; }
    // A fixed field of an allocation-backed record has no separate array
    // snapshot to inspect. Use the exact nominal projection, check every
    // logical index, and require a live aligned lane in the same backing.
    if let Some((object, _, layout, address)) = backed_place_geometry(evaluator, root, place, path, memory) {
        let Some(Value::RawAllocation(raw)) = initialized_cell(&object.allocation, memory) else { return false; };
        return raw.span(path, &address, &layout)
            .is_some_and(|inside| path.fact(&inside) == ConditionFact::AlwaysTrue);
    }
    let (source, index) = match place {
        SymbolicPlace::Index { source, index } => (source, index),
        SymbolicPlace::Field { source, .. } | SymbolicPlace::Payload { source, .. }
        | SymbolicPlace::ArrayView { source, .. } =>
            return observed_aggregate_ancestor(place, path, memory, initial).is_some()
                && indexed_address_is_in_range(evaluator, root, source, path, memory, initial),
        _ => return false,
    };
    let extent = match observed_aggregate_ancestor(source, path, memory, initial) {
        Some(Value::Array(array)) => ArrayIndex::from(array.length()),
        Some(Value::SparseArray(array)) => array.extent.clone(),
        Some(Value::ReboundArray(array)) => {
            let Some(Value::RawAllocation(backing)) = initialized_cell(&array.allocation, memory) else { return false; };
            if !backing.backing_range_for_value(path, &array.address, &array.extent.value(), &array.layout)
                .is_some_and(|present| path.fact(&present) == ConditionFact::AlwaysTrue) { return false; }
            array.extent.clone()
        }
        _ => return false,
    };
    index.against_constant(path, &num_bigint::BigInt::ZERO, Relation::Ge)
        .is_some_and(|lower| path.fact(&lower) == ConditionFact::AlwaysTrue)
        && index.condition(path, &extent, Relation::Lt)
            .is_some_and(|upper| path.fact(&upper) == ConditionFact::AlwaysTrue)
}

fn observe_place<'a>(place: &SymbolicPlace, memory: &'a Memory<Value>) -> Option<&'a Value> {
    observe_place_value(place, memory).filter(|value| observed_region_available(value, memory))
}

fn observe_place_value<'a>(place: &SymbolicPlace, memory: &'a Memory<Value>) -> Option<&'a Value> {
    match place {
        SymbolicPlace::Cell(cell) => initialized_cell(cell, memory),
        SymbolicPlace::ArrayView { source, generation } => {
            let value = observe_place(source, memory)?;
            (projected_storage_generation(value) == Some(generation)).then_some(value)
        }
        SymbolicPlace::Field { source, owner, name } => {
            let Value::Record(record) = observe_place(source, memory)? else { return None; };
            record.field(owner, name)
        }
        SymbolicPlace::Payload { source, owner, tag, position } => {
            let Value::Enumeration(value) = observe_place(source, memory)? else { return None; };
            if &value.owner != owner || value.tag != *tag { return None; }
            value.payload.get(*position)
        }
        SymbolicPlace::Unbound(_) | SymbolicPlace::Index { .. } | SymbolicPlace::Raw { .. }
        | SymbolicPlace::StaticUtf8 { .. } => None,
    }
}

// Most paths only read these snapshot-local tables. Mutation is limited
// to actual module/cell installation or newly observed array cells.
type ModuleCells = Arc<HashMap<SemanticSymbolId, CellId>>;
type InitializedModules = Arc<BTreeSet<SemanticModuleId>>;
type InitialArrays = Arc<HashMap<ArrayInstance, InitialCells>>;

/// Pure reads use the same observation cache for immutable initial array
/// values across entry and return. Only the selected memory snapshot differs.
#[derive(Clone, Default)]
pub struct PlaceObservations {
    initial_arrays: InitialArrays,
    modules: ModuleCells,
    initialized: InitializedModules,
    evidence: Arc<BTreeSet<RefinementEvidence>>,
    operand_receipts: Arc<BTreeSet<OperandObservationId>>,
    layout_scope: Option<GeneratedSymbol>,
    report_memory: Option<Arc<FrozenReportMemory>>,
}

struct FrozenReportMemory {
    prepared: Arc<()>,
    memory: Memory<Value>,
}

/// All returned partitions are interpreted against the same ambient space.
/// Additional lazy reads introduce a declared domain only when they are
/// observed at a pre-existing stable location and use their exact typed ID.
fn observation_coverage_domain<'a>(
    path: &PathCondition, initial: &PlaceObservations, boundary: &super::InputBoundary,
    donors: impl IntoIterator<Item = &'a PlaceObservations>,
) -> Option<PathCondition> {
    let mut universe = path.clone();
    for donor in donors {
        for receipt in initial.independent_initial_read_additions(donor, boundary)? {
            if matches!(receipt.element, SemanticType::Primitive(_) | SemanticType::RawPointer(_)
                | SemanticType::CheckedReference { .. }) {
                // A sibling may already have allocated the same canonical
                // cell ID even though this state did not observe it yet.
                universe = receipt.restore_domain(&universe)?;
            }
        }
    }
    Some(universe)
}

pub struct PlaceObservation {
    pub values: Vec<(PathCondition, Value, PlaceObservations)>,
    pub outside: Vec<PathCondition>,
}

impl ReboundArray {
    pub(super) fn authored_backing<'a>(
        &'a self, observations: &'a PlaceObservations, element: &SemanticType,
        prepared: &super::super::PreparedScalarProject,
    ) -> Option<(&'a super::RawAllocation, &'a super::RawByteAddress, &'a super::super::ScalarLayout, &'a ArrayIndex)> {
        let report = observations.report_memory.as_ref()?;
        if &self.element != element || !Arc::ptr_eq(&report.prepared, prepared.live_snapshot_token()) { return None; }
        if !report.memory.allocation_view_is_available(&self.generation)
            || self.region.as_ref().is_some_and(|region| !report.memory.region_view_is_available(region)) { return None; }
        let Value::RawAllocation(allocation) = initialized_cell(&self.allocation, &report.memory)? else { return None; };
        Some((allocation, &self.address, &self.layout, &self.extent))
    }
}

impl PlaceObservations {
    pub(super) fn report_initial_reads(&self, instance: &ArrayInstance) -> impl Iterator<Item = super::InitialRead<'_>> {
        self.initial_arrays.get(instance).into_iter().flat_map(InitialCells::reads)
    }

    fn capture(state: &Arrival) -> Self {
        Self { initial_arrays: state.initial_arrays.clone(), modules: state.modules.clone(),
            initialized: state.initialized.clone(), evidence: Arc::clone(&state.evidence),
            operand_receipts: Arc::clone(&state.operand_receipts), layout_scope: state.layout_scope.clone(),
            report_memory: None }
    }

    fn capture_for_report(state: &Arrival, prepared: &super::super::PreparedScalarProject) -> Self {
        // Needed only by authored values which still designate actual
        // storage. It never becomes an ordinary/proof observation memo
        // or a durable fact/diagnostic payload.
        let report = FrozenReportMemory {
            prepared: Arc::clone(prepared.live_snapshot_token()),
            memory: state.memory.frozen_values(),
        };
        Self { report_memory: Some(Arc::new(report)), ..Self::capture(state) }
    }

    /// Keep the entry module bindings while sharing known initial cells
    /// from the matching feasible return path. These are observations of
    /// immutable initial data, not later program writes.
    pub fn merge_initial_observations(&self, donor: &Self) -> Option<Self> {
        let initial_arrays = merge_initial_arrays(&self.initial_arrays, &donor.initial_arrays)?;
        let mut evidence = Arc::clone(&self.evidence);
        merge_evidence(&mut evidence, &donor.evidence);
        Some(Self {
            initial_arrays, modules: self.modules.clone(), initialized: self.initialized.clone(), evidence,
            operand_receipts: Arc::clone(&self.operand_receipts), layout_scope: self.layout_scope.clone(),
            report_memory: None,
        })
    }

    /// Reads actually performed at an array and index predating the bound
    /// input. This is intentionally not a query that reads a new cell.
    pub fn independent_initial_reads<'a>(&'a self, boundary: &'a super::InputBoundary)
        -> impl Iterator<Item = super::InitialRead<'a>> + 'a
    {
        let mut ordered = self.initial_arrays.iter().collect::<Vec<_>>();
        ordered.sort_unstable_by_key(|(id, _)| *id);
        ordered.into_iter().flat_map(move |(_, memo)| memo.independent_reads(boundary))
    }

    /// The actual new, independent memo entries in evaluation order
    /// within each deterministic array identity. None leaves the region
    /// open; no read or fresh generation occurs in this query.
    pub fn independent_initial_read_additions<'a>(
        &self, donor: &'a Self, boundary: &super::InputBoundary,
    ) -> Option<Vec<super::InitialRead<'a>>> {
        let mut ordered = donor.initial_arrays.iter().collect::<Vec<_>>();
        ordered.sort_unstable_by_key(|(id, _)| *id);
        let mut result = vec![];
        for (instance, memo) in ordered {
            result.extend(memo.independent_additions(self.initial_arrays.get(instance), boundary)?);
        }
        Some(result)
    }

    /// Forget precisely the bound input and the initial cells observed
    /// from arrays belonging to it. Callers still owe the complementary
    /// coverage proof and must check that no other fresh symbol escaped.
    /// An index derived within the binder can select different cells as
    /// the quantified value changes; that needs a relation beyond product
    /// projection, so refuse that case instead of erasing correlations.
    pub fn project_quantified_input_out(
        &self, path: &PathCondition, value: &Value, boundary: &super::InputBoundary,
    ) -> Option<(PathCondition, Self)> {
        let mut projected = path.clone();
        let mut observations = self.clone();
        observations.report_memory = None;
        let mut pending = vec![value];
        let mut owned = BTreeSet::new();
        while let Some(value) = pending.pop() {
            match value {
                Value::Unit => (),
                Value::Record(record) => pending.extend(record.fields.values()),
                Value::Enumeration(row) => pending.extend(row.payload.iter()),
                Value::SparseArray(array) => {
                    let instance = &array.cells.instance;
                    if !boundary.includes(&instance.0) { return None; }
                    if !owned.insert(instance.clone()) { continue; }
                    let extent = array.extent.as_term()?;
                    if extent.exact_constant().is_none() {
                        if !extent.is_binder_since(boundary) { return None; }
                        projected = projected.project_input_out(&Value::Integer(extent.clone()))?;
                    }
                    if let Some(memo) = self.initial_arrays.get(instance) {
                        for read in memo.reads() {
                            if !read.index.uses_preexisting_inputs(boundary) { return None; }
                            pending.push(read.value);
                        }
                    }
                }
                // An opaque type-parameter origin is not a solver variable.
                // Remove only the local binder, not a preexisting observation;
                // this says nothing about whether the type is inhabited.
                Value::Parametric { origin, .. } if boundary.includes(origin) => (),
                Value::OpaqueCallable(callable) if boundary.includes(&callable.origin) => (),
                Value::OpaqueCheckedReference(reference) if boundary.includes(reference.origin()) =>
                    projected = projected.project_input_out(value)?,
                Value::Bool(Condition::Generated(symbol)) | Value::OpaqueRawPointer(symbol)
                    if boundary.includes(symbol) =>
                    projected = projected.project_input_out(value)?,
                Value::Integer(term) | Value::OrderedScalar { rank: term, .. }
                    | Value::ReflectedFloat { original_rank: term, .. }
                    if term.is_binder_since(boundary) =>
                    projected = projected.project_input_out(value)?,
                _ => return None,
            }
        }
        for instance in owned {
            if observations.initial_arrays.contains_key(&instance) {
                Arc::make_mut(&mut observations.initial_arrays).remove(&instance);
            }
        }
        Some((projected, observations))
    }

    pub fn operand_observations(&self) -> impl Iterator<Item = &OperandObservationId> {
        self.operand_receipts.iter()
    }

    /// Merge only proven witness-independent additions to the exact memo.
    /// On divergent histories or a binder-dependent location, do not
    /// publish a guessed subset of the donor's read observations.
    pub fn merge_independent_initial_reads_from(
        &self, donor: &Self, boundary: &super::InputBoundary,
    ) -> Option<Self> {
        if !donor.initial_arrays.iter().all(|(instance, memo)|
            memo.extends_independently(self.initial_arrays.get(instance), boundary))
        { return None; }
        self.merge_initial_observations(donor)
    }

    pub fn has_operand_observation(&self, id: &OperandObservationId) -> bool {
        self.operand_receipts.contains(id)
    }

    pub fn evidence(&self) -> impl Iterator<Item = &RefinementEvidence> {
        self.evidence.iter()
    }

    pub fn with_evidence(mut self, token: RefinementEvidence) -> Self {
        self.report_memory = None;
        Arc::make_mut(&mut self.evidence).insert(token);
        self
    }

    pub fn read(
        &self, place: &SymbolicPlace, path: &PathCondition, memory: &Memory<Value>, ids: &mut EvaluationIds,
    ) -> Option<PlaceObservation> {
        let read = read_place(place, path, memory, &self.initial_arrays, ids, &mut None)?;
        Some(self.public_read(read))
    }

    pub fn read_typed(
        &self, evaluator: &mut PreparedExecution<'_>, place: &SymbolicPlace, path: &PathCondition,
        memory: &Memory<Value>, ids: &mut EvaluationIds,
    ) -> Option<PlaceObservation> {
        let read = evaluator.read_place_from_prepare(place, path, memory, &self.initial_arrays, ids)?;
        Some(self.public_read(read))
    }

    fn public_read(&self, read: PlaceRead) -> PlaceObservation {
        PlaceObservation {
            values: read.values.into_iter().map(|(path, value, initial)| (path, value, Self { initial_arrays: initial, modules: self.modules.clone(),
                initialized: self.initialized.clone(), evidence: Arc::clone(&self.evidence),
                operand_receipts: Arc::clone(&self.operand_receipts), layout_scope: self.layout_scope.clone(),
                report_memory: None })).collect(),
            outside: read.outside,
        }
    }
}

fn merge_initial_arrays(initial: &InitialArrays, donor: &InitialArrays) -> Option<InitialArrays> {
    if Arc::ptr_eq(initial, donor) || donor.is_empty() { return Some(Arc::clone(initial)); }
    if initial.is_empty() { return Some(Arc::clone(donor)); }
    let mut merged = Arc::clone(initial);
    for (id, observed) in donor.iter() {
        let selected = match merged.get(id) {
            Some(old) if old.same_snapshot(observed) => continue,
            Some(old) => {
                let combined = old.merge_ancestral(observed)?;
                if old.same_snapshot(&combined) { continue; }
                combined
            }
            None => observed.clone(),
        };
        Arc::make_mut(&mut merged).insert(id.clone(), selected);
    }
    Some(merged)
}

fn merge_evidence(kept: &mut Arc<BTreeSet<RefinementEvidence>>, added: &Arc<BTreeSet<RefinementEvidence>>) {
    if Arc::ptr_eq(kept, added) || added.is_subset(kept) { return; }
    if kept.is_empty() {
        *kept = Arc::clone(added);
    } else {
        Arc::make_mut(kept).extend(added.iter().cloned());
    }
}

struct PlaceRead {
    values: Vec<(PathCondition, Value, InitialArrays)>,
    outside: Vec<PathCondition>,
}

impl PlaceRead {
    fn with_region_visibility(mut self, memory: &Memory<Value>) -> Self {
        if self.values.iter().all(|(_, value, _)| observed_region_available(value, memory)) {
            return self;
        }
        let values = std::mem::take(&mut self.values);
        self.values.reserve(values.len());
        for (path, value, initial) in values {
            if observed_region_available(&value, memory) {
                self.values.push((path, value, initial));
            } else {
                self.outside.push(path);
            }
        }
        self
    }
}


fn read_place(
    place: &SymbolicPlace, path: &PathCondition, memory: &Memory<Value>,
    initial_arrays: &InitialArrays, ids: &mut EvaluationIds,
    evaluator: &mut Option<&mut PreparedExecution<'_>>,
) -> Option<PlaceRead> {
    if let Some(Value::BackedStorage(object)) = observe_place(place, memory) {
        let Value::RawAllocation(data) = initialized_cell(&object.allocation, memory)? else { return None; };
        let (values, outside) = match evaluator.as_deref_mut() {
            Some(prepared) => data.read_in_context(prepared, path, &object.address, &object.ty, &object.layout),
            None => data.read(path, &object.address, &object.ty, &object.layout),
        }?;
        return Some(PlaceRead { values: values.into_iter().map(|(path, value)| (path, value, initial_arrays.clone())).collect(), outside });
    }
    if let SymbolicPlace::Field { source, owner, name } = place {
        let previous = read_place(source, path, memory, initial_arrays, ids, evaluator)?;
        let values = previous.values.into_iter().map(|(path, value, initial)| {
            let Value::Record(record) = value else { return None; };
            let value = record.field(owner, name)?;
            observed_region_available(value, memory).then(|| (path, value.clone(), initial))
        }).collect::<Option<Vec<_>>>()?;
        return Some(PlaceRead { values, outside: previous.outside });
    }
    if let SymbolicPlace::Payload { source, owner, tag, position } = place {
        let previous = read_place(source, path, memory, initial_arrays, ids, evaluator)?;
        let values = previous.values.into_iter().map(|(path, value, initial)| {
            let Value::Enumeration(value) = value else { return None; };
            if &value.owner != owner || value.tag != *tag { return None; }
            let value = value.payload.get(*position)?;
            observed_region_available(value, memory).then(|| (path, value.clone(), initial))
        }).collect::<Option<Vec<_>>>()?;
        return Some(PlaceRead { values, outside: previous.outside });
    }
    if let SymbolicPlace::Index { source, index } = place {
        let base = read_place(source, path, memory, initial_arrays, ids, evaluator)?;
        return project_array_values(base, index, memory, ids, evaluator);
    }
    Some(PlaceRead {
        values: vec![(path.clone(), observe_place(place, memory)?.clone(), initial_arrays.clone())],
        outside: Vec::new(),
    })
}

fn project_array_values(
    base: PlaceRead, index: &ArrayIndex, memory: &Memory<Value>, ids: &mut EvaluationIds,
    evaluator: &mut Option<&mut PreparedExecution<'_>>,
) -> Option<PlaceRead> {
    let mut projected = PlaceRead { values: Vec::new(), outside: base.outside };
    for (path, value, initial) in base.values {
        if !observed_region_available(&value, memory) {
            projected.outside.push(path);
            continue;
        }
        match value {
            Value::Array(initialized) => {
                let element = initialized.project_index(&path, index);
                projected.values.extend(element.values.into_iter().map(
                    |(path, value)| (path, value, initial.clone())));
                projected.outside.extend(element.outside);
                projected.outside.extend(element.unresolved);
            }
            Value::ReboundArray(array) => {
                let Some(inside) = index.within_extent(&path, &array.extent) else { projected.outside.push(path); continue; };
                projected.outside.extend(path.refine(&inside, false));
                for path in path.refine(&inside, true) {
                    let read = match initialized_cell(&array.allocation, memory) {
                        Some(Value::RawAllocation(data)) => array.address.index(
                            &path, &index.value(), array.layout.size,
                        ).and_then(|offset| match evaluator.as_deref_mut() {
                            Some(prepared) => data.read_in_context(prepared, &path, &offset, &array.element, &array.layout),
                            None => data.read(&path, &offset, &array.element, &array.layout),
                        }),
                        _ => None,
                    };
                    if let Some((values, open)) = read {
                        projected.values.extend(values.into_iter().map(|(path, value)| (path, value, initial.clone())));
                        projected.outside.extend(open);
                    } else { projected.outside.push(path); }
                }
            }
            Value::SparseArray(array) => {
                let Some(inside) = index.within_extent(&path, &array.extent) else { projected.outside.push(path); continue; };
                projected.outside.extend(path.refine(&inside, false));
                for path in path.refine(&inside, true) {
                    for (path, cell) in array.cells.read_index(&path, index) {
                        match cell {
                            CellContent::Unresolved => projected.outside.push(path),
                            CellContent::Known(value) => projected.values.push((path, value, initial.clone())),
                            CellContent::Unwritten { instance, element, index } => {
                                let load = initial.get(&instance).cloned().unwrap_or_else(
                                    || InitialCells::empty(instance.clone(), element));
                                let domain = if array.cells.has_complete_input() { ValueDomain::Supplied }
                                    else { ValueDomain::Unwritten };
                                let observe = |ty: &SemanticType, path: &PathCondition, ids: &mut EvaluationIds|
                                    match evaluator.as_deref_mut() {
                                        Some(prepared) => prepared.value_in_domain(ty, path, ids, domain),
                                        None => Some(vec![fresh_typed(ty, path, ids)?]),
                                    };
                                let (observed, unresolved) = load.observe_index_with(ids, &path, &index, observe);
                                projected.outside.extend(unresolved);
                                for chosen in observed {
                                    let mut updated = Arc::clone(&initial);
                                    if !initial.get(&instance).is_some_and(|prior| prior.same_snapshot(&chosen.state)) {
                                        Arc::make_mut(&mut updated).insert(instance.clone(), chosen.state);
                                    }
                                    projected.values.push((chosen.path, chosen.value, updated));
                                }
                            }
                        }
                    }
                }
            }
            _ => return None,
        }
    }
    Some(projected)
}

fn one(values: &HashMap<Node, Vec<Value>>, node: Node) -> Option<&Value> {
    match values.get(&node)?.as_slice() { [value] => Some(value), _ => None }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        derive_scalar_declarations_from_cst, parse_source, prepare_scalar_project,
        ScalarPreparationInputs, ScalarTargetLayout, SemanticBodyId, SemanticQuery,
    };
    use wosy_syntax::SourceIdentity;

    fn execute(name: &str, script: &str, arguments: &[Value]) -> ExecutionPartition {
        let source = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
        let id = SemanticBodyId { module: (&source).into(), name: name.into() };
        let parsed = parse_source(source.clone(), format!("%%start\n{script}\n%%end"), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("Prepare failed: {:?}", error.diagnostics));
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result
            else { panic!("missing callable"); };
        let root: Root = body.template_id().unwrap().clone().into();
        let mut evaluator = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(result) = evaluator.partition_callable(&root, PathCondition::default(), arguments)
            else { panic!("missing flow"); };
        result
    }

    #[test]
    fn unresolved_domain_on_one_return_does_not_erase_the_sibling_obligation() {
        check_domain_siblings(false);
    }

    #[test]
    fn direct_overload_roots_verify_their_own_eager_regions() {
        use super::super::{root_proof_inventory::LocalObligation, proof_root::RootProofReadFailure};
        let source = SourceIdentity::new("p".into(), "pkg".into(), "family.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            choose = overload {
                u8(u8) => fn(v) { v };
                u16(u16) => fn(v) { v; 9 };
            };
            proof law for choose(v) -> (out) ensures (out == v) {}
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 })
            .unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let plans = prepared.proof_plans(0);
        assert_eq!(plans.len(), 2);
        let mut eval = PreparedExecution::new(&prepared);
        eval.use_check_policy_scope();
        let mut ids = EvaluationIds::default();
        for (i, binding) in plans.iter().enumerate() {
            let instance = binding.instance.as_ref().unwrap();
            let plan = binding.plan.as_ref().unwrap();
            assert!(matches!(prepared.materialize_proof_instance(0, instance),
                Err(crate::PreparedProofInstantiationError::AlreadyPrepared)));
            let owner = prepared.verification_proof_instance(0, instance).unwrap();
            let ordinal = binding.region_ordinal(plan.conclusion);
            assert!(matches!(owner.address(ordinal), Some(Root::ProofTerm { ordinal: t, .. }) if t == ordinal));
            let other = &plans[1-i];
            assert!(owner.address(other.region_ordinal(other.plan.as_ref().unwrap().conclusion)).is_none());
            let SemanticLookup::Found(run) = eval.evaluate_core(EvalPurpose::Check, &Root::Callable(instance.template.clone()),
                PathCondition::default(), ready_inputs(&[Value::Integer(Term::constant(7))]), &mut ids,
                Memory::default(), PlaceObservations::default(), &mut NoDemands, Some(instance), None, Arc::from([]), None)
                else { panic!("real overload root"); };
            let law = eval.direct_root_evidence(&run, &mut ids).unwrap();
            assert_eq!(&law.instance, instance);
            let [item] = law.declarations.as_slice() else { panic!("one declaration"); };
            assert_eq!((&item.source, item.ordinal, item.name.as_str()), (&source, 0, "law"));
            let expected = match binding.inputs.as_slice() {
                [crate::ScalarType::U8] => {
                    assert!(matches!(&item.outcome, LocalObligation::Verified(d) if d.dependencies().is_empty()), "{item:?}");
                    7
                }
                [crate::ScalarType::U16] => {
                    assert!(matches!(&item.outcome, LocalObligation::Pending(crate::PreparedProofFailure::Step(s))
                        if s.span == binding.terms[plan.conclusion].span &&
                        s.reason == crate::proof_kernel::ProofFailureKind::Goal(RootProofReadFailure::Inconclusive)), "{item:?}");
                    9
                }
                _ => panic!("unexpected arm"),
            };
            assert!(matches!(run.returns.as_slice(), [r] if matches!(r.outputs.as_slice(),
                [Value::Integer(n)] if n == &Term::constant(expected))));
        }
    }

    #[test]
    fn quantified_guard_preserves_its_bound_value_and_the_unresolved_remainder() {
        use super::super::proof_root::RootProofReadFailure as F;
        let source = SourceIdentity::new("p".into(), "pkg".into(), "bound_guard.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool(bool) echo = fn(v) { v };
            proof disagree for echo(v) -> (out)
                forall (bool q where if (q == v) { true } else { core.div_trunc<u8>(1,0) == 1 })
                ensures (exists (bool w) { w != out }) { core.witness(q); }
            proof agree for echo(v) -> (out)
                forall (bool q where if (q == v) { true } else { core.div_trunc<u8>(1,0) == 1 })
                ensures (exists (bool w) { w == out }) { core.witness(q); }
            proof inverse for echo(v) -> (out)
                forall (bool q where if (q == v) { core.div_trunc<u8>(1,0) == 1 } else { true })
                ensures (exists (bool w) { w == out }) { core.witness(q); }
            proof empty_part for echo(v) -> (out)
                forall (bool q where if (q == v) { false } else { core.div_trunc<u8>(1,0) == 1 })
                ensures (false) {}
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 })
            .unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "echo".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("echo"); };
        let instance = body.template_id().unwrap().instance(vec![]).unwrap();
        let mut eval = PreparedExecution::new(&prepared);
        eval.use_check_policy_scope();
        let mut ids = EvaluationIds::default();
        for b in [true, false] {
            let SemanticLookup::Found(run) = eval.evaluate_core(EvalPurpose::Check, &Root::Callable(instance.template.clone()),
                PathCondition::default(), ready_inputs(&[Value::Bool(Condition::Constant(b))]), &mut ids,
                Memory::default(), PlaceObservations::default(), &mut NoDemands, Some(&instance), None, Arc::from([]), None)
                else { panic!("real root"); };
            for ordinal in 0..4 {
                let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
                let result = eval.verify_direct_root_proof(&run, &owner, run.root_call.as_ref().unwrap().activation.id(), &mut ids);
                if matches!(ordinal, 0 | 2) {
                    assert!(matches!(&result, Err(crate::PreparedProofFailure::Step(s)) if
                        s.span == owner.binding().plan.as_ref().unwrap().steps[0].span &&
                        s.reason == crate::proof_kernel::ProofFailureKind::Goal(F::WitnessPredicateNotEstablished)),
                        "return {b}, declaration {ordinal}: {result:?}");
                } else {
                    assert!(matches!(result, Err(crate::PreparedProofFailure::Domain(F::Inconclusive))),
                        "return {b}, declaration {ordinal}: {result:?}");
                }
            }
            assert!(matches!(run.returns.as_slice(), [r] if matches!(r.outputs.as_slice(),
                [Value::Bool(Condition::Constant(actual))] if *actual == b)));
        }
    }

    #[test]
    fn one_root_return_retains_the_defined_part_of_its_entry_guard() {
        check_domain_siblings(true);
    }

    fn check_domain_siblings(single: bool) {
        use super::super::proof_root::RootProofReadFailure as F;
        let source = SourceIdentity::new("p".into(), "pkg".into(), "siblings.w".into(), "r1".into());
        let callable = if single {
            "u8(bool) choose = fn(flag) { flag; 1 };"
        } else {
            "u8(bool) choose = fn(flag) { if (flag) { 1 } else { 2 } };"
        };
        let parsed = parse_source(source.clone(), [r#"%%start
"#, callable, r#"
            proof forward for choose(flag) -> (out)
                where (if (flag) { true } else { core.div_trunc<u8>(1,0) == 1 })
                ensures (exists (u8 w) { w == 0 }) { core.witness(out); }
            proof reverse for choose(flag) -> (out)
                where (if (flag) { core.div_trunc<u8>(1,0) == 1 } else { true })
                ensures (exists (u8 w) { w == 0 }) { core.witness(out); }
            proof matching for choose(flag) -> (out)
                where (if (flag) { true } else { core.div_trunc<u8>(1,0) == 1 })
                ensures (exists (u8 w) { w == out }) { core.witness(out); }
            proof excluded for choose(flag) -> (out)
                where (if (flag) { false } else { core.div_trunc<u8>(1,0) == 1 })
                ensures (false) {}
        %%end"#].concat(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 })
            .unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "choose".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("choose"); };
        let instance = body.template_id().unwrap().instance(vec![]).unwrap();
        let mut eval = PreparedExecution::new(&prepared);
        eval.use_check_policy_scope();
        let mut ids = EvaluationIds::default();
        let flag = Value::input_bool(BooleanInput(0));
        let SemanticLookup::Found(run) = eval.evaluate_core(EvalPurpose::Check, &Root::Callable(instance.template.clone()),
            PathCondition::default(), ready_inputs(&[flag.clone()]), &mut ids, Memory::default(), PlaceObservations::default(),
            &mut NoDemands, Some(&instance), None, Arc::from([]), None) else { panic!("real root"); };
        let activation = run.root_call.as_ref().unwrap().activation.id();
        if single {
            assert!(matches!(run.returns.as_slice(), [r] if r.path.fact(flag.as_bool().unwrap()) ==
                ConditionFact::BothPossible && matches!(r.outputs.as_slice(), [Value::Integer(t)] if t == &Term::constant(1))));
        } else {
            assert_eq!(run.returns.len(), 2);
            for (b, n) in [(true,1),(false,2)] {
                assert!(run.returns.iter().any(|r| r.path.fact(flag.as_bool().unwrap()) ==
                    if b { ConditionFact::AlwaysTrue } else { ConditionFact::AlwaysFalse } &&
                    matches!(r.outputs.as_slice(), [Value::Integer(t)] if t == &Term::constant(n))));
            }
        }
        for ordinal in 0..4 {
            let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
            if single {
                let term = owner.binding().plan.as_ref().unwrap().applicability.unwrap();
                let SemanticLookup::Found(read) = eval.partition_root_proof_term(&run, &owner, activation, 0,
                    term, crate::ProofReadPhase::CallEntry, &mut ids) else { panic!("missing entry guard"); };
                let (closed, open) = if ordinal == 1 {
                    (ConditionFact::AlwaysFalse, ConditionFact::AlwaysTrue)
                } else {
                    (ConditionFact::AlwaysTrue, ConditionFact::AlwaysFalse)
                };
                assert!(matches!(read.returns.as_slice(), [r] if r.path.fact(flag.as_bool().unwrap()) == closed
                    && matches!(r.outputs.as_slice(), [Value::Bool(Condition::Constant(b))] if *b == (ordinal != 3))));
                assert!(matches!(read.pending.as_slice(), [r] if r.path.fact(flag.as_bool().unwrap()) == open));
            }
            let result = eval.verify_direct_root_proof(&run, &owner, activation, &mut ids);
            if ordinal < 2 {
                assert!(matches!(&result, Err(crate::PreparedProofFailure::Step(s)) if s.span ==
                    owner.binding().plan.as_ref().unwrap().steps[0].span && s.reason ==
                    crate::proof_kernel::ProofFailureKind::Goal(F::WitnessPredicateNotEstablished)), "{ordinal}: {result:?}");
            } else {
                assert!(matches!(result, Err(crate::PreparedProofFailure::Domain(F::Inconclusive))), "{ordinal}: {result:?}");
            }
        }
    }

    #[test]
    fn direct_proof_binds_its_logical_evaluation_to_the_returning_id_source() {
        let source = SourceIdentity::new("p".into(), "pkg".into(), "stream.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool(bool) echo = fn(v) { v };
            proof scoped for echo(v) -> (out) forall (bool b where b == v) ensures (out == b) {}
            proof nowhere for echo(v) -> (out) where (false) ensures (false) {}
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 })
            .unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "echo".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("echo"); };
        let instance = body.template_id().unwrap().instance(vec![]).unwrap();
        let mut eval = PreparedExecution::new(&prepared);
        eval.use_check_policy_scope();
        let mut launch = |ids: &mut EvaluationIds| {
            let SemanticLookup::Found(run) = eval.evaluate_core(EvalPurpose::Check, &Root::Callable(instance.template.clone()),
                PathCondition::default(), ready_inputs(&[Value::Bool(Condition::Constant(true))]), ids, Memory::default(),
                PlaceObservations::default(), &mut NoDemands, Some(&instance), None, Arc::from([]), None) else { panic!("real root"); };
            assert!(matches!(run.returns.as_slice(), [r] if matches!(r.outputs.as_slice(), [Value::Bool(Condition::Constant(true))])));
            run
        };
        let (mut a, mut b) = (EvaluationIds::default(), EvaluationIds::default());
        let (first, second) = (launch(&mut a), launch(&mut b));
        let first_id = first.root_call.as_ref().unwrap().activation.id();
        let second_id = second.root_call.as_ref().unwrap().activation.id();
        assert_ne!(first_id, second_id);
        for ordinal in 0..2 {
            let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
            // Each run retains its own real activation. Swap only the source
            // used for proof reads, not the activation or the captured return.
            assert!(matches!(eval.verify_direct_root_proof(&first, &owner, first_id, &mut b),
                Err(crate::PreparedProofFailure::OpenSymbolicPartition)));
            assert!(matches!(eval.verify_direct_root_proof(&second, &owner, second_id, &mut a),
                Err(crate::PreparedProofFailure::OpenSymbolicPartition)));
            for (run, id, mut shared) in [(&first, first_id, a.share_source()), (&second, second_id, b.share_source())] {
                let result = eval.verify_direct_root_proof(run, &owner, id, &mut shared).unwrap();
                assert_eq!(result.is_some(), ordinal == 0);
            }
        }
    }

    #[test]
    fn rewrite_needs_both_operands_of_its_own_executed_equality() {
        use super::super::proof_root::RootProofReadFailure as F;
        let source = SourceIdentity::new("p".into(), "pkg".into(), "operands.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            u8(u8) echo = fn(v) { v };
            proof raw for echo(v) -> (out) ensures (out == v) {
                core.rewrite(core.div_trunc<u8>(16,v) == out, _ == v);
            }
            proof guarded for echo(v) -> (out) ensures (out == v) {
                core.rewrite((if (v == 0) { v } else { core.div_trunc<u8>(16,v) }) == out, _ == v);
            }
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 })
            .unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "echo".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("echo"); };
        let instance = body.template_id().unwrap().instance(vec![]).unwrap();
        let mut evaluator = PreparedExecution::new(&prepared);
        evaluator.use_check_policy_scope();
        let mut ids = EvaluationIds::default();
        for v in [0,2,4] {
            let SemanticLookup::Found(run) = evaluator.evaluate_core(EvalPurpose::Check, &Root::Callable(instance.template.clone()),
                PathCondition::default(), ready_inputs(&[Value::Integer(Term::constant(v))]), &mut ids, Memory::default(),
                PlaceObservations::default(), &mut NoDemands, Some(&instance), None, Arc::from([]), None) else { panic!("real root"); };
            let activation = run.root_call.as_ref().unwrap().activation.id();
            for ordinal in 0..2 {
                let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
                let step = &owner.binding().plan.as_ref().unwrap().steps[0];
                let crate::PreparedProofRule::Rewrite { equality, .. } = step.rule else { panic!("rewrite"); };
                let mut facts = Vec::new();
                let receipt = evaluator.observe_scoped_rewrite_equality(&run, &owner, activation, 0, equality, None, &mut ids,
                    |path, _, fact| facts.push(path.fact(fact)));
                if v == 0 && ordinal == 0 {
                    assert_eq!(receipt, Err(F::Inconclusive));
                    assert!(facts.is_empty());
                } else {
                    assert_eq!(receipt, Ok(()));
                    assert_eq!(facts, [if v == 2 { ConditionFact::AlwaysFalse } else { ConditionFact::AlwaysTrue }]);
                }
                let result = evaluator.verify_direct_root_proof(&run, &owner, activation, &mut ids);
                if v == 4 || (v == 0 && ordinal == 1) {
                    assert!(matches!(&result, Ok(Some(d)) if d.dependencies().is_empty()), "{v} {ordinal}: {result:?}");
                } else {
                    assert!(matches!(&result, Err(crate::PreparedProofFailure::Step(s)) if s.span == step.span &&
                        s.reason == crate::proof_kernel::ProofFailureKind::Goal(F::Inconclusive)), "{v} {ordinal}: {result:?}");
                }
            }
            assert_eq!(run.returns.len(), 1);
            assert!(matches!(run.returns[0].outputs.as_slice(), [Value::Integer(t)] if t == &Term::constant(v)));
        }
    }

    #[test]
    fn partial_rewrite_requires_defined_context_on_its_actual_path() {
        use super::super::proof_root::RootProofReadFailure as F;
        let source = SourceIdentity::new("p".into(), "pkg".into(), "partial.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            u8(u8) echo = fn(v) { v };
            proof quotient for echo(v) -> (out) ensures (core.div_trunc<u8>(8,out) == 4) {
                core.rewrite(out == v, core.div_trunc<u8>(8,_) == 4);
            }
            proof guarded for echo(v) -> (out) ensures (if (v == 0) { true } else { core.div_trunc<u8>(8,out) == 4 }) {
                core.rewrite(out == v, if (v == 0) { true } else { core.div_trunc<u8>(8,_) == 4 });
            }
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 })
            .unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "echo".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("echo"); };
        let instance = body.template_id().unwrap().instance(vec![]).unwrap();
        let mut evaluator = PreparedExecution::new(&prepared);
        evaluator.use_check_policy_scope();
        let mut ids = EvaluationIds::default();
        for v in [0,2,4] {
            let arg = Value::Integer(Term::constant(v));
            let SemanticLookup::Found(run) = evaluator.evaluate_core(EvalPurpose::Check, &Root::Callable(instance.template.clone()),
                PathCondition::default(), ready_inputs(&[arg.clone()]), &mut ids, Memory::default(), PlaceObservations::default(),
                &mut NoDemands, Some(&instance), None, Arc::from([]), None) else { panic!("real return"); };
            for ordinal in 0..2 {
                let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
                let plan = owner.binding().plan.as_ref().unwrap();
                let result = evaluator.verify_direct_root_proof(&run, &owner, run.root_call.as_ref().unwrap().activation.id(), &mut ids);
                if v == 2 || (v == 0 && ordinal == 1) {
                    assert!(matches!(&result, Ok(Some(d)) if d.dependencies().is_empty()), "{v} {ordinal}: {result:?}");
                } else {
                    let span = if v == 0 { plan.steps[0].span } else { owner.binding().terms[plan.conclusion].span };
                    assert!(matches!(&result, Err(crate::PreparedProofFailure::Step(s)) if s.span == span &&
                        s.reason == crate::proof_kernel::ProofFailureKind::Goal(F::Inconclusive)), "{v} {ordinal}: {result:?}");
                }
            }
            assert_eq!(run.returns.len(), 1);
            assert!(matches!(run.returns[0].outputs.as_slice(), [Value::Integer(t)] if t == &Term::constant(v)));
        }
    }

    #[test]
    fn conditional_rewrite_selects_one_occurrence_but_executes_only_the_taken_arm() {
        use super::super::proof_root::RootProofReadFailure as F;
        let source = SourceIdentity::new("p".into(), "pkg".into(), "arms.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool(bool,bool) cmp = fn(flag,v) { flag == v };
            proof nested for cmp(flag,v) -> (out) ensures (if (flag) { !(out == false) } else { true }) {
                core.rewrite((out == false) == !(flag == v), if (flag) { !_ } else { true });
            }
            proof mismatch for cmp(flag,v) -> (out) ensures (if (flag) { !(out == false) } else { false }) {
                core.rewrite((out == false) == !(flag == v), if (flag) { !_ } else { true });
            }
            proof local for cmp(flag,v) -> (out) ensures (if (flag) { bool tmp = !(out == false); tmp } else { true }) {
                core.rewrite((out == false) == !(flag == v), if (flag) { bool tmp = !_; tmp } else { true });
            }
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 })
            .unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "cmp".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("cmp"); };
        let instance = body.template_id().unwrap().instance(vec![]).unwrap();
        let mut evaluator = PreparedExecution::new(&prepared);
        evaluator.use_check_policy_scope();
        let mut ids = EvaluationIds::default();
        let flag = Value::input_bool(BooleanInput(0));
        // With v=true, both arms' goals hold, even though cmp(false,true) is false.
        // With v=false, the active-hole arm fails; its sibling must not hide it.
        for v in [true, false] {
            let SemanticLookup::Found(run) = evaluator.evaluate_core(EvalPurpose::Check, &Root::Callable(instance.template.clone()),
                PathCondition::default(), ready_inputs(&[flag.clone(), Value::Bool(Condition::Constant(v))]), &mut ids,
                Memory::default(), PlaceObservations::default(), &mut NoDemands, Some(&instance), None, Arc::from([]), None)
                else { panic!("real root"); };
            let [original] = run.returns.as_slice() else { panic!("one symbolic root return"); };
            for ordinal in 0..3 {
                let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
                let binding = owner.binding();
                let plan = binding.plan.as_ref().unwrap();
                let result = evaluator.verify_direct_root_proof(&run, &owner, run.root_call.as_ref().unwrap().activation.id(), &mut ids);
                if ordinal == 0 && v {
                    assert!(matches!(&result, Ok(Some(d)) if d.dependencies().is_empty()), "{result:?}");
                } else {
                    let (span, reason) = if ordinal == 0 { (binding.terms[plan.conclusion].span, F::Inconclusive) }
                        else { (plan.steps[0].span, F::Unsupported) };
                    assert!(matches!(&result, Err(crate::PreparedProofFailure::Step(s)) if s.span == span &&
                        s.reason == crate::proof_kernel::ProofFailureKind::Goal(reason)), "{ordinal} {v}: {result:?}");
                }
            }
            assert_eq!(original.path.fact(flag.as_bool().unwrap()), ConditionFact::BothPossible);
        }
    }

    #[test]
    fn rewrite_uses_the_actual_applicable_partition_and_quantified_value() {
        use super::super::proof_root::RootProofReadFailure as F;
        let source = SourceIdentity::new("p".into(), "pkg".into(), "domains.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool(bool) echo = fn(v) { v };
            proof scoped for echo(v) -> (out) where (v) forall (bool b where b == v)
                ensures (out == b) { core.rewrite(out == b, _ == b); }
            proof free for echo(v) -> (out) where (v) forall (bool b)
                ensures (out == b) { core.rewrite(out == b, _ == b); }
            proof nowhere for echo(v) -> (out) where (false) forall (bool b)
                ensures (out == b) { core.rewrite(out == b, _ == b); }
            proof partial for echo(v) -> (out) where (core.div_trunc<u8>(1,0) == 1) forall (bool b)
                ensures (out == b) { core.rewrite(out == b, _ == b); }
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 })
            .unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "echo".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("echo"); };
        let instance = body.template_id().unwrap().instance(vec![]).unwrap();
        let mut evaluator = PreparedExecution::new(&prepared);
        evaluator.use_check_policy_scope();
        let mut ids = EvaluationIds::default();
        let flag = Value::input_bool(BooleanInput(0));
        let SemanticLookup::Found(run) = evaluator.evaluate_core(EvalPurpose::Check, &Root::Callable(instance.template.clone()),
            PathCondition::default(), ready_inputs(&[flag.clone()]), &mut ids, Memory::default(), PlaceObservations::default(),
            &mut NoDemands, Some(&instance), None, Arc::from([]), None) else { panic!("real root"); };
        let [returning] = run.returns.as_slice() else { panic!("one unrestricted return"); };
        for ordinal in 0..4 {
            let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
            let result = evaluator.verify_direct_root_proof(&run, &owner, run.root_call.as_ref().unwrap().activation.id(), &mut ids);
            match ordinal {
                0 => assert!(matches!(&result, Ok(Some(d)) if d.dependencies().is_empty()), "{result:?}"),
                1 => assert!(matches!(&result, Err(crate::PreparedProofFailure::Step(s)) if s.span ==
                    owner.binding().plan.as_ref().unwrap().steps[0].span && s.reason ==
                    crate::proof_kernel::ProofFailureKind::Goal(F::Inconclusive)), "{result:?}"),
                2 => assert!(matches!(result, Ok(None)), "{result:?}"),
                _ => assert!(matches!(result, Err(crate::PreparedProofFailure::Domain(F::Inconclusive))), "{result:?}"),
            }
        }
        assert_eq!(returning.path.fact(flag.as_bool().unwrap()), ConditionFact::BothPossible);
    }

    #[test]
    fn rewrite_runs_the_selected_prepared_context_with_the_observed_scalar() {
        use super::super::proof_root::RootProofReadFailure as F;
        let source = SourceIdentity::new("p".into(), "pkg".into(), "contexts.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            u8(u8,u8) select = fn(v, other) { if (v == other) { other } else { v } };
            bool(bool) echo = fn(v) { v };
            i8(i8,i8) signed_echo = fn(v, limit) { if (v == limit) { limit } else { v } };
            bool(i8,i8) compare = fn(v, limit) { v < limit };
            u8(u8) unsigned_echo = fn(v) { v };
            u16(u16) word_echo = fn(v) { v };
            proof same for select(v, other) -> (out) ensures (out == v) { core.rewrite(out == v, _ == v); }
            proof reverse for select(v, other) -> (out) ensures (v == out) { core.rewrite(v == out, v == _); }
            proof different for select(v, other) -> (out) ensures (out == other) { core.rewrite(out == v, _ == other); }
            proof negative for echo(v) -> (out) ensures (!out) { core.rewrite(out == v, !_); }
            proof below for signed_echo(v, limit) -> (out) ensures (out < limit) { core.rewrite(out == v, _ < limit); }
            proof nonpositive for signed_echo(v, limit) -> (out) ensures (out <= limit) { core.rewrite(out == v, _ <= limit); }
            proof above for signed_echo(v, limit) -> (out) ensures (limit > out) { core.rewrite(out == v, limit > _); }
            proof at_least for signed_echo(v, limit) -> (out) ensures (limit >= out) { core.rewrite(out == v, limit >= _); }
            proof nonzero for signed_echo(v, limit) -> (out) ensures (out != limit) { core.rewrite(out == v, _ != limit); }
            proof either for echo(v) -> (out) ensures (out || false) { core.rewrite(out == v, _ || false); }
            proof both for echo(v) -> (out) ensures (true && out) { core.rewrite(out == v, true && _); }
            proof skipped for echo(v) -> (out) ensures (true || (out && (core.div_trunc<u8>(1, 0) == 0))) {
                core.rewrite(out == v, true || (_ && (core.div_trunc<u8>(1, 0) == 0)));
            }
            proof comparison for compare(v, limit) -> (out) ensures (out) {
                core.rewrite(out == (v < limit), _);
            }
            proof logical_operand for echo(v) -> (out) ensures (out) { core.rewrite(out == (v || false), _); }
            proof added for unsigned_echo(v) -> (out) ensures (core.add_wrapping<u8>(out,1) == 0) {
                core.rewrite(out == v, core.add_wrapping<u8>(_,1) == 0);
            }
            proof subtracted for unsigned_echo(v) -> (out) ensures (core.sub_wrapping<u8>(out,1) == 0) {
                core.rewrite(out == v, core.sub_wrapping<u8>(_,1) == 0);
            }
            proof multiplied for unsigned_echo(v) -> (out) ensures (core.mul_wrapping<u8>(out,2) == 0) {
                core.rewrite(out == v, core.mul_wrapping<u8>(_,2) == 0);
            }
            proof odd for unsigned_echo(v) -> (out) ensures (core.rem<u8>(out,2) == 1) {
                core.rewrite(out == v, core.rem<u8>(_,2) == 1);
            }
            proof widened for unsigned_echo(v) -> (out) ensures (core.int_extend<u16>(out) == 255) {
                core.rewrite(out == v, core.int_extend<u16>(_) == 255);
            }
            proof truncated for word_echo(v) -> (out) ensures (core.int_trunc<u8>(out) == 0) {
                core.rewrite(out == v, core.int_trunc<u8>(_) == 0);
            }
            proof signed_widened for signed_echo(v, limit) -> (out) ensures (core.int_extend<i16>(out) < 0) {
                core.rewrite(out == v, core.int_extend<i16>(_) < 0);
            }
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 })
            .unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let mut evaluator = PreparedExecution::new(&prepared);
        evaluator.use_check_policy_scope();
        let mut ids = EvaluationIds::default();
        for (name, args, expected) in [
            ("select", vec![Value::Integer(Term::constant(7)), Value::Integer(Term::constant(11))], vec![(0,true),(1,true),(2,false)]),
            ("echo", vec![Value::Bool(Condition::Constant(false))], vec![(3,true),(9,false),(10,false),(11,true),(13,false)]),
            ("echo", vec![Value::Bool(Condition::Constant(true))], vec![(3,false),(9,true),(10,true),(11,true),(13,true)]),
            ("signed_echo", vec![Value::Integer(Term::constant(-128)), Value::Integer(Term::constant(0))], vec![(4,true),(5,true),(6,true),(7,true),(8,true),(20,true)]),
            ("signed_echo", vec![Value::Integer(Term::constant(0)), Value::Integer(Term::constant(0))], vec![(4,false),(5,true),(6,false),(7,true),(8,false),(20,false)]),
            ("signed_echo", vec![Value::Integer(Term::constant(127)), Value::Integer(Term::constant(0))], vec![(4,false),(5,false),(6,false),(7,false),(8,true),(20,false)]),
            ("compare", vec![Value::Integer(Term::constant(-128)), Value::Integer(Term::constant(0))], vec![(12,true)]),
            ("compare", vec![Value::Integer(Term::constant(127)), Value::Integer(Term::constant(0))], vec![(12,false)]),
            ("unsigned_echo", vec![Value::Integer(Term::constant(0))], vec![(14,false),(15,false),(16,true),(17,false),(18,false)]),
            ("unsigned_echo", vec![Value::Integer(Term::constant(1))], vec![(14,false),(15,true),(16,false),(17,true),(18,false)]),
            ("unsigned_echo", vec![Value::Integer(Term::constant(128))], vec![(14,false),(15,false),(16,true),(17,false),(18,false)]),
            ("unsigned_echo", vec![Value::Integer(Term::constant(255))], vec![(14,true),(15,false),(16,false),(17,true),(18,true)]),
            ("word_echo", vec![Value::Integer(Term::constant(256))], vec![(19,true)]),
            ("word_echo", vec![Value::Integer(Term::constant(257))], vec![(19,false)]),
        ] {
            let id = SemanticBodyId { module: (&source).into(), name: name.into() };
            let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("{name}"); };
            let instance = body.template_id().unwrap().instance(vec![]).unwrap();
            let SemanticLookup::Found(run) = evaluator.evaluate_core(EvalPurpose::Check, &Root::Callable(instance.template.clone()),
                PathCondition::default(), ready_inputs(&args), &mut ids, Memory::default(), PlaceObservations::default(),
                &mut NoDemands, Some(&instance), None, Arc::from([]), None) else { panic!("real root"); };
            for (ordinal, pass) in expected {
                let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
                let result = evaluator.verify_direct_root_proof(&run, &owner, run.root_call.as_ref().unwrap().activation.id(), &mut ids);
                if pass { assert!(matches!(&result, Ok(Some(d)) if d.dependencies().is_empty()), "{ordinal}: {result:?}"); }
                else {
                    let binding = owner.binding();
                    assert!(matches!(&result, Err(crate::PreparedProofFailure::Step(s)) if s.span ==
                        binding.terms[binding.plan.as_ref().unwrap().conclusion].span &&
                        s.reason == crate::proof_kernel::ProofFailureKind::Goal(F::Inconclusive)), "{ordinal}: {result:?}");
                }
            }
        }
    }

    #[test]
    fn boolean_identity_rewrite_distinguishes_equality_from_the_replacement_goal() {
        use super::super::proof_root::RootProofReadFailure as F;
        let source = SourceIdentity::new("p".into(), "pkg".into(), "bools.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool(bool) echo = fn(v) { v };
            proof forwards for echo(v) -> (out) ensures (out) { core.rewrite(out == v, _); }
            proof backwards for echo(v) -> (out) ensures (v) { core.rewrite(out == v, _); }
            proof unequal for echo(v) -> (out) ensures (out) { core.rewrite(out == false, _); }
            proof unmatched for echo(v) -> (out) ensures (true) { core.rewrite(out == v, _); }
            proof preceded for echo(v) -> (out) ensures (out) {
                core.show(v == out); core.show(out); core.rewrite(out == v, _);
            }
            proof failing_prefix for echo(v) -> (out) ensures (out) {
                core.show(!v); core.rewrite(out == v, _);
            }
            proof failing_equality for echo(v) -> (out) ensures (out) {
                core.show(v == out); core.rewrite(out == false, _);
            }
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 })
            .unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "echo".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed echo"); };
        let instance = body.template_id().unwrap().instance(vec![]).unwrap();
        let mut evaluator = PreparedExecution::new(&prepared);
        evaluator.use_check_policy_scope();
        let mut ids = EvaluationIds::default();
        for bit in [true, false] {
            let SemanticLookup::Found(run) = evaluator.evaluate_core(EvalPurpose::Check, &Root::Callable(instance.template.clone()),
                PathCondition::default(), ready_inputs(&[Value::Bool(Condition::Constant(bit))]), &mut ids,
                Memory::default(), PlaceObservations::default(), &mut NoDemands, Some(&instance), None, Arc::from([]), None)
                else { panic!("real root"); };
            let activation = run.root_call.as_ref().unwrap().activation.id();
            for ordinal in 0..7 {
                let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
                let binding = owner.binding();
                let plan = binding.plan.as_ref().unwrap();
                let result = evaluator.verify_direct_root_proof(&run, &owner, activation, &mut ids);
                if matches!(ordinal, 0 | 1 | 4) && bit { assert!(matches!(&result, Ok(Some(d)) if d.dependencies().is_empty()), "{result:?}"); }
                else {
                    let (span, reason) = match (ordinal, bit) {
                        (3, _) => (plan.steps[0].span, F::Unsupported),
                        (2, true) => (plan.steps[0].span, F::Inconclusive),
                        (4, false) => (plan.steps[1].span, F::Inconclusive),
                        (5, true) => (plan.steps[0].span, F::Inconclusive),
                        (6, true) => (plan.steps[1].span, F::Inconclusive),
                        _ => (binding.terms[plan.conclusion].span, F::Inconclusive),
                    };
                    assert!(matches!(&result, Err(crate::PreparedProofFailure::Step(s)) if s.span == span &&
                        s.reason == crate::proof_kernel::ProofFailureKind::Goal(reason)), "{ordinal} {bit}: {result:?}");
                }
            }
        }
    }

    #[test]
    fn rewrite_observes_both_sides_of_only_the_published_equality_on_each_path() {
        let source = SourceIdentity::new("p".into(), "pkg".into(), "pairs.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            u8(bool, u8, u8) keep = fn(flag, n, other) { if (flag) { n } else { other } };
            proof pairs for keep(flag, n, other) -> (out) ensures ((if (flag) { out } else { other }) == n) {
                core.rewrite((if (flag) { out } else { other }) == n, _ == n);
            }
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 })
            .unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "keep".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed keep"); };
        let instance = body.template_id().unwrap().instance(vec![]).unwrap();
        let owner = prepared.materialize_proof_instance(0, &instance).unwrap();
        let plan = owner.binding().plan.as_ref().unwrap();
        let crate::PreparedProofRule::Rewrite { equality, .. } = plan.steps[0].rule else { panic!("rewrite step"); };
        let mut evaluator = PreparedExecution::new(&prepared);
        evaluator.use_check_policy_scope();
        let mut ids = EvaluationIds::default();
        let flag = Value::input_bool(BooleanInput(0));
        let arguments = ready_inputs(&[flag.clone(), Value::Integer(Term::constant(7)), Value::Integer(Term::constant(11))]);
        let SemanticLookup::Found(run) = evaluator.evaluate_core(EvalPurpose::Check, &Root::Callable(instance.template.clone()),
            PathCondition::default(), arguments, &mut ids, Memory::default(), PlaceObservations::default(),
            &mut NoDemands, Some(&instance), None, Arc::from([]), None) else { panic!("actual root"); };
        let activation = run.root_call.as_ref().unwrap().activation.id();
        let Value::Bool(flag) = flag else { unreachable!() };
        let mut arms = BTreeSet::new();
        for row in 0..run.returns.len() {
            evaluator.observe_root_rewrite_equality(&run, &owner, activation, row, equality, &mut ids, |p, pair, equal| {
                let tested = p.fact(&flag);
                assert_ne!(tested, ConditionFact::BothPossible);
                let taken = tested == ConditionFact::AlwaysTrue;
                assert!(matches!(pair, [Value::Integer(left), Value::Integer(right)]
                    if left == &Term::constant(if taken { 7 } else { 11 }) && right == &Term::constant(7)));
                assert_eq!(p.fact(equal), tested);
                arms.insert(taken);
            }).expect("exact equality occurrence and covered receipts");
            assert!(evaluator.observe_root_rewrite_equality(&run, &owner, activation, row, plan.conclusion,
                &mut ids, |_,_,_| panic!("conclusion is not the authored rewrite equality")).is_none());
            assert!(evaluator.observe_root_rewrite_equality(&run, &owner, activation, row, equality,
                &mut EvaluationIds::default(), |_,_,_| panic!("foreign identities")).is_none());
        }
        assert_eq!(arms, [false, true].into_iter().collect());
    }

    #[test]
    fn old_index_reads_the_quantified_cell_before_the_values_are_reordered() {
        use super::super::proof_root::RootProofReadFailure;
        let source = SourceIdentity::new("p".into(), "pkg".into(), "reverse.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool[2](bool[2]) reverse = fn(a) { [a[1], a[0]] };
            proof swapped for reverse(a) -> (out) forall (u64 i where i < 2)
                ensures (core.old(a[i]) == (if (i == 0) { out[1] } else { out[0] })) {}
            proof wrong for reverse(a) -> (out) forall (u64 i where i == 0)
                ensures (true) { core.show(core.old(a[i]) == out[0]); }
            proof outside for reverse(a) -> (out) forall (u64 i where i == 2)
                ensures (true) { core.show(core.old(a[i]) == out[1]); }
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "reverse".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed reverse"); };
        let instance = body.template_id().unwrap().instance(vec![]).unwrap();
        let mut evaluator = PreparedExecution::new(&prepared);
        let mut ids = EvaluationIds::default();
        let ty = SemanticType::Array { element: Box::new(SemanticType::Primitive(SemanticPrimitive::Bool)), length: 2 };
        let [(path, input)] = <[_; 1]>::try_from(evaluator.typed_value_partitions(&ty, &PathCondition::default(), &mut ids)
            .unwrap()).ok().unwrap();
        let Value::SparseArray(ref supplied) = input else { panic!("supplied array"); };
        let identity = supplied.cells.instance.clone();
        let SemanticLookup::Found(run) = evaluator.evaluate_core(EvalPurpose::Check, &Root::Callable(instance.template.clone()),
            path, ready_inputs(&[input]), &mut ids, Memory::default(), PlaceObservations::default(),
            &mut NoDemands, Some(&instance), None, Arc::from([]), None) else { panic!("actual reverse"); };
        let [returned] = run.returns.as_slice() else { panic!("one return"); };
        assert_eq!(returned.observations.report_initial_reads(&identity).count(), 2);
        let activation = run.root_call.as_ref().unwrap().activation.id();
        for ordinal in 0..3 {
            let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
            let result = evaluator.verify_direct_root_proof(&run, &owner, activation, &mut ids);
            if ordinal == 0 {
                assert!(matches!(&result, Ok(Some(d)) if d.dependencies().is_empty()), "{result:?}");
            } else {
                assert!(matches!(&result, Err(crate::PreparedProofFailure::Step(s))
                    if s.span == owner.binding().plan.as_ref().unwrap().steps[0].span &&
                        s.reason == crate::proof_kernel::ProofFailureKind::Goal(RootProofReadFailure::Inconclusive)),
                    "proof {ordinal}: {result:?}");
            }
        }
        assert_eq!(returned.observations.report_initial_reads(&identity).count(), 2);
    }

    #[test]
    fn proof_predicates_retain_the_initial_cell_they_actually_observed() {
        use super::super::proof_root::RootProofReadFailure;
        let source = SourceIdentity::new("p".into(), "pkg".into(), "cells.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool[2](bool[2]) echo = fn(a) { a };
            proof guarded for echo(a) -> (out) where (a[0]) forall (bool flag)
                ensures (out[0] || flag) { core.show(out[0]); }
            proof split for echo(a) -> (out) ensures (true) {
                if (out[0]) { core.show(a[0]); } else { core.show(!a[0]); }
            }
            proof different for echo(a) -> (out) where (a[0]) ensures (true) {
                core.show(out[1]);
            }
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "echo".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed echo"); };
        let instance = body.template_id().unwrap().instance(vec![]).unwrap();
        let mut evaluator = PreparedExecution::new(&prepared);
        let mut ids = EvaluationIds::default();
        let array = SemanticType::Array { element: Box::new(SemanticType::Primitive(SemanticPrimitive::Bool)), length: 2 };
        let [(path, input)] = <[_; 1]>::try_from(evaluator.typed_value_partitions(&array,
            &PathCondition::default(), &mut ids).unwrap()).ok().unwrap();
        let Value::SparseArray(ref initial) = input else { panic!("lazy supplied input"); };
        let array_id = initial.cells.instance.clone();
        let SemanticLookup::Found(run) = evaluator.evaluate_core(EvalPurpose::Check, &Root::Callable(instance.template.clone()),
            path, ready_inputs(&[input]), &mut ids, Memory::default(), PlaceObservations::default(),
            &mut NoDemands, Some(&instance), None, Arc::from([]), None) else { panic!("ordinary call"); };
        let [returned] = run.returns.as_slice() else { panic!("one executable return"); };
        assert!(matches!(returned.outputs.as_slice(), [Value::SparseArray(a)] if a.cells.instance == array_id));
        assert_eq!(returned.observations.report_initial_reads(&array_id).count(), 0);
        let activation = run.root_call.as_ref().unwrap().activation.id();
        for ordinal in 0..3 {
            let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
            let result = evaluator.verify_direct_root_proof(&run, &owner, activation, &mut ids);
            if ordinal < 2 {
                assert!(matches!(&result, Ok(Some(d)) if d.dependencies().is_empty()), "proof {ordinal}: {result:?}");
            } else {
                assert!(matches!(result, Err(crate::PreparedProofFailure::Step(ref s))
                    if s.span == owner.binding().plan.as_ref().unwrap().steps[0].span &&
                        s.reason == crate::proof_kernel::ProofFailureKind::Goal(RootProofReadFailure::Inconclusive)), "{result:?}");
            }
        }
        assert_eq!(returned.observations.report_initial_reads(&array_id).count(), 0);
    }

    #[test]
    fn old_scalar_dereference_uses_each_activations_entry_store_after_an_actual_write() {
        check_old_entry_expressions(false);
    }

    #[test]
    fn old_scalar_composition_observes_entry_and_checks_partial_division_only_when_demanded() {
        check_old_entry_expressions(true);
    }

    fn check_old_entry_expressions(composed: bool) {
        use super::super::proof_root::RootProofReadFailure;
        use crate::proof_kernel::ProofFailureKind;
        let source = SourceIdentity::new("p".into(), "pkg".into(), "before.w".into(), "r1".into());
        let script = r#"%%start
            u8(*!u8) paint = fn(p) { *p = 11; *p };
            proof seven for paint(p) -> (out) ensures (out == *p) {
                core.show(core.old(*p) == 7);
            }
            proof unchanged for paint(p) -> (out) ensures (out == *p) {
                core.show(core.old(*p) == *p);
            }
            proof dead for paint(p) -> (out) ensures (out == *p) {
                core.show(true || core.old(core.div_trunc<u8>(1, 0)) == 0);
            }
            proof demanded for paint(p) -> (out) ensures (out == *p) {
                core.show(core.old(core.div_trunc<u8>(1, 0)) == 0);
            }
        %%end"#;
        let script = if composed { script.replace("%%end", r#"
            proof divided for paint(p) -> (out) ensures (out == *p) {
                core.show(core.old(core.div_trunc<u8>(*p, 2) == 3));
            }
            proof guarded for paint(p) -> (out) ensures (out == *p) {
                core.show(core.old(*p == 7 || core.div_trunc<u8>(*p, 0) == 0));
            }
            %%end"#) } else { script.into() };
        let parsed = parse_source(source.clone(), script, &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "paint".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed paint"); };
        let instance = body.template_id().unwrap().instance(vec![]).unwrap();
        let mut evaluator = PreparedExecution::new(&prepared);
        let mut ids = EvaluationIds::default();
        let mut memory = Memory::default();
        let cell = memory.reserve(&mut ids);
        let mut previous = None;
        for initial in [7, 11] {
            assert!(memory.write(&mut ids, &cell, Value::Integer(Term::constant(initial))));
            let SemanticLookup::Found(run) = evaluator.evaluate_core(EvalPurpose::Check,
                &Root::Callable(instance.template.clone()), PathCondition::default(),
                ready_inputs(&[Value::Place(SymbolicPlace::Cell(cell.clone()))]), &mut ids, memory.clone(),
                PlaceObservations::default(), &mut NoDemands, Some(&instance), None, Arc::from([]), None)
                else { panic!("actual call"); };
            let [ret] = run.returns.as_slice() else { panic!("one return"); };
            assert!(matches!(&ret.outputs[..], [Value::Integer(t)] if t == &Term::constant(11)));
            let activation = &run.root_call.as_ref().unwrap().activation;
            assert!(matches!(activation.entry_memory().observe(&cell).unwrap().state,
                CellState::Initialized(Value::Integer(t)) if t == &Term::constant(initial)));
            assert!(matches!(ret.memory.observe(&cell).unwrap().state,
                CellState::Initialized(Value::Integer(t)) if t == &Term::constant(11)));
            let cases = if composed { vec![(4, initial == 7), (5, initial == 7)] }
                else { vec![(0, initial == 7), (1, initial == 11), (2, true), (3, false)] };
            for (ordinal, verified) in cases {
                let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
                let result = evaluator.verify_direct_root_proof(&run, &owner, activation.id(), &mut ids);
                if verified {
                    assert!(matches!(&result, Ok(Some(d)) if d.dependencies().is_empty()), "proof {ordinal}: {result:?}");
                } else {
                    assert!(matches!(&result, Err(crate::PreparedProofFailure::Step(step))
                        if step.span == owner.binding().plan.as_ref().unwrap().steps[0].span
                        && step.reason == ProofFailureKind::Goal(RootProofReadFailure::Inconclusive)), "proof {ordinal}: {result:?}");
                }
                if let Some(earlier) = &previous {
                    assert!(matches!(evaluator.verify_direct_root_proof(&run, &owner, earlier, &mut ids),
                        Err(crate::PreparedProofFailure::OpenSymbolicPartition)));
                }
            }
            previous = Some(activation.id().clone());
        }
    }

    #[test]
    fn prepared_proof_term_reads_its_exact_root_return_without_reentering_callable() {
        let source = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
        let id = SemanticBodyId { module: (&source).into(), name: "identity".into() };
        let parsed = parse_source(source.clone(), r#"%%start
generic T;
T(T) identity = fn(n) { n };
proof reflexive for identity(input) -> (out) where (input == input) ensures (input == out) {}
proof contradictory for identity(input) -> (out) ensures (input != out) {}
proof universal for identity(input) -> (out)
forall (T arbitrary where arbitrary == input)
ensures (arbitrary == out) {}
proof uncovered for identity(input) -> (out)
forall (T arbitrary)
ensures (arbitrary == out) {}
proof emptyDomain for identity(input) -> (out)
forall (T arbitrary where false)
ensures (false) {}

%%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("Prepare failed: {:?}", error.diagnostics));
        let SemanticLookup::Found(crate::SemanticFact::CallableTemplates(templates)) =
            prepared.semantic_queries().read(SemanticQuery::CallableTemplates(id))
            else { panic!("missing callable"); };
        let [template] = templates.as_slice() else { panic!("one template"); };
        let instance = template.instance(vec![SemanticType::Primitive(SemanticPrimitive::U16)]).unwrap();
        let owner = prepared.materialize_proof_instance(0, &instance).unwrap();
        let term = owner.binding().plan.as_ref().unwrap().conclusion;
        let mut evaluator = PreparedExecution::new(&prepared);
        let mut ids = EvaluationIds::default();
        let args = [Value::Integer(Term::constant(17))];
        let start = |evaluator: &mut PreparedExecution<'_>, ids: &mut EvaluationIds| {
            let SemanticLookup::Found(run) = evaluator.evaluate_core(
                EvalPurpose::Check, &Root::Callable(template.clone()), PathCondition::default(),
                ready_inputs(&args), ids, Memory::default(), PlaceObservations::default(),
                &mut NoDemands, Some(&instance), None, Arc::from([]), None,
            ) else { panic!("missing executable root"); };
            run
        };
        let run = start(&mut evaluator, &mut ids);
        let other = start(&mut evaluator, &mut ids);
        let activation = run.root_call.as_ref().unwrap().activation.id();
        let other_activation = other.root_call.as_ref().unwrap().activation.id();
        let SemanticLookup::Found(read) = evaluator.partition_root_proof_term(
            &run, &owner, activation, 0, term, crate::ProofReadPhase::CallReturn, &mut ids,
        ) else { panic!("missing proof-term partition"); };
        assert!(matches!(read.entry_root, Root::InstantiatedProofTerm { .. }));
        assert!(read.calls.is_empty() && read.pending.is_empty() && read.observation_effects.is_empty());
        let [outcome] = read.returns.as_slice() else { panic!("one proof-term result"); };
        let [Value::Bool(result)] = outcome.outputs.as_slice() else { panic!("boolean proof term"); };
        assert!(!outcome.path.refine(result, true).is_empty());
        assert!(outcome.path.refine(result, false).is_empty());
        let entry = owner.binding().plan.as_ref().unwrap().applicability.unwrap();
        let SemanticLookup::Found(entry_read) = evaluator.partition_root_proof_term(
            &run, &owner, activation, 0, entry, crate::ProofReadPhase::CallEntry, &mut ids,
        ) else { panic!("missing entry-domain partition"); };
        let [entry_outcome] = entry_read.returns.as_slice() else { panic!("one entry result"); };
        let [Value::Bool(entry_result)] = entry_outcome.outputs.as_slice() else { panic!("boolean entry term"); };
        assert!(entry_outcome.path.refine(entry_result, false).is_empty());
        assert!(matches!(evaluator.verify_direct_root_proof(&run, &owner, activation, &mut ids),
            Ok(Some(verified)) if verified.dependencies().is_empty()));
        let opposite = prepared.materialize_proof_instance(1, &instance).unwrap();
        assert!(matches!(evaluator.verify_direct_root_proof(&run, &opposite, activation, &mut ids),
            Err(crate::PreparedProofFailure::Step(_))));
        let universal = prepared.materialize_proof_instance(2, &instance).unwrap();
        assert!(matches!(evaluator.verify_direct_root_proof(&run, &universal, activation, &mut ids),
            Ok(Some(_))));
        let uncovered = prepared.materialize_proof_instance(3, &instance).unwrap();
        assert!(matches!(evaluator.verify_direct_root_proof(&run, &uncovered, activation, &mut ids),
            Err(crate::PreparedProofFailure::Step(_))));
        let empty = prepared.materialize_proof_instance(4, &instance).unwrap();
        assert!(matches!(evaluator.verify_direct_root_proof(&run, &empty, activation, &mut ids),
            Ok(None)));
        assert!(matches!(evaluator.verify_direct_root_proof(&run, &owner, other_activation, &mut ids),
            Err(crate::PreparedProofFailure::OpenSymbolicPartition)));
        for (activation, row, phase) in [
            (other_activation, 0, crate::ProofReadPhase::CallReturn),
            (activation, 1, crate::ProofReadPhase::CallReturn),
            (activation, 0, crate::ProofReadPhase::CallEntry),
        ] {
            assert!(matches!(evaluator.partition_root_proof_term(
                &run, &owner, activation, row, term, phase, &mut ids,
            ), SemanticLookup::Unavailable));
        }
    }

    #[test]
    fn direct_witness_binds_each_supplied_value_to_its_own_return_partition() {
        use super::super::proof_root::RootProofReadFailure as Failure;
        use crate::proof_kernel::ProofFailureKind;
        let source = SourceIdentity::new("project".into(), "p".into(), "root_witness.w".into(), "r1".into());
        let id = SemanticBodyId { module: (&source).into(), name: "observed".into() };
        let parsed = parse_source(source.clone(), r#"%%start
generic T;
bool(T) observed = fn(_) { true };
proof chosen for observed(input) -> (out) forall (bool flag)
ensures (exists (bool w where w == flag) { w == flag }) {
    core.witness(if (flag) { out } else { false });
}
proof domainFails for observed(input) -> (out) forall (bool flag)
ensures (exists (bool w where w) { true }) { core.witness(flag); }
proof predicateFails for observed(input) -> (out) forall (bool flag)
ensures (exists (bool w where true) { w }) { core.witness(flag); }
proof noWhere for observed(input) -> (out)
ensures (exists (bool w) { w == out }) { core.witness(out); }
proof neverApplies for observed(input) -> (out) where (false)
ensures (exists (bool w) { false }) { core.witness(out); }
proof openValue for observed(input) -> (out) forall (bool flag)
ensures (exists (u8 w) { true }) {
    core.witness(if (flag) { core.sub_wrapping<u8>(1, 1) } else { core.div_trunc<u8>(1, 0) });
}
%%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("Prepare: {:?}", error.diagnostics));
        let SemanticLookup::Found(crate::SemanticFact::CallableTemplates(templates)) =
            prepared.semantic_queries().read(SemanticQuery::CallableTemplates(id)) else { panic!("callable"); };
        let [template] = templates.as_slice() else { panic!("one template"); };
        let instance = template.instance(vec![SemanticType::Primitive(SemanticPrimitive::U16)]).unwrap();
        let mut evaluator = PreparedExecution::new(&prepared);
        let mut ids = EvaluationIds::default();
        let start = |evaluator: &mut PreparedExecution<'_>, ids: &mut EvaluationIds| {
            let SemanticLookup::Found(run) = evaluator.evaluate_core(
                EvalPurpose::Check, &Root::Callable(template.clone()), PathCondition::default(),
                ready_inputs(&[Value::Integer(Term::constant(17))]), ids, Memory::default(),
                PlaceObservations::default(), &mut NoDemands, Some(&instance), None, Arc::from([]), None,
            ) else { panic!("root"); };
            run
        };
        let run = start(&mut evaluator, &mut ids);
        let other = start(&mut evaluator, &mut ids);
        let activation = run.root_call.as_ref().unwrap().activation.id();
        let mut verify = |ordinal, activation: &ActivationId| {
            let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
            evaluator.verify_direct_root_proof(&run, &owner, activation, &mut ids)
        };
        for ordinal in [0, 3] { assert!(matches!(verify(ordinal, activation), Ok(Some(_)))); }
        for (ordinal, expected) in [
            (1, Failure::WitnessDomainNotEstablished), (2, Failure::WitnessPredicateNotEstablished),
            (5, Failure::Inconclusive),
        ] {
            let result = verify(ordinal, activation);
            assert!(matches!(&result, Err(crate::PreparedProofFailure::Step(step))
                if step.reason == ProofFailureKind::Goal(expected)), "{result:?}");
        }
        assert!(matches!(verify(4, activation), Ok(None)));
        assert!(matches!(verify(0, other.root_call.as_ref().unwrap().activation.id()),
            Err(crate::PreparedProofFailure::OpenSymbolicPartition)));
    }

    #[test]
    fn signed_witness_checks_both_distinct_executable_returns() {
        use super::super::proof_root::RootProofReadFailure;
        use crate::proof_kernel::ProofFailureKind;
        let source = SourceIdentity::new("project".into(), "p".into(), "two_returns.w".into(), "r1".into());
        let id = SemanticBodyId { module: (&source).into(), name: "choose".into() };
        let parsed = parse_source(source.clone(), r#"%%start
generic T;
i8(T, bool, i8, i8) choose = fn(_, flag, neg, pos) {
    if (flag) { neg } else { pos }
};
proof perReturn for choose(tag, flag, neg, pos) -> (out)
ensures (exists (i8 w where w == out) { (w < 0) == flag }) { core.witness(out); }
proof onlyNegative for choose(tag, flag, neg, pos) -> (out)
ensures (exists (i8 w where w == out) { (w < 0) == flag }) { core.witness(neg); }
proof onlyPositive for choose(tag, flag, neg, pos) -> (out)
ensures (exists (i8 w where w == out) { (w < 0) == flag }) { core.witness(pos); }
%%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("Prepare: {:?}", error.diagnostics));
        let SemanticLookup::Found(crate::SemanticFact::CallableTemplates(templates)) =
            prepared.semantic_queries().read(SemanticQuery::CallableTemplates(id)) else { panic!("choose"); };
        let [template] = templates.as_slice() else { panic!("one template"); };
        let instance = template.instance(vec![SemanticType::Primitive(SemanticPrimitive::U16)]).unwrap();
        let mut evaluator = PreparedExecution::new(&prepared);
        let mut ids = EvaluationIds::default();
        let flag = Value::input_bool(BooleanInput(83));
        let args = [Value::Integer(Term::constant(17)), flag.clone(),
            Value::Integer(Term::constant(-1)), Value::Integer(Term::constant(1))];
        let incoming = PathCondition::default();
        let SemanticLookup::Found(run) = evaluator.evaluate_core(
            EvalPurpose::Check, &Root::Callable(template.clone()), incoming.clone(), ready_inputs(&args),
            &mut ids, Memory::default(), PlaceObservations::default(), &mut NoDemands, Some(&instance),
            None, Arc::from([]), None,
        ) else { panic!("missing executable partition"); };
        assert!(run.pending.is_empty() && run.deferred_cycles.is_empty() && run.conditional_returns.is_empty());
        assert_eq!(run.returns.len(), 2);
        assert!(incoming.uncovered_by(run.returns.iter().map(|row| &row.path)).is_empty());
        let activation = run.root_call.as_ref().unwrap().activation.id();
        let mut signs = Vec::new();
        for index in 0..run.returns.len() {
            let row = run.root_return(index).unwrap();
            assert_eq!(&row.activation, activation);
            let expected = match row.path.fact(flag.as_bool().unwrap()) {
                ConditionFact::AlwaysTrue => -1,
                ConditionFact::AlwaysFalse => 1,
                _ => panic!("the return path did not decide its selector"),
            };
            assert!(matches!(row.outputs.as_slice(), [Value::Integer(term)] if term == &Term::constant(expected)));
            signs.push(expected);
        }
        signs.sort_unstable();
        assert_eq!(signs, [-1, 1]);
        let mut verify = |ordinal| {
            let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
            evaluator.verify_direct_root_proof(&run, &owner, activation, &mut ids)
        };
        let correct = verify(0);
        assert!(matches!(correct, Ok(Some(_))), "{correct:?}");
        for wrong in [1, 2] {
            let result = verify(wrong);
            assert!(matches!(&result, Err(crate::PreparedProofFailure::Step(step))
                if step.reason == ProofFailureKind::Goal(RootProofReadFailure::WitnessDomainNotEstablished)),
                "witness {wrong}: {result:?}");
        }
    }

    #[test]
    fn prove_measure_reads_actual_caller_and_child_entries_without_rerunning_either() {
        let source = SourceIdentity::new("project".into(), "p".into(), "measure.w".into(), "r1".into());
        let id = SemanticBodyId { module: (&source).into(), name: "walk".into() };
        let parsed = parse_source(source.clone(), r#"%%start
generic T;
u8(T, u8, u8, bool) walk = fn(value, level, invariant, flag) {
    if (level == 0) { 7 } else {
        walk<T>(value, if (level > 1) { level } else { 0 }, invariant, flag)
    }
};
proof measure for walk(input, level, invariant, flag) -> (out) ensures (out == 7)
decreases (if (flag) { invariant } else { core.sub_wrapping<u8>(invariant, invariant) }, level) {}
%%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("Prepare failed: {:?}", error.diagnostics));
        let SemanticLookup::Found(crate::SemanticFact::CallableTemplates(templates)) =
            prepared.semantic_queries().read(SemanticQuery::CallableTemplates(id))
            else { panic!("missing callable"); };
        let [template] = templates.as_slice() else { panic!("one template"); };
        let instance = template.instance(vec![SemanticType::Primitive(SemanticPrimitive::U16)]).unwrap();
        let owner = prepared.materialize_proof_instance(0, &instance).unwrap();
        let mut evaluator = PreparedExecution::new(&prepared);
        let mut ids = EvaluationIds::default();
        let start = |evaluator: &mut PreparedExecution<'_>, level, ids: &mut EvaluationIds| {
            let arguments = [Value::Integer(Term::constant(17)), Value::Integer(Term::constant(level)),
                Value::Integer(Term::constant(9)), Value::input_bool(BooleanInput(0))];
            let SemanticLookup::Found(run) = evaluator.evaluate_core(
                EvalPurpose::Check, &Root::Callable(template.clone()), PathCondition::default(),
                ready_inputs(&arguments), ids, Memory::default(), PlaceObservations::default(),
                &mut NoDemands, Some(&instance), None, Arc::from([]), None,
            ) else { panic!("missing executable root"); };
            run
        };
        let run = start(&mut evaluator, 1, &mut ids);
        let parent = run.root_call.as_ref().unwrap().activation.id();
        let [call] = run.deferred_cycles.as_slice() else { panic!("one deferred recursive call"); };
        let occurrence = call.occurrence;
        let child = call.activation.id();
        let SemanticLookup::Found((left, right)) = evaluator.partition_deferred_root_decrease(
            &run, &owner, parent, child, 0, occurrence, 0, &mut ids,
        ) else { panic!("missing split prefix"); };
        assert_eq!(left.returns.len(), 2);
        assert_eq!(right.returns.len(), 2);
        let SemanticLookup::Found((current, next)) = evaluator.partition_deferred_root_decrease(
            &run, &owner, parent, child, 0, occurrence, 1, &mut ids,
        ) else { panic!("missing measure partitions"); };
        for (partition, expected) in [(current, 1), (next, 0)] {
            assert!(partition.calls.is_empty() && partition.pending.is_empty());
            let [row] = partition.returns.as_slice() else { panic!("one measured row"); };
            assert!(matches!(row.outputs.as_slice(), [Value::Integer(value)] if value == &Term::constant(expected)));
        }
        assert!(matches!(evaluator.partition_deferred_root_decrease(
            &run, &owner, parent, child, 0, occurrence + 1, 0, &mut ids,
        ), SemanticLookup::Unavailable));
        assert!(matches!(evaluator.partition_deferred_root_decrease(
            &run, &owner, parent, child, 1, occurrence, 0, &mut ids,
        ), SemanticLookup::Unavailable));

        use crate::proof_kernel::{InductionMeasureFailure, ProofAuthority, ProofAuthorityError, ProofContext};
        use super::super::proof_root::ConcreteProofDeclaration;
        let mut authority = ProofAuthority::default();
        let declaration = ConcreteProofDeclaration::from_prepared(&owner).unwrap();
        assert!(matches!(evaluator.check_deferred_root_descent(
            &authority, &run, &owner, parent, child, 0, occurrence, &mut ids,
        ), Err(ProofAuthorityError::NotVerifyingCurrentProof)));
        let context = ProofContext { declaration: declaration.clone(), observation: parent.clone() };
        assert!(matches!(authority.verify(context.clone(), |active| {
            assert!(evaluator.check_deferred_root_descent(
                active, &run, &owner, parent, child, 0, occurrence, &mut ids,
            ).is_ok());
            Err(())
        }), Err(ProofAuthorityError::Derivation(()))));
        assert!(authority.verified(&context).unwrap().is_none());

        let repeated = start(&mut evaluator, 2, &mut ids);
        let parent = repeated.root_call.as_ref().unwrap().activation.id();
        let [child] = repeated.deferred_cycles.as_slice() else { panic!("one deferred repeated call"); };
        let context = ProofContext { declaration, observation: parent.clone() };
        assert!(matches!(authority.verify(context.clone(), |active| {
            let result = evaluator.check_deferred_root_descent(
                active, &repeated, &owner, parent, child.activation.id(), 0, child.occurrence, &mut ids,
            );
            assert!(matches!(result,
                Err(ProofAuthorityError::Derivation(InductionMeasureFailure::Nondecreasing(path)))
                    if child.activation.entry_path.covers(&path)));
            Err(())
        }), Err(ProofAuthorityError::Derivation(()))));
        assert!(authority.verified(&context).unwrap().is_none());

    }

    #[test]
    fn lexicographic_descent_does_not_conflate_total_suffixes_with_partial_operations() {
        use crate::proof_kernel::{InductionMeasureFailure, ProofAuthority, ProofAuthorityError, ProofContext};
        use super::super::proof_root::{ConcreteProofDeclaration, RootMeasureFailure};
        let source = SourceIdentity::new("project".into(), "p".into(), "lex_suffix.w".into(), "r1".into());
        let id = SemanticBodyId { module: (&source).into(), name: "walk".into() };
        let parsed = parse_source(source.clone(), r#"%%start
generic T;
u8(T,u8,u8,u8,u8) walk = fn(tag,n,a,b,c) {
    if (n == 0) { 7 } else { walk<T>(tag,0,b,c,a) }
};
proof productStrict for walk(tag,n,a,b,c) -> (out) ensures (out == 7)
decreases (n, core.mul_wrapping<u8>(a,b)) { core.use(productStrict(tag,0,b,c,a)); }
proof productEqual for walk(tag,n,a,b,c) -> (out) ensures (out == 7)
decreases (core.sub_wrapping<u8>(n,n), core.mul_wrapping<u8>(a,b)) { core.use(productEqual(tag,0,b,c,a)); }
proof invalidSuffix for walk(tag,n,a,b,c) -> (out) ensures (out == 7)
decreases (n, core.div_trunc<u8>(a,0)) { core.use(invalidSuffix(tag,0,b,c,a)); }
proof xorStrict for walk(tag,n,a,b,c) -> (out) ensures (out == 7)
decreases (n, a ^ b) { core.use(xorStrict(tag,0,b,c,a)); }
proof xorEqual for walk(tag,n,a,b,c) -> (out) ensures (out == 7)
decreases (core.sub_wrapping<u8>(n,n), a ^ b) { core.use(xorEqual(tag,0,b,c,a)); }
proof nestedPartial for walk(tag,n,a,b,c) -> (out) ensures (out == 7)
decreases (n, core.div_trunc<u8>(a ^ b,0)) { core.use(nestedPartial(tag,0,b,c,a)); }
%%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("Prepare: {:?}", error.diagnostics));
        let SemanticLookup::Found(crate::SemanticFact::CallableTemplates(templates)) =
            prepared.semantic_queries().read(SemanticQuery::CallableTemplates(id)) else { panic!("walk"); };
        let [template] = templates.as_slice() else { panic!("one template"); };
        let instance = template.instance(vec![SemanticType::Primitive(SemanticPrimitive::U16)]).unwrap();
        let mut evaluator = PreparedExecution::new(&prepared);
        let mut ids = EvaluationIds::default();
        let byte = SemanticType::Primitive(SemanticPrimitive::U8);
        let (path, a) = fresh_typed(&byte, &PathCondition::default(), &mut ids).unwrap();
        let (path, b) = fresh_typed(&byte, &path, &mut ids).unwrap();
        let (path, c) = fresh_typed(&byte, &path, &mut ids).unwrap();
        let args = [Value::Integer(Term::constant(17)), Value::Integer(Term::constant(1)), a,b,c];
        let SemanticLookup::Found(run) = evaluator.evaluate_core(
            EvalPurpose::Check, &Root::Callable(template.clone()), path, ready_inputs(&args), &mut ids,
            Memory::default(), PlaceObservations::default(), &mut NoDemands,
            Some(&instance), None, Arc::from([]), None,
        ) else { panic!("ordinary root"); };
        assert!(run.returns.is_empty() && run.call_returns.is_empty() && run.conditional_returns.is_empty());
        let parent = run.root_call.as_ref().unwrap().activation.id();
        let [cycle] = run.deferred_cycles.as_slice() else { panic!("one actual deferred edge"); };
        let mut check = |ordinal| {
            let owner = prepared.materialize_proof_instance(ordinal, &instance).unwrap();
            let context = ProofContext {
                declaration: ConcreteProofDeclaration::from_prepared(&owner).unwrap(), observation: parent.clone(),
            };
            let mut authority = ProofAuthority::default();
            let mut observed = None;
            assert!(matches!(authority.verify(context.clone(), |active| {
                observed = Some(evaluator.check_deferred_root_descent(
                    active, &run, &owner, parent, cycle.activation.id(), 0, cycle.occurrence, &mut ids,
                ));
                Err(())
            }), Err(ProofAuthorityError::Derivation(()))));
            assert!(authority.verified(&context).unwrap().is_none());
            observed.unwrap()
        };
        let strict_product = check(0);
        let equal_product = check(1);
        let partial_division = check(2);
        let strict_xor = check(3);
        let equal_xor = check(4);
        let nested_partial = check(5);
        assert!(strict_product.is_ok()
            && matches!(equal_product, Err(ProofAuthorityError::Derivation(InductionMeasureFailure::Open)))
            && matches!(partial_division, Err(ProofAuthorityError::Derivation(InductionMeasureFailure::Observation(
                RootMeasureFailure::OpenCoordinate))))
            && strict_xor.is_ok()
            && matches!(equal_xor, Err(ProofAuthorityError::Derivation(InductionMeasureFailure::Open)))
            && matches!(nested_partial, Err(ProofAuthorityError::Derivation(InductionMeasureFailure::Observation(
                RootMeasureFailure::OpenCoordinate)))),
            "strict product={strict_product:?}; equal products={equal_product:?}; partial division={partial_division:?}; strict xor={strict_xor:?}; equal xor={equal_xor:?}; nested partial={nested_partial:?}");
    }

    #[test]
    fn a_child_outside_the_proof_domain_is_distinct_from_an_unresolved_where() {
        use crate::proof_kernel::{InductionMeasureFailure, ProofAuthority, ProofAuthorityError, ProofContext, ProofUse};
        use super::super::proof_root::{ConcreteProofDeclaration, RootMeasureAuthorityFailure, RootMeasureFailure};
        struct Probe {
            owners: Vec<Arc<crate::PreparedProofInstance>>,
            results: Vec<Result<(), RootMeasureAuthorityFailure>>,
        }
        impl RegionInputs for Probe {
            fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
                -> Option<Vec<RegionInputOutcome>> { None }

            fn conditional_cycle(&mut self, evaluator: &mut PreparedExecution<'_>, run: &ExecutionPartition,
                cycle: &DeferredCycle, seed: &ConditionalReturnSeed, ids: &mut EvaluationIds,
            ) -> Option<Vec<ReturnFacts>> {
                let index = run.deferred_cycles.len().checked_sub(1)?;
                let parent = run.root_call.as_ref()?.activation.id();
                assert!(seed.matches(run, index, cycle));
                for owner in &self.owners {
                    let context = ProofContext {
                        declaration: ConcreteProofDeclaration::from_prepared(owner)?, observation: parent.clone(),
                    };
                    let mut authority = ProofAuthority::default();
                    let probe = authority.verify_returning_induction(context.clone(), |active| {
                        evaluator.check_deferred_root_descent(active, run, owner, parent,
                            cycle.activation.id(), index, cycle.occurrence, ids).expect("valid strict edge");
                        self.results.push(evaluator.authorize_deferred_root_self_use(
                            active, run, owner, index, 0, seed, ids,
                        ).map(|usage| {
                            let ProofUse::Induction(hypothesis) = usage else { panic!("not a local hypothesis"); };
                            let assumption = hypothesis.into_returning_assumption();
                            assert_eq!(&assumption.activation, cycle.activation.id());
                            assert!(!assumption.rows.is_empty());
                        }));
                        Ok::<_, ()>(None)
                    });
                    assert!(matches!(probe, Ok(None)));
                    assert!(authority.verified(&context).unwrap().is_none());
                }
                None // Probe only: not even a conditioned continuation is scheduled.
            }
        }
        let source = SourceIdentity::new("project".into(), "p".into(), "where_edge.w".into(), "r1".into());
        let id = SemanticBodyId { module: (&source).into(), name: "walk".into() };
        let parsed = parse_source(source.clone(), r#"%%start
generic T;
u8(T,u8,bool) walk = fn(tag,n,flag) { if (n == 0) { 7 } else { walk<T>(tag,0,flag) } };
proof inside for walk(tag,n,flag) -> (out) where (n <= 1) ensures (out == 7) decreases (n) { core.use(inside(tag,0,flag)); }
proof outside for walk(tag,n,flag) -> (out) where (n == 1) ensures (out == 7) decreases (n) { core.use(outside(tag,0,flag)); }
proof partial for walk(tag,n,flag) -> (out) where (core.div_trunc<u8>(1,n) == 1) ensures (out == 7) decreases (n) { core.use(partial(tag,0,flag)); }
proof split for walk(tag,n,flag) -> (out) where (if (flag) { true } else { core.div_trunc<u8>(1,n) == 1 })
ensures (out == 7) decreases (n) { core.use(split(tag,0,flag)); }
%%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("Prepare: {:?}", error.diagnostics));
        let SemanticLookup::Found(crate::SemanticFact::CallableTemplates(templates)) =
            prepared.semantic_queries().read(SemanticQuery::CallableTemplates(id)) else { panic!("walk"); };
        let [template] = templates.as_slice() else { panic!("one template"); };
        let instance = template.instance(vec![SemanticType::Primitive(SemanticPrimitive::U16)]).unwrap();
        let mut probe = Probe { owners: (0..4).map(|i| prepared.materialize_proof_instance(i, &instance).unwrap()).collect(),
            results: Vec::new() };
        let mut evaluator = PreparedExecution::new(&prepared);
        let mut ids = EvaluationIds::default();
        let args = [Value::Integer(Term::constant(17)), Value::Integer(Term::constant(1)), Value::input_bool(BooleanInput(43))];
        let SemanticLookup::Found(ordinary) = evaluator.evaluate_core(EvalPurpose::Check, &Root::Callable(template.clone()),
            PathCondition::default(), ready_inputs(&args), &mut ids, Memory::default(), PlaceObservations::default(),
            &mut NoDemands, Some(&instance), None, Arc::from([]), None) else { panic!("ordinary root"); };
        assert!(ordinary.returns.is_empty() && ordinary.call_returns.is_empty() && ordinary.conditional_returns.is_empty());
        let SemanticLookup::Found(conditioned) = evaluator.partition_proof_context_instance(
            &ordinary, &instance, PathCondition::default(), ready_inputs(&args), &Memory::default(),
            &PlaceObservations::default(), &mut ids, &mut probe,
        ) else { panic!("conditioned root"); };
        assert!(conditioned.is_proof_conditioned() && conditioned.returns.is_empty()
            && conditioned.call_returns.is_empty() && conditioned.conditional_returns.is_empty());
        assert!(matches!(probe.results.as_slice(), [
            Ok(()), Err(ProofAuthorityError::OutsideApplicability),
            Err(ProofAuthorityError::Derivation(InductionMeasureFailure::Observation(RootMeasureFailure::OpenCoordinate))),
            Err(ProofAuthorityError::Derivation(InductionMeasureFailure::Observation(RootMeasureFailure::OpenCoordinate))),
        ]), "where true/false/partial/true-plus-partial: {:?}", probe.results);
    }

    #[test]
    fn conditioned_self_use_requires_exact_citation_and_constrains_only_the_child_seed() {
        use crate::proof_kernel::{ProofAuthority, ProofAuthorityError, ProofContext, ProofUse};
        use super::super::proof_root::ConcreteProofDeclaration;
        use super::super::proof_root::RootMeasureAuthorityFailure;

        struct ObserveCitation<'a> {
            proof: &'a crate::PreparedProofInstance,
            accepted: bool,
        }
        impl RegionInputs for ObserveCitation<'_> {
            fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
                -> Option<Vec<RegionInputOutcome>> { None }

            fn conditional_cycle(
                &mut self, evaluator: &mut PreparedExecution<'_>, execution: &ExecutionPartition,
                cycle: &DeferredCycle, seed: &ConditionalReturnSeed, ids: &mut EvaluationIds,
            ) -> Option<Vec<ReturnFacts>> {
                let parent = &execution.root_call.as_ref()?.activation;
                let index = execution.deferred_cycles.len().checked_sub(1)?;
                assert!(!seed.matches(execution, index + 1, cycle));
                let mut authority = ProofAuthority::default();
                assert!(matches!(evaluator.authorize_deferred_root_self_use(
                    &authority, execution, self.proof, index, 0, seed, ids,
                ), Err(ProofAuthorityError::NotVerifyingCurrentProof)));
                let context = ProofContext {
                    declaration: ConcreteProofDeclaration::from_prepared(self.proof)?,
                    observation: parent.id().clone(),
                };
                // This harness checks only the local hypothesis. It never
                // claims a complete derivation or installs a proof summary.
                let mut facts = None;
                let probe: Result<_, ProofAuthorityError<RootMeasureAuthorityFailure>> =
                    authority.verify_returning_induction(context.clone(), |active| {
                        assert!(evaluator.authorize_deferred_root_self_use(
                            active, execution, self.proof, index, 1, seed, ids,
                        ).is_err());
                        assert!(evaluator.authorize_deferred_root_self_use(
                            active, execution, self.proof, index, 2, seed, ids,
                        ).is_err(), "a read of the still-absent parent output cannot justify the child");
                        let result = evaluator.authorize_deferred_root_self_use(
                            active, execution, self.proof, index, 0, seed, ids,
                        )?;
                        let ProofUse::Induction(hypothesis) = result else { panic!("not a local hypothesis"); };
                        let returning = hypothesis.into_returning_assumption();
                        assert_eq!(&returning.activation, cycle.activation.id());
                        facts = Some(returning.rows);
                        Ok(None)
                    });
                assert!(matches!(probe, Ok(None)), "{probe:?}");
                assert!(authority.verified(&context).ok()?.is_none());
                self.accepted = true;
                facts
            }
        }

        let source = SourceIdentity::new("project".into(), "p".into(), "cite.w".into(), "r1".into());
        let id = SemanticBodyId { module: (&source).into(), name: "walk".into() };
        let parsed = parse_source(source.clone(), r#"%%start
generic T;
u8(T, u8) walk = fn(value, level) {
    if (level == 0) { 7 } else { walk<T>(value, 0) }
};
proof measure for walk(input, level) -> (out) ensures (out == 7) decreases (level) {
    core.use(measure(input, 0));
    core.use(measure(input, 1));
    core.use(measure(input, out));
}
%%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("Prepare failed: {:?}", error.diagnostics));
        let SemanticLookup::Found(crate::SemanticFact::CallableTemplates(templates)) =
            prepared.semantic_queries().read(SemanticQuery::CallableTemplates(id))
            else { panic!("missing callable"); };
        let [template] = templates.as_slice() else { panic!("one template"); };
        let instance = template.instance(vec![SemanticType::Primitive(SemanticPrimitive::U16)]).unwrap();
        let owner = prepared.materialize_proof_instance(0, &instance).unwrap();
        assert_eq!(owner.binding().uses.len(), 3);
        let mut evaluator = PreparedExecution::new(&prepared);
        let mut ids = EvaluationIds::default();
        let arguments = [Value::Integer(Term::constant(17)), Value::Integer(Term::constant(1))];
        let SemanticLookup::Found(ordinary) = evaluator.evaluate_core(
            EvalPurpose::Check, &Root::Callable(template.clone()), PathCondition::default(),
            ready_inputs(&arguments), &mut ids, Memory::default(), PlaceObservations::default(),
            &mut NoDemands, Some(&instance), None, Arc::from([]), None,
        ) else { panic!("missing ordinary root"); };
        assert!(ordinary.call_returns.is_empty() && ordinary.conditional_returns.is_empty());
        let mut resolver = ObserveCitation { proof: &owner, accepted: false };
        let SemanticLookup::Found(conditioned) = evaluator.partition_proof_context_instance(
            &ordinary, &instance, PathCondition::default(), ready_inputs(&arguments),
            &Memory::default(), &PlaceObservations::default(), &mut ids, &mut resolver,
        ) else { panic!("missing conditioned root"); };
        assert!(resolver.accepted && conditioned.is_proof_conditioned());
        assert!(conditioned.call_returns.is_empty());
        let [outcome] = conditioned.conditional_returns.as_slice() else { panic!("one conditional child"); };
        let [output] = outcome.outcome.outputs.as_slice() else { panic!("one conditional result"); };
        assert!(outcome.outcome.path.same_observed_value(output, &Value::Integer(Term::constant(7))));
    }

    #[test]
    fn closure_demands_the_same_captured_value_only_at_first_actual_read() {
        #[derive(Default)]
        struct DeferredReads(usize);
        impl RegionInputs for DeferredReads {
            fn demand(&mut self, _: &mut PreparedExecution<'_>, demand: RegionDemand<'_>, _: &mut EvaluationIds)
                -> Option<Vec<RegionInputOutcome>> {
                assert_eq!(demand.input, 49);
                assert!(matches!(demand.root, Root::Closure { .. }));
                self.0 += 1;
                Some(vec![RegionInputOutcome { value: Value::Integer(Term::constant(6)),
                    path: demand.path.clone(), observations: demand.observations.clone() }])
            }
        }
        let source = SourceIdentity::new("p".into(), "fixture".into(), "main.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            u8(u8, bool) captured = fn(value, take) {
                u8() twice = fn { core.add_wrapping<u8>(value, value) };
                if (take) { twice() } else { 0 }
            };
        %%end"#.into(), &[]);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let body = SemanticBodyId { module: (&source).into(), name: "captured".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&body).result else { panic!("typed closure"); };
        let root: Root = body.template_id().unwrap().clone().into();
        let mut executor = PreparedExecution::new(&prepared);
        for (take, calls, expected) in [(false, 0, 0), (true, 1, 12)] {
            let mut host = DeferredReads::default();
            let args = Arc::from([RegionInput::Demand(49), RegionInput::Ready(Value::Bool(Condition::Constant(take)))]);
            let SemanticLookup::Found(run) = executor.partition_callable_with_inputs(&root, PathCondition::default(), args, &mut host)
                else { panic!("concrete root"); };
            assert!(run.pending.is_empty(), "closure did not lose its lexical input");
            assert_eq!(host.0, calls);
            let [returned] = run.returns.as_slice() else { panic!("one actual return"); };
            assert!(matches!(returned.outputs.as_slice(), [Value::Integer(value)] if value == &Term::constant(expected)));
        }
    }

    #[test]
    fn observed_scalar_identity_retains_float_bits_and_array_history() {
        let path = PathCondition::default();
        assert!(!path.same_observed_value(&Value::Float64(0), &Value::Float64((-0.0f64).to_bits())));
        let original = InitializedArray::from_values(vec![Value::Integer(Term::constant(10))]);
        assert!(path.same_observed_value(&Value::Array(original.clone()), &Value::Array(original.clone())));
        assert!(!path.same_observed_value(&Value::Array(original.clone()),
            &Value::Array(original.written(Term::constant(0), Value::Integer(Term::constant(10))))));
    }

    #[test]
    fn a_retired_region_field_cannot_reenter_the_known_parent_projection() {
        let path = PathCondition::default();
        let mut ids = EvaluationIds::default();
        let mut memory = Memory::default();
        let source = SourceIdentity::new("project".into(), "fixture".into(), "region-field-memory.w".into(), "r1".into());
        let owner = SemanticNominalId { module: (&source).into(), name: "Packet".into(),
            kind: super::super::super::SemanticNominalKind::Struct };
        let allocator = memory.reserve(&mut ids);
        let raw = memory.reserve(&mut ids);
        let record = memory.reserve(&mut ids);
        assert!(memory.write(&mut ids, &allocator, Value::Unit));
        let origin = super::super::state::RegionOrigin {
            cell: allocator.clone(), version: memory.observe(&allocator).unwrap().version.clone(), backing: None,
        };
        let region = memory.observe_region_member(&mut ids, Some(origin), false).unwrap();
        let byte = SemanticType::Primitive(SemanticPrimitive::U8);
        let field = Value::ReboundArray(Arc::new(ReboundArray {
            generation: ids.array_instance(), region: Some(region.clone()), extent: Term::constant(2).into(),
            element: byte, layout: super::super::super::ScalarLayout { size: 1, alignment: 1 },
            allocation: raw, address: super::super::RawByteAddress::zero(), release: None,
        }));
        let value = Value::Record(SymbolicRecord::ordinary(owner.clone(), BTreeMap::from([("bytes".to_owned(), field)])));
        assert!(memory.write(&mut ids, &record, value));
        let place = SymbolicPlace::Field { source: Box::new(SymbolicPlace::Cell(record)), owner, name: "bytes".into() };
        assert!(observed_aggregate_ancestor(&place, &path, &memory, &InitialArrays::default()).is_some());
        assert!(memory.begin_region_close(&region));
        assert!(observed_aggregate_ancestor(&place, &path, &memory, &InitialArrays::default()).is_none());
        assert!(memory.finish_region_close(&region));
        assert!(!observed_pointer_operand(&Value::Place(place), &memory));
    }

    #[test]
    fn a_checked_projected_address_keeps_its_original_backing_generation() {
        let mut ids = EvaluationIds::default();
        let mut memory = Memory::default();
        let storage = memory.reserve(&mut ids);
        let initial = memory.reserve(&mut ids);
        let replacement = memory.reserve(&mut ids);
        let ty = SemanticType::Array {
            element: Box::new(SemanticType::Primitive(SemanticPrimitive::U8)), length: 2,
        };
        let layout = super::super::super::ScalarLayout { size: 2, alignment: 1 };
        let mut attach = |memory: &mut Memory<Value>, allocation| {
            let object = BackedStorage {
                generation: ids.array_instance(), region: None, allocation, address: super::super::RawByteAddress::zero(),
                ty: ty.clone(), layout: layout.clone(), release: None,
            };
            assert!(memory.write(&mut ids, &storage, Value::BackedStorage(Arc::new(object))));
        };
        attach(&mut memory, initial.clone());
        let indexed = SymbolicPlace::Index {
            source: Box::new(SymbolicPlace::Cell(storage.clone())), index: Term::constant(1).into(),
        };
        let SymbolicPlace::Index { source, .. } = freeze_array_place(&indexed, &memory, true)
            else { panic!("preserve the original indexed projection"); };
        assert!(matches!(observe_place(&source, &memory), Some(Value::BackedStorage(object)) if object.allocation == initial));
        attach(&mut memory, replacement.clone());
        assert!(observe_place(&source, &memory).is_none());
        let SymbolicPlace::Index { source: fresh, .. } = freeze_array_place(&indexed, &memory, true)
            else { panic!("new projection"); };
        assert!(matches!(observe_place(&fresh, &memory), Some(Value::BackedStorage(object)) if object.allocation == replacement));
    }

    #[test]
    fn sparse_parent_requires_a_known_lane_on_the_entire_observed_path() {
        let path = PathCondition::default();
        let byte = SemanticType::Primitive(SemanticPrimitive::U8);
        let mut ids = EvaluationIds::default();
        let mut memory = Memory::default();
        let cell = memory.reserve(&mut ids);
        let instance = ids.array_instance();
        let element = SemanticType::Array { element: Box::new(byte.clone()), length: 1 };
        let mut array = SparseArray::unwritten(instance.clone(), element.clone(), Term::constant(2));
        let first = Value::Array(InitializedArray::from_values(vec![Value::Integer(Term::constant(7))]));
        array.cells = array.cells.written(Term::constant(0), first.clone());
        assert!(memory.write(&mut ids, &cell, Value::SparseArray(array)));
        let lane = |index| SymbolicPlace::Index { source: Box::new(SymbolicPlace::Cell(cell.clone())), index };
        assert!(observed_aggregate_ancestor(&lane(Term::constant(0).into()), &path, &memory, &InitialArrays::default())
            .is_some_and(|known| path.same_observed_value(&known, &first)));
        assert!(observed_aggregate_ancestor(&lane(Term::constant(1).into()), &path, &memory, &InitialArrays::default()).is_none());
        assert!(observed_aggregate_ancestor(&lane(Term::constant(2).into()), &path, &memory, &InitialArrays::default()).is_none());
        let initial_element = Value::Array(InitializedArray::from_values(vec![Value::Integer(Term::constant(19))]));
        let mut observed = |instance| InitialCells::empty(instance, element.clone()).observe_index_with(
            &mut ids, &path, &Term::constant(1).into(),
            |_, path, _| Some(vec![(path.clone(), initial_element.clone())]));
        let (mut observations, unresolved) = observed(instance.clone());
        assert!(unresolved.is_empty());
        let memo = observations.pop().unwrap().state;
        let initial = Arc::new(HashMap::from([(instance.clone(), memo)]));
        assert!(observed_aggregate_ancestor(&lane(Term::constant(1).into()), &path, &memory, &initial)
            .is_some_and(|known| path.same_observed_value(&known, &initial_element)));
        assert!(observed_aggregate_ancestor(&lane(Term::constant(0).into()), &path, &memory, &initial)
            .is_some_and(|known| path.same_observed_value(&known, &first)));
        let (path, index) = fresh_typed(&byte, &path, &mut ids).expect("typed coordinate");
        let index = ArrayIndex::observed(&path, &index).expect("integer coordinate");
        let inside = index.within(&path, &Term::constant(2)).unwrap();
        for inside in path.refine(&inside, true) {
            assert!(observed_aggregate_ancestor(&lane(index.clone()), &inside, &memory, &InitialArrays::default()).is_none());
        }
    }

    #[test]
    fn runtime_array_binder_extents_are_typed_without_allocating_elements() {
        let source = SourceIdentity::new("p".into(), "pkg".into(), "main.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), "%%start
%%end".into(), &[]);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut evaluator = PreparedExecution::new(&prepared);
        let ty = SemanticType::RuntimeArray { element: Box::new(SemanticType::Primitive(SemanticPrimitive::U8)) };
        let mut ids = EvaluationIds::default();
        let boundary = ids.input_boundary();
        let start = PathCondition::default();
        let [(path, binder)]: [(PathCondition, Value); 1] = evaluator.typed_value_partitions(&ty, &start, &mut ids).unwrap().try_into().unwrap();
        let Value::SparseArray(array) = &binder else { panic!("lazy runtime array"); };
        let extent = array.extent.bounds(&path);
        assert_eq!(extent.low, Some(0.into()));
        assert_eq!(extent.high, Some(u64::MAX.into()));
        let (projected, _) = PlaceObservations::default().project_quantified_input_out(&path, &binder, &boundary)
            .expect("the runtime extent belongs only to the binder");
        assert!(projected.covers(&start) && start.covers(&projected));
    }

    #[test]
    fn quantified_array_projection_removes_only_bound_memo() {
        let mut ids = EvaluationIds::default();
        let ty = SemanticType::Primitive(SemanticPrimitive::Bool);
        let ambient = ids.array_instance();
        let parent = InitialCells::empty(ambient.clone(), ty.clone());
        let boundary = ids.input_boundary();
        let bound = ids.array_instance();
        let memo = InitialCells::empty(bound.clone(), ty.clone());
        let outcome = memo.observe(&mut ids, &PathCondition::default(), &Term::constant(0))
            .expect("complete cell domain").pop().expect("one Boolean row");
        let constrained = outcome.path.refine(outcome.value.as_bool().unwrap(), true).pop().unwrap();
        assert!(constrained.mentions_input_since(&boundary));
        let observations = PlaceObservations { initial_arrays: Arc::new(HashMap::from([
            (ambient.clone(), parent), (bound.clone(), outcome.state),
        ])), ..PlaceObservations::default() };
        let actual = Value::SparseArray(SparseArray::unwritten(bound.clone(), ty.clone(), Term::constant(1)));
        let (projected, saved) = observations.project_quantified_input_out(&constrained, &actual, &boundary)
            .expect("typed extent and independently selected cell");
        assert!(!projected.mentions_input_since(&boundary));
        assert!(saved.initial_arrays.contains_key(&ambient));
        assert!(!saved.initial_arrays.contains_key(&bound));
        let prior = Value::SparseArray(SparseArray::unwritten(ambient, ty, Term::constant(1)));
        assert!(observations.project_quantified_input_out(&constrained, &prior, &boundary).is_none());
    }

    #[test]
    fn observation_reads_entry_without_creating_another_runtime_memory_effect() {
        let source = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            u8(*?u8) reader = fn(p) { unsafe { core.load<u8>(p) } };
            u8(*?u8) writer = fn(p) { unsafe { core.store<u8>(p, 11); 11 } };
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let root_for = |name: &str| -> Root {
            let id = SemanticBodyId { module: (&source).into(), name: name.into() };
            let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
            body.template_id().unwrap().clone().into()
        };
        let mut evaluator = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(parent) = evaluator.partition_target(&(&source).into()) else { panic!("prepared root"); };
        let mut ids = EvaluationIds::default();
        let mut memory = Memory::default();
        let cell = memory.reserve(&mut ids);
        assert!(memory.write(&mut ids, &cell, Value::Integer(Term::constant(7))));
        let arguments = ready_inputs(&[Value::Place(SymbolicPlace::Cell(cell))]);
        let run = |evaluator: &mut PreparedExecution<'_>, ids: &mut EvaluationIds, name: &str| {
            let SemanticLookup::Found(result) = evaluator.partition_snapshot_observation(
                &parent, &root_for(name), PathCondition::default(), Arc::clone(&arguments),
                &memory, &PlaceObservations::default(), ids, &mut NoDemands,
            ) else { panic!("typed observation"); };
            result
        };
        let read = run(&mut evaluator, &mut ids, "reader");
        let [returned] = read.returns.as_slice() else { panic!("read original snapshot"); };
        assert!(matches!(&returned.outputs[..], [Value::Integer(result)] if result == &Term::constant(7)));
        assert!(returned.memory.same_snapshot(&memory));
        let write = run(&mut evaluator, &mut ids, "writer");
        assert!(write.returns.is_empty() && !write.pending.is_empty());
        assert!(matches!(&write.observation_effects[..], [effect]
            if effect.kind == ObservationEffectKind::Explicit(CoreOperationId::Store)));
    }

    #[test]
    fn ordinary_scalar_ffi_observes_a_complete_abi_result_without_a_fake_body() {
        let source = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            env = extern wasm "env" { u8() read; };
            u8() sample = fn { env.read() };
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "sample".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
        let root = body.template_id().unwrap().clone().into();
        let mut evaluator = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(run) = evaluator.partition_callable(&root, PathCondition::default(), &[])
            else { panic!("prepared flow"); };
        assert!(run.pending.is_empty());
        let [observed] = run.calls.as_slice() else { panic!("external activation"); };
        let external = observed.activation.target.root();
        assert!(matches!(external, Root::External(_)));
        assert!(matches!(evaluator.flow(&external), SemanticLookup::Absent));
        let [finished] = run.call_completions.as_slice() else { panic!("closed ABI outcomes"); };
        assert_eq!((finished.returning, finished.terminating), (1, 1));
        let [row] = run.returns.as_slice() else { panic!("one domain"); };
        let [Value::Integer(value)] = row.outputs.as_slice() else { panic!("byte"); };
        assert_eq!(row.path.integers().bounds(value), super::super::IntegerBounds {
            low: Some(0.into()), high: Some(255.into()),
        });
    }

    #[test]
    fn generated_array_uses_real_factory_calls_in_order() {
        let partition = execute("generate",
            "u64() generate = fn { u64[3] values = [fn(index) { index }; 3]; values[2] };", &[]);
        assert!(partition.pending.is_empty());
        let [closed] = partition.returns.as_slice() else { panic!("one returning factory result"); };
        assert!(matches!(&closed.outputs[..], [Value::Integer(value)] if value == &Term::constant(2)));
        assert_eq!(partition.calls.len(), 3);
        for (index, call) in partition.calls.iter().enumerate() {
            assert!(matches!(call.activation.arguments.as_slice(), [Value::Integer(value)]
                if value == &Term::constant(index)));
        }
        let zero = execute("empty",
            "u64() empty = fn { u64[0] values = [fn(index) { index }; 0]; core.array_len(&values) };", &[]);
        assert!(zero.pending.is_empty() && zero.calls.is_empty());
        assert!(matches!(&zero.returns[0].outputs[..], [Value::Integer(value)] if value == &Term::constant(0)));
    }

    #[test]
    fn machine_size_is_observed_from_the_prepared_layout() {
        let partition = execute("layout",
            "u64() layout = fn { core.size_of<u16[3]>() };", &[]);
        assert!(partition.pending.is_empty());
        assert!(matches!(&partition.returns[0].outputs[..], [Value::Integer(value)] if value == &Term::constant(6)));
    }

    #[test]
    fn lexical_call_observes_the_original_cell_after_a_write() {
        let partition = execute("outer",
            "bool(bool) outer = fn(initial) { bool captured = initial; bool() inner = fn { captured }; captured = false; inner() };",
            &[Value::Bool(Condition::Constant(true))]);
        assert!(partition.pending.is_empty());
        let [result] = partition.returns.as_slice() else { panic!("one observed return"); };
        let [Value::Bool(value)] = result.outputs.as_slice() else { panic!("Bool output"); };
        assert_eq!(result.path.fact(value), ConditionFact::AlwaysFalse);
        let [call] = partition.calls.as_slice() else { panic!("one observed closure activation"); };
        assert!(matches!(call.activation.target, ActivationTarget::Lexical { .. }));
        assert!(matches!(call.selector, SemanticInvocationTarget::Local(_)));
        assert_ne!(partition.root_call.unwrap().activation.id(), call.activation.id());
    }

    #[test]
    fn build_index_probe_compares_values_at_their_frozen_points() {
        let source = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), "%%start\nu8() indexes = fn { u8 a = 1; u8 b = 2; b };\n%%end".into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "indexes".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
        let root: Root = body.template_id().unwrap().clone().into();
        let mut evaluator = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = evaluator.flow(&root) else { panic!("typed flow"); };
        let mut constants = BTreeMap::new();
        for edge in &flow.edges {
            if let Point::Leave(node @ Node::Expression(ordinal)) = edge.from {
                if let SemanticLookup::Found(ObservedOperation { constant: Some(SemanticConstant::Integer(value)), .. })
                    = evaluator.operation(&root, ordinal)
                {
                    constants.insert(value, (edge.from, node));
                }
            }
        }
        let left = constants[&1.into()];
        let right = constants[&2.into()];
        assert_eq!(evaluator.compare_runtime_indices(&root, None, right.0, left, right),
            RuntimeIndexRelation::Distinct);
        assert_eq!(evaluator.compare_runtime_indices(&root, None, left.0, left, left),
            RuntimeIndexRelation::Same);
        assert_eq!(evaluator.compare_runtime_indices(&root, None, left.0, left, right),
            RuntimeIndexRelation::Unknown);
        assert_eq!(evaluator.compare_runtime_index_with_literal(&root, None, right.0, right, &2.into()),
            RuntimeIndexRelation::Same);
    }

    #[test]
    fn simultaneous_assignment_projects_all_old_input_values_before_updates() {
        let result = execute("swap_first",
            "bool(bool,bool) swap_first = fn(a,b) { bool x = a; bool y = b; x, y = y, x; x };",
            &[Value::Bool(Condition::Constant(false)), Value::Bool(Condition::Constant(true))]);
        assert!(result.pending.is_empty());
        let [state] = result.returns.as_slice() else { panic!("one outcome"); };
        assert_eq!(state.path.fact(state.outputs[0].as_bool().unwrap()), ConditionFact::AlwaysTrue);
    }

    #[test]
    fn array_length_of_a_local_literal_observes_the_bound_value() {
        let result = execute("length",
            "u64() length = fn { u8[2] values = [4, 5]; core.array_len(&values) };", &[]);
        assert!(result.pending.is_empty());
        let [state] = result.returns.as_slice() else { panic!("one outcome"); };
        assert!(matches!(&state.outputs[..], [Value::Integer(n)] if n == &Term::constant(2)));
    }

    #[test]
    fn uninitialized_integer_array_has_the_complete_ordinary_domain() {
        let result = execute("sample",
            "u8() sample = fn { u8[3] values; values[1] };", &[]);
        assert!(result.pending.is_empty());
        let [state] = result.returns.as_slice() else { panic!("one outcome"); };
        let [Value::Integer(number)] = state.outputs.as_slice() else { panic!("u8"); };
        assert_eq!(state.path.integers().bounds(number), super::super::IntegerBounds {
            low: Some(0.into()), high: Some(255.into()),
        });
    }

    #[test]
    fn array_write_refines_the_read_of_that_place() {
        let result = execute("stored",
            "u8() stored = fn { u8[3] values; values[1] = 19; values[1] };", &[]);
        assert!(result.pending.is_empty());
        let [state] = result.returns.as_slice() else { panic!("one outcome"); };
        assert!(matches!(&state.outputs[..], [Value::Integer(number)] if number == &Term::constant(19)));
    }

    #[test]
    fn named_call_returns_its_own_boolean_result_to_its_caller() {
        let source = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
        let id = SemanticBodyId { module: (&source).into(), name: "caller".into() };
        let source_code = "%%start\nbool(bool) negate = fn(a) { !a };\nbool(bool) caller = fn(a) { negate(a) };\n%%end";
        let parsed = parse_source(source.clone(), source_code.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("Prepare failed: {:?}", error.diagnostics));
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result
            else { panic!("missing caller"); };
        let root: Root = body.template_id().unwrap().clone().into();
        let mut evaluator = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(result) = evaluator.partition_callable(&root, PathCondition::default(),
            &[Value::Bool(Condition::Constant(true))]) else { panic!("missing flow"); };
        assert!(result.pending.is_empty());
        assert_eq!(result.returns.len(), 1);
        assert_eq!(result.calls.len(), 1);
        assert_eq!(result.call_returns.len(), 1);
        assert_eq!(result.calls[0].activation.id(), &result.call_returns[0].activation);
        let root_activation = result.root_call.as_ref().unwrap().activation.id();
        assert_eq!(result.calls[0].parent_activation.as_ref(), Some(root_activation));
        assert_eq!(&result.root_return(0).unwrap().activation, root_activation);
        let answer = &result.returns[0];
        assert_eq!(answer.path.fact(answer.outputs[0].as_bool().unwrap()), ConditionFact::AlwaysFalse);
        let call = &result.calls[0];
        let root = call.activation.target.root();
        let SemanticLookup::Found(region) = evaluator.partition_region(
            &result, &root, call.activation.entry_path.clone(), &call.activation.arguments,
            call.activation.entry_memory(), &call.observations, &mut EvaluationIds::default(),
        ) else { panic!("same prepared graph must be available"); };
        assert!(region.pending.is_empty());
        let [returned] = region.returns.as_slice() else { panic!("one reentrant return"); };
        assert_eq!(returned.path.fact(returned.outputs[0].as_bool().unwrap()), ConditionFact::AlwaysFalse);
    }

    #[test]
    fn demand_happens_only_on_a_reachable_read_and_is_memoized() {
        struct Count(usize);
        impl RegionInputs for Count {
            fn demand(
                &mut self, _: &mut PreparedExecution<'_>, at: RegionDemand<'_>, _: &mut EvaluationIds,
            ) -> Option<Vec<RegionInputOutcome>> {
                assert_eq!(at.input, 17);
                self.0 += 1;
                Some(vec![RegionInputOutcome {
                    path: at.path.clone(), observations: at.observations.clone(),
                    value: Value::Bool(Condition::Constant(true)),
                }])
            }
        }
        let source = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
        let text = "%%start\nbool(bool,bool) guarded = fn(take,x) { take && (x && x) };\n%%end";
        let parse = parse_source(source.clone(), text.into(), &[]);
        assert!(parse.diagnostics.is_empty());
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parse.result.canonical_cst()), vec![])],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "guarded".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("prepared"); };
        let root: Root = body.template_id().unwrap().clone().into();
        let mut evaluator = PreparedExecution::new(&prepared);
        for take in [false, true] {
            let mut counter = Count(0);
            let inputs = Arc::from([RegionInput::Ready(Value::Bool(Condition::Constant(take))), RegionInput::Demand(17)]);
            let SemanticLookup::Found(result) = evaluator.evaluate(
                &root, PathCondition::default(), inputs, &mut EvaluationIds::default(),
                Memory::default(), PlaceObservations::default(), &mut counter,
            ) else { panic!("region"); };
            assert!(result.pending.is_empty());
            assert_eq!(counter.0, usize::from(take));
            assert_eq!(result.returns.len(), 1);
        }
    }

    #[test]
    fn target_imports_in_prepared_order_and_advances_the_same_initialized_frame() {
        let root = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
        let child = SourceIdentity::new("project".into(), "p".into(), "child.w".into(), "r1".into());
        let main = parse_source(root.clone(), "%%start\na = namespace package \"child.w\"; b = namespace package \"child.w\"; bool ready = a.value && b.value;\n%%end".into(), &[]);
        let dependency = parse_source(child.clone(), "%%start\nbool value = true;\n%%end".into(), &[]);
        assert!(main.diagnostics.is_empty());
        assert!(dependency.diagnostics.is_empty());
        let main = derive_scalar_declarations_from_cst(main.result.canonical_cst());
        let bindings = main.items.iter().filter_map(|item| {
            let crate::ScalarItem::Namespace(ns) = item else { return None; };
            Some(crate::ScalarNamespaceBinding { binding: ns.binding.clone(), span: ns.span, target: child.clone() })
        }).collect();
        let prepared = prepare_scalar_project(
            vec![(main, bindings), (derive_scalar_declarations_from_cst(dependency.result.canonical_cst()), vec![])],
            vec![root.clone(), child.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut evaluator = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(result) = evaluator.partition_target(&(&root).into())
            else { panic!("prepared target"); };
        assert!(result.pending.is_empty());
        let [state] = result.returns.as_slice() else { panic!("ordinary startup completion"); };
        assert_eq!(state.trace.steps().into_iter().filter(
            |event| matches!(event, TraceStep::Dispatch { into, .. } if *into == (&child).into())
        ).count(), 1);
    }

    #[test]
    fn a_literal_null_has_the_typed_pointer_value_not_an_unknown_boolean() {
        let result = execute("check_null",
            "bool() check_null = fn { *?u8 address = null; address == null };", &[]);
        assert!(result.pending.is_empty());
        let [state] = result.returns.as_slice() else { panic!("one pointer comparison result"); };
        assert_eq!(state.path.fact(state.outputs[0].as_bool().unwrap()), ConditionFact::AlwaysTrue);
    }

    #[test]
    fn conditioned_cycles_supply_return_values_without_authorizing_a_check_result() {
        struct ObserveOnly;
        impl RegionInputs for ObserveOnly {
            fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
                -> Option<Vec<RegionInputOutcome>> { None }
            fn conditional_cycle(
                &mut self, _: &mut PreparedExecution<'_>, _: &ExecutionPartition, cycle: &DeferredCycle,
                seed: &ConditionalReturnSeed, _: &mut EvaluationIds,
            ) -> Option<Vec<ReturnFacts>> {
                let seed = seed.outcome();
                assert_eq!(cycle.activation.id(), &seed.activation);
                assert_eq!(cycle.output_types, [SemanticType::Primitive(SemanticPrimitive::U8)]);
                Some(vec![ReturnFacts { path: seed.path.clone(), observations: seed.observations.clone() }])
            }
        }
        let source = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
        let parse = parse_source(source.clone(), r#"%%start
            u8(u8) count_down = fn(n) {
                if (n == 0) { 0 } else { count_down(core.sub_wrapping<u8>(n, 1)) }
            };
        %%end"#.into(), &[]);
        assert!(parse.diagnostics.is_empty());
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parse.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "count_down".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
        let root: Root = body.template_id().unwrap().clone().into();
        let args = [Value::Integer(Term::constant(1))];
        let mut evaluator = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(ordinary) = evaluator.partition_callable(&root, PathCondition::default(), &args)
            else { panic!("ordinary graph"); };
        assert_eq!(ordinary.deferred_cycles.len(), 1);
        assert!(!ordinary.pending.is_empty());
        assert!(ordinary.conditional_returns.is_empty());
        let SemanticLookup::Found(proof) = evaluator.partition_proof_context(
            &ordinary, &root, PathCondition::default(), ready_inputs(&args), &Memory::default(),
            &PlaceObservations::default(), &mut EvaluationIds::default(), &mut ObserveOnly,
        ) else { panic!("proof-context graph"); };
        assert!(proof.is_proof_conditioned());
        assert_eq!(proof.conditional_returns.len(), 1);
        assert!(proof.call_returns.is_empty());

        struct WithoutProofDeclarations;
        impl RegionInputs for WithoutProofDeclarations {
            fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
                -> Option<Vec<RegionInputOutcome>> { None }

            fn permits_exact_cycle_summary(&self, group: &[SemanticTemplateId]) -> bool {
                group.len() == 1
            }
        }
        let SemanticLookup::Found(closed) = evaluator.partition_callable_with_inputs(
            &root, PathCondition::default(), ready_inputs(&[Value::Integer(Term::constant(255))]),
            &mut WithoutProofDeclarations,
        ) else { panic!("recursive callable graph"); };
        assert!(closed.pending.is_empty() && closed.deferred_cycles.is_empty());
        assert!(closed.conditional_returns.is_empty(), "real return is never a hypothetical proof seed");
        let [result] = closed.returns.as_slice() else { panic!("exact return"); };
        assert!(matches!(result.outputs.as_slice(), [Value::Integer(value)] if value == &Term::constant(0)));
        assert!(result.trace.steps().iter().any(|step| matches!(step, TraceStep::ExactInduction { .. })));
    }

    #[test]
    fn parsed_compile_parameter_uses_selected_value_and_only_authoritative_absence_uses_default() {
        struct Host(Option<i32>);
        impl RegionInputs for Host {
            fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
                -> Option<Vec<RegionInputOutcome>> { None }

            fn compile_parameter(&mut self, site: CompileParameterSite<'_>) -> Option<CompileParameterSelection> {
                assert_eq!(site.source.package, "fixture");
                assert_eq!(site.name, "limit");
                assert_eq!(site.expected, &SemanticType::Primitive(SemanticPrimitive::I32));
                Some(self.0.map_or(CompileParameterSelection::Absent, |value|
                    CompileParameterSelection::Configured(CompileParameterValue::Scalar(SemanticConstant::Integer(value.into())))))
            }
        }
        let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            i32 limit = core.comp_param("limit", 7);
            core.require(limit == 7, {.stdout = ""; .stderr = "selected parameter"; .code = 1; .files = [];});
        %%end"#.into(), &[]);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut evaluator = PreparedExecution::new(&prepared);
        let root = (&source).into();
        let coverage = crate::symbolic::RootCoverage::MainFlowOnly;
        let SemanticLookup::Found(unavailable) = evaluator.check_roots(&root, coverage, &mut NoDemands)
            else { panic!("typed parameter roots"); };
        assert_eq!(evaluator.finish_closed_contracts(&unavailable).unwrap(), None);
        let SemanticLookup::Found(default) = evaluator.check_roots(&root, coverage, &mut Host(None))
            else { panic!("default roots"); };
        assert_eq!(evaluator.finish_closed_contracts(&default).unwrap(), Some(crate::symbolic::ClosedContracts::NoViolation));
        let SemanticLookup::Found(overridden) = evaluator.check_roots(&root, coverage, &mut Host(Some(9)))
            else { panic!("configured roots"); };
        assert!(matches!(evaluator.finish_closed_contracts(&overridden).unwrap(),
            Some(crate::symbolic::ClosedContracts::FirstViolation(output)) if output.stderr == "selected parameter"));
    }

    #[test]
    fn source_in_authored_state_requires_authority_for_the_typed_call() {
        struct Metadata;
        impl RegionInputs for Metadata {
            fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
                -> Option<Vec<RegionInputOutcome>> { None }

            fn source_metadata(&mut self, site: PreparedSourceSite<'_>) -> Option<StaticSourceMetadata> {
                Some(StaticSourceMetadata {
                    original: wosy_syntax::SourceSpan::new(site.canonical.source.clone(), wosy_syntax::ByteSpan::new(82, 95)),
                    ast_selector: "0.1.2".into(), language_version: "test-selected".into(),
                    file_hash: "test-pinned".into(), line: ".source = core.source();".into(),
                })
            }
        }
        let source = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
        let parse = parse_source(source.clone(), r#"%%start
            core.require(false, {
                .stdout = "";
                .stderr = "selected";
                .code = 1;
                .files = [{.path = "selected.json"; .state = {.source = core.source();};}];
            });
        %%end"#.into(), &[]);
        assert!(parse.diagnostics.is_empty(), "{:?}", parse.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parse.result.canonical_cst()), vec![])],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut evaluator = PreparedExecution::new(&prepared);
        let root = (&source).into();
        let SemanticLookup::Found(no_authority) = evaluator.check_roots(&root, crate::symbolic::RootCoverage::MainFlowOnly,
            &mut NoDemands) else { panic!("typed roots"); };
        assert_eq!(evaluator.finish_closed_contracts(&no_authority).unwrap(), None);
        let SemanticLookup::Found(roots) = evaluator.check_roots(&root, crate::symbolic::RootCoverage::MainFlowOnly,
            &mut Metadata) else { panic!("typed roots"); };
        let Some(crate::symbolic::ClosedContracts::FirstViolation(output)) =
            evaluator.finish_closed_contracts(&roots).unwrap() else { panic!("source-bound output"); };
        let crate::symbolic::AuthoredFileContent::State(state) = &output.files[0].content else {
            panic!("authored state");
        };
        let metadata = &state["value"]["source"]["value"];
        assert_eq!(metadata["path"]["value"], "main.w");
        assert_eq!(metadata["ast_selector"]["value"], "0.1.2");
        assert_eq!(metadata["span"]["value"]["start"]["value"], 82);
    }

    #[test]
    fn prepared_check_exports_only_the_requested_file_of_a_failed_contract() {
        let source = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
        let parse = parse_source(source.clone(), r#"%%start
            core.require(false, {
                .stdout = "selected";
                .stderr = "";
                .code = 0;
                .files = [{.path = "chosen.json"; .state = {.amount = 42;};}];
            });
        %%end"#.into(), &[]);
        assert!(parse.diagnostics.is_empty(), "{:?}", parse.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parse.result.canonical_cst()), vec![])],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut evaluator = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = evaluator.check_roots(
            &(&source).into(), crate::symbolic::RootCoverage::MainFlowOnly, &mut NoDemands,
        ) else { panic!("Check prepares independently of Build"); };
        let Some(crate::symbolic::ClosedContracts::FirstViolation(output)) =
            evaluator.finish_closed_contracts(&roots).unwrap() else { panic!("closed failed contract"); };
        assert_eq!(output.stdout, "selected");
        assert_eq!(output.code, 0);
        let [file] = output.files.as_slice() else { panic!("no synthetic outputs"); };
        assert_eq!(file.path, "chosen.json");
        let crate::symbolic::AuthoredFileContent::State(state) = &file.content else { panic!("typed state"); };
        assert_eq!(state["value"]["amount"], serde_json::json!({"type":{"kind":"i32"},"value":42}));
        assert!(state.get("trace").is_none());
    }

    #[test]
    fn require_emits_only_the_authored_output_on_the_false_arm() {
        let result = execute("tested",
            r#"bool(bool) tested = fn(condition) {
                core.require(condition, { .stdout = ""; .stderr = "did not hold"; .code = 1; .files = []; });
                condition
            };"#, &[Value::input_bool(BooleanInput(42))]);
        assert!(result.pending.is_empty());
        assert_eq!(result.returns.len(), 1);
        let [failure] = result.contract_failures.as_slice() else { panic!("one false arm"); };
        let Value::AnalysisRecord(output) = &failure.output.value else { panic!("only requested output"); };
        assert!(matches!(&output["stderr"].value, Value::Text(text) if text.as_ref() == "did not hold"));
        assert_eq!(failure.path.fact(&Condition::Input(BooleanInput(42))), ConditionFact::AlwaysFalse);
    }

    #[test]
    fn a_hypothetical_panic_cannot_count_as_a_runtime_terminal() {
        let result = execute("checked",
            r#"bool(bool) gate = fn(input) {
                if (input) { core.system_panic(); };
                true
            };
            bool(bool) checked = fn(input) {
                core.require(gate(input), { .stdout = ""; .stderr = ""; .code = 1; .files = []; });
                input
            };"#, &[Value::input_bool(BooleanInput(70))]);
        assert!(result.terminal_paths.is_empty());
        assert_eq!(result.pending.len(), 1);
        assert_eq!(result.returns.len(), 1);
        assert_eq!(result.returns[0].path.fact(&Condition::Input(BooleanInput(70))), ConditionFact::AlwaysFalse);
    }

    #[test]
    fn a_narrowing_does_not_report_a_discarded_arrival_when_another_survives() {
        let result = execute("narrowed",
            r#"bool(bool) narrowed = fn(input) {
                bool selected = if (input) { true } else { false };
                core.narrow(selected, { .stdout = ""; .stderr = "empty"; .code = 1; .files = []; });
                selected
            };"#, &[Value::input_bool(BooleanInput(21))]);
        assert!(result.pending.is_empty());
        assert_eq!(result.returns.len(), 1);
        assert!(result.contract_failures.is_empty());
        let [discard] = result.narrow_discards.as_slice() else { panic!("one discarded arrival"); };
        assert_eq!(discard.path.fact(&Condition::Input(BooleanInput(21))), ConditionFact::AlwaysFalse);
    }

    #[test]
    fn match_moves_the_payload_from_the_selected_prepared_variant() {
        let result = execute("choose",
            "enum Event { ready(u8); idle; } u8() choose = fn { Event e = Event.ready(17); match (e) { ready(value) { value } idle { 0 } } };",
            &[]);
        assert!(result.pending.is_empty());
        let [state] = result.returns.as_slice() else { panic!("one outcome"); };
        assert!(matches!(&state.outputs[..], [Value::Integer(value)] if value == &Term::constant(17)));
    }

    #[test]
    fn borrowed_match_binds_a_place_for_the_payload_not_a_new_value() {
        let result = execute("borrow_variant",
            "enum Event { ready(u8); idle; } u8() borrow_variant = fn { Event e = Event.ready(17); match (&e) { ready(value) { *value } idle { 0 } } };",
            &[]);
        assert!(result.pending.is_empty());
        let [state] = result.returns.as_slice() else { panic!("one outcome"); };
        assert!(matches!(&state.outputs[..], [Value::Integer(value)] if value == &Term::constant(17)));
    }

    #[test]
    fn literal_destination_and_field_read_preserve_distinct_nominal_members() {
        let result = execute("read_record",
            "struct R { u8 first; u8 second; } u8() read_record = fn { R r = { .second = 19; .first = 3; }; R q = { .second = r.first; .first = r.second; }; q.second };", &[]);
        assert!(result.pending.is_empty());
        let [state] = result.returns.as_slice() else { panic!("one outcome"); };
        assert!(matches!(&state.outputs[..], [Value::Integer(value)] if value == &Term::constant(3)));
    }

    #[test]
    fn typed_primitive_comparisons_reuse_the_fact_of_the_taken_branch() {
        let result = execute("ordered", "bool(u8) ordered = fn(x) { if x < 9 { x != 9 } else { x >= 9 } };",
            &[Value::Integer(Term::constant(2))]);
        assert!(result.pending.is_empty());
        let [state] = result.returns.as_slice() else { panic!("one outcome"); };
        assert_eq!(state.path.fact(state.outputs[0].as_bool().unwrap()), ConditionFact::AlwaysTrue);
    }

    #[test]
    fn equal_source_snapshots_do_not_authenticate_the_same_execution_receipt() {
        let prepare = || {
            let source = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
            let id = SemanticBodyId { module: (&source).into(), name: "f".into() };
            let parsed = parse_source(source.clone(),
                "%%start\nbool(bool) negate = fn(a) { !a };\nbool(bool) f = fn(a) { negate(a) };\n%%end".to_owned(), &[]);
            assert!(parsed.diagnostics.is_empty());
            let prepared = prepare_scalar_project(
                vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                vec![source],
                ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
            ).unwrap_or_else(|error| panic!("Prepare failed: {:?}", error.diagnostics));
            (id, prepared)
        };
        let (id, first) = prepare();
        let (_, second) = prepare();
        let SemanticLookup::Found(body) = first.semantic_ordinary_body(&id).result
            else { panic!("missing f"); };
        let template = body.template_id().unwrap();
        let mut executor = PreparedExecution::new(&first);
        let SemanticLookup::Found(first_run) = executor.partition_symbolic_callable(template)
            else { panic!("missing first run"); };
        let SemanticLookup::Found(second_run) = executor.partition_symbolic_callable(template)
            else { panic!("missing second run"); };
        assert!(first_run.matches_prepared(&first));
        assert!(!first_run.matches_prepared(&second));
        assert!(second_run.matches_prepared(&first));
        assert!(first_run.pending.is_empty() && second_run.pending.is_empty());
        assert_ne!(first_run.calls[0].activation.id(), second_run.calls[0].activation.id());
    }

    #[test]
    fn short_circuit_does_not_observe_an_unentered_operand() {
        let source = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
        let body_id = SemanticBodyId { module: (&source).into(), name: "f".into() };
        let parsed = parse_source(source.clone(),
            "%%start\nbool(bool,bool) f = fn(a,b) { a && b };\n%%end".to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty());
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("Prepare failed: {:?}", error.diagnostics));
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&body_id).result
            else { panic!("missing f"); };
        let root: Root = body.template_id().unwrap().clone().into();
        let skipped = body.occurrences().find(|row| row.storage == Some(crate::SemanticStorage::Local(
            SemanticLocalSlot::Parameter { position: 1 }
        ))).unwrap().ordinal;
        let lookup = SemanticQuery::Operation { root: root.clone(), ordinal: skipped };
        let mut evaluator = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(result) = evaluator.partition_callable(&root, PathCondition::default(),
            &[Value::Bool(Condition::Constant(false)), Value::input_bool(BooleanInput(0))])
            else { panic!("missing execution"); };
        assert!(result.pending.is_empty());
        assert_eq!(result.returns.len(), 1);
        let returned = &result.returns[0];
        assert_eq!(returned.path.fact(returned.outputs[0].as_bool().unwrap()), ConditionFact::AlwaysFalse);
        assert!(!evaluator.finish().reads().any(|(observed, _)| observed == &lookup));
    }
}
