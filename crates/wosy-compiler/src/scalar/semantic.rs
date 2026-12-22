//! Build-independent queries over resolved Prepare data.
//!
//! Addresses and result values omit byte positions and file revisions. The
//! current snapshot's diagnostics may use provenance independently.

use super::*;
use serde::{Deserialize, Serialize};

mod flow;
mod index;
mod invocation;
mod lexical;
pub(super) mod nominal;
mod projection;
mod query;
mod roots;
mod storage;

pub use flow::{SemanticAssignmentSite, SemanticFlow, SemanticFlowEdge, SemanticFlowGuard, SemanticFlowPoint};
pub use invocation::{SemanticExternLink, SemanticInvocation, SemanticInvocationSignature, SemanticInvocationTarget};
pub use lexical::{SemanticCapture, SemanticClosure, SemanticClosureSite};
pub use nominal::{
    SemanticAllocatorProtocol, SemanticDefinition, SemanticField, SemanticLayout, SemanticNominalId, SemanticNominalKind,
    SemanticVariant,
};
pub use projection::SemanticProjection;
pub use query::{
    SemanticAuthoredIndexedPlace, SemanticAuthoredIndexUse, SemanticQualifiedArrayField, SemanticCaptureFact, SemanticPublishedOutput, SemanticCheckedAccessPolicy, SemanticCheckedAccessSite, SemanticFact, SemanticLookup, SemanticQuery, SemanticQuerySession, SemanticRead, SemanticReads,
    SemanticReceipt, SemanticStorageFact, SemanticExecutionAddress, SemanticLexicalRoot, SEMANTIC_QUERY_CONTRACT,
};
pub use roots::{SemanticClosureSnapshot, SemanticInitializationSnapshot};
pub use storage::{SemanticLocalSlot, SemanticStorage};

pub(super) use index::SemanticModuleIndex;

/// A module instance within a resolved package graph, independent of its file
/// content revision. Package identity is retained even for equal source bytes.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SemanticModuleId {
    pub project: String,
    pub package: String,
    pub path: String,
}

impl From<&SourceIdentity> for SemanticModuleId {
    fn from(source: &SourceIdentity) -> Self {
        Self {
            project: source.project.clone(),
            package: source.package.clone(),
            path: source.path.clone(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticPrimitive {
    Unit, Bool, I8, I16, I32, I64, I128, U8, U16, U32, U64, U128,
    F32, F64, Char, ArtifactId, StorageRegion,
}

/// Resolved type data separate from the source syntax that spelled it.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticType {
    Primitive(SemanticPrimitive),
    RawPointer(Box<Self>),
    CheckedReference { mutability: ScalarReferenceMutability, inner: Box<Self> },
    Callable { outputs: Vec<Self>, parameters: Vec<Self> },
    Struct { module: SemanticModuleId, name: String },
    Enum { module: SemanticModuleId, name: String },
    Array { element: Box<Self>, length: u64 },
    RuntimeArray { element: Box<Self> },
    TypeParameter(usize),
}

impl SemanticType {
    pub fn has_type_parameters(&self) -> bool {
        match self {
            Self::TypeParameter(_) => true,
            Self::RawPointer(inner) | Self::CheckedReference { inner, .. }
            | Self::Array { element: inner, .. } | Self::RuntimeArray { element: inner } =>
                inner.has_type_parameters(),
            Self::Callable { outputs, parameters } =>
                outputs.iter().chain(parameters).any(Self::has_type_parameters),
            _ => false,
        }
    }

    /// A fixed array has its element's alignment, and exactly one
    /// element also has its size. These identities are independent of
    /// the element layout; they do not normalize other size requests.
    pub(in crate::scalar) fn layout_measure_operand(&self, measure: CoreOperationId) -> &Self {
        let mut ty = self;
        while let Self::Array { element, length } = ty {
            if matches!(measure, CoreOperationId::AlignOf)
                || (matches!(measure, CoreOperationId::SizeOf) && *length == 1)
            {
                ty = element;
            } else {
                break;
            }
        }
        ty
    }

    /// Substitute the scoped binders recorded by Prepare; no inference or
    /// name lookup takes place when a prepared template is instantiated.
    pub fn substitute_arguments(&self, arguments: &[Self]) -> Option<Self> {
        let recurse = |ty: &Self| ty.substitute_arguments(arguments);
        Some(match self {
            Self::TypeParameter(slot) => arguments.get(*slot)?.clone(),
            Self::RawPointer(inner) => Self::RawPointer(Box::new(recurse(inner)?)),
            Self::CheckedReference { mutability, inner } =>
                Self::CheckedReference { mutability: *mutability, inner: Box::new(recurse(inner)?) },
            Self::Array { element, length } =>
                Self::Array { element: Box::new(recurse(element)?), length: *length },
            Self::RuntimeArray { element } => Self::RuntimeArray { element: Box::new(recurse(element)?) },
            Self::Callable { outputs, parameters } => Self::Callable {
                outputs: outputs.iter().map(recurse).collect::<Option<Vec<_>>>()?,
                parameters: parameters.iter().map(recurse).collect::<Option<Vec<_>>>()?,
            },
            ty => ty.clone(),
        })
    }
}

/// A resolved nominal declaration, without its spelling location or revision.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SemanticSymbolId {
    pub module: SemanticModuleId,
    pub kind: SemanticSymbolKind,
    pub name: String,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticSymbolKind {
    Function, Value, External { binding: String },
}

/// Nominal identity of a unique ordinary function. An overload family is not
/// identified with any of its specializations.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SemanticBodyId {
    pub module: SemanticModuleId,
    pub name: String,
}

/// An overload template is keyed by its normalized binder-arity and resolved
/// signature, never by the incidental order of arms in a source revision.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SemanticTemplateId {
    pub function: SemanticBodyId,
    pub generic_arity: usize,
    pub signature: SemanticType,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SemanticInstanceId {
    pub template: SemanticTemplateId,
    pub type_arguments: Vec<SemanticType>,
}

/// A typed input ABI can rule out a template without supplying an
/// output-only binder. The latter is not license to select a sibling.
pub(in crate::scalar) enum SemanticArgumentInference {
    Exact(Vec<SemanticType>),
    NoMatch,
    Underdetermined,
}

impl SemanticTemplateId {
    pub(in crate::scalar) fn infer_arguments_from_inputs(
        &self, actual: &[SemanticType],
    ) -> SemanticArgumentInference {
        use SemanticArgumentInference::{Exact, NoMatch, Underdetermined};
        use SemanticType as Ty;
        let Ty::Callable { parameters, .. } = &self.signature else { return NoMatch; };
        if parameters.len() != actual.len() { return NoMatch; }
        let mut pending: Vec<_> = parameters.iter().zip(actual).map(|(a, b)| (a, b, true)).collect();
        let mut bindings = vec![None; self.generic_arity];
        let mut uncertain = false;
        while let Some((formal, value, is_formal)) = pending.pop() {
            match (formal, value) {
                (Ty::TypeParameter(slot), value) if is_formal => {
                    let Some(binding) = bindings.get_mut(*slot) else { return NoMatch; };
                    if let Some(previous) = *binding {
                        // Distinct abstract slots may describe the same
                        // concrete type on some instantiations. Require
                        // equality for all, not just a possible match.
                        pending.push((previous, value, false));
                    } else { *binding = Some(value); }
                }
                (Ty::TypeParameter(_), _) | (_, Ty::TypeParameter(_)) =>
                    uncertain |= formal != value,
                (Ty::RawPointer(a), Ty::RawPointer(b))
                | (Ty::RuntimeArray { element: a }, Ty::RuntimeArray { element: b }) =>
                    pending.push((a, b, is_formal)),
                (Ty::CheckedReference { mutability: am, inner: a },
                    Ty::CheckedReference { mutability: bm, inner: b }) if am == bm =>
                    pending.push((a, b, is_formal)),
                (Ty::Array { element: a, length: an }, Ty::Array { element: b, length: bn }) if an == bn =>
                    pending.push((a, b, is_formal)),
                (Ty::Callable { outputs: ao, parameters: ap }, Ty::Callable { outputs: bo, parameters: bp })
                    if ao.len() == bo.len() && ap.len() == bp.len() =>
                {
                    pending.extend(ap.iter().zip(bp).map(|(a, b)| (a, b, is_formal)));
                    pending.extend(ao.iter().zip(bo).map(|(a, b)| (a, b, is_formal)));
                }
                (a, b) if a == b => {},
                _ => return NoMatch,
            }
        }
        if uncertain { return Underdetermined; }
        bindings.into_iter().map(|binding| binding.cloned()).collect::<Option<Vec<_>>>()
            .map_or(Underdetermined, Exact)

    }

    /// Identity of a concrete specialization. A symbolic parameter anywhere
    /// inside an argument makes it a template, not a concrete instance.
    pub fn instance(&self, type_arguments: Vec<SemanticType>) -> Option<SemanticInstanceId> {
        (type_arguments.len() == self.generic_arity && !type_arguments.iter().any(SemanticType::has_type_parameters))
            .then(|| SemanticInstanceId { template: self.clone(), type_arguments })
    }
}

pub struct SemanticTemplateRead<'a> {
    pub query: SemanticQuery,
    pub result: SemanticLookup<Vec<SemanticTemplate<'a>>>,
}

pub struct SemanticTemplate<'a> {
    pub id: SemanticTemplateId,
    pub body: SemanticBody<'a>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SemanticOccurrenceRole {
    Expression,
    Place,
}

/// A prepared check-only container. Its children carry the types of
/// their authored values; the container has no runtime representation.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum AnalysisContainer {
    Record(Vec<String>),
    List,
}

/// Operation tags come from the same traversal that interns typed
/// operands. Projections and control operators have distinct semantics.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticOperation {
    Assign(Option<BinaryOperator>),
    Match, SelectValue, SelectUnit, Block,
    ConstructEnum, ConstructStruct, ConstructArray, GenerateArray, ConstructCallable,
    InvokeName, InvokePlace,
    ReadName, ReadMember, ProjectField,
    Integer, Float, Boolean, Char, Utf8, InvalidLiteral,
    RawAddress, CheckedAddress(ScalarReferenceMutability), LoadPlace, LoadIndexedPlace,
    Binary(BinaryOperator), Unary(UnaryOperator),
    NamedPlace, FieldPlace, IndirectPlace { explicit_raw: bool }, IndexedPlace,
}

impl SemanticOperation {
    pub(super) fn expression(expr: &ScalarExpression) -> Self {
        use ScalarExpression as E;
        match expr {
            E::Assignment(row) => Self::Assign(row.compound.as_ref().map(|c| c.operator)),
            E::Match { .. } => Self::Match,
            E::If { .. } => Self::SelectValue,
            E::UnitIf { .. } => Self::SelectUnit,
            E::Block(_) => Self::Block,
            E::EnumConstructor { .. } => Self::ConstructEnum,
            E::StructLiteral { .. } => Self::ConstructStruct,
            E::ArrayLiteral { .. } => Self::ConstructArray,
            E::GeneratedArray { .. } => Self::GenerateArray,
            E::CallableLiteral(_) => Self::ConstructCallable,
            E::Call { .. } => Self::InvokeName,
            E::IndexedCall { .. } => Self::InvokePlace,
            E::Name { .. } => Self::ReadName,
            E::Member { .. } => Self::ReadMember,
            E::ValueField { .. } => Self::ProjectField,
            E::Integer { .. } => Self::Integer,
            E::Float { .. } => Self::Float,
            E::Boolean { .. } => Self::Boolean,
            E::Char { .. } => Self::Char,
            E::Utf8 { .. } => Self::Utf8,
            E::InvalidInteger { .. } | E::InvalidFloat { .. } => Self::InvalidLiteral,
            E::RawAddress { .. } => Self::RawAddress,
            E::CheckedAddress { mutability, .. } => Self::CheckedAddress(*mutability),
            E::Dereference { .. } => Self::LoadPlace,
            E::IndexedRead { .. } => Self::LoadIndexedPlace,
            E::Binary { operator, .. } => Self::Binary(*operator),
            E::Unary { operator, .. } => Self::Unary(*operator),
        }
    }

    pub(super) fn place(place: &ScalarPlace) -> Self {
        match place {
            ScalarPlace::Name { .. } => Self::NamedPlace,
            ScalarPlace::Field { .. } => Self::FieldPlace,
            ScalarPlace::Dereference { raw_explicit, .. } => Self::IndirectPlace { explicit_raw: *raw_explicit },
            ScalarPlace::Index { .. } => Self::IndexedPlace,
        }
    }
}

/// Literal operands as values, without source spelling or diagnostic spans.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticConstant {
    Integer(BigInt),
    FloatBits(u64),
    Boolean(bool),
    Char(char),
    Utf8(Vec<u8>),
}

impl SemanticConstant {
    pub(super) fn from_expression(expression: &ScalarExpression) -> Option<Self> {
        Some(match expression {
            ScalarExpression::Integer { value, .. } => Self::Integer(value.clone()),
            ScalarExpression::Float { value, .. } => Self::FloatBits(value.to_bits()),
            ScalarExpression::Boolean { value, .. } => Self::Boolean(*value),
            ScalarExpression::Char { value, .. } => Self::Char(*value),
            ScalarExpression::Utf8 { value, .. } => Self::Utf8(value.clone()),
            _ => return None,
        })
    }
}

pub use reference::OccurrenceEdge as SemanticOperandRole;

/// Nodes are relative to the queried body or initializer snapshot. They are
/// not file positions and not persistent keys.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticNode {
    Expression(usize),
    Place(usize),
    Block(usize),
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SemanticOperand {
    pub parent: SemanticNode,
    pub role: SemanticOperandRole,
    pub child: SemanticNode,
}

#[derive(Debug, Default)]
pub(super) struct SemanticOperandCache {
    rows: std::sync::OnceLock<BTreeMap<SemanticNode, Vec<SemanticOperand>>>,
    qualified_array_context: std::sync::OnceLock<BTreeMap<usize, Option<usize>>>,
    qualified_array_fields: std::sync::OnceLock<BTreeMap<usize, Option<(usize, usize, usize)>>>,
    authored_indexed_places: std::sync::OnceLock<BTreeMap<usize, Option<SemanticAuthoredIndexedPlace>>>,
    binding_allocator_sites: std::sync::OnceLock<BTreeMap<usize, Option<(usize, usize, usize)>>>,
    match_scrutinees: std::sync::OnceLock<std::collections::BTreeSet<usize>>,
    value_field_indices: std::sync::OnceLock<BTreeMap<usize, Option<(usize, usize)>>>,
}

impl Clone for SemanticOperandCache {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl PartialEq for SemanticOperandCache {
    fn eq(&self, _other: &Self) -> bool {
        // This is a derived index over the separately compared authored
        // edges. Querying the index cannot change equality of Prepare data.
        true
    }
}

fn operand_index(
    structure: &reference::OccurrenceStructure,
) -> &BTreeMap<SemanticNode, Vec<SemanticOperand>> {
    use reference::{OccurrenceNode as N, OccurrenceParent as P};
    structure.semantic_operands.rows.get_or_init(|| {
        let mut index = BTreeMap::<_, Vec<_>>::new();
        for ((parent, role), child) in &structure.edges {
            let parent = match parent {
                P::Expression(id) => SemanticNode::Expression(id.0),
                P::Place(id) => SemanticNode::Place(id.0),
                P::Block(id) => SemanticNode::Block(id.0),
            };
            let child = match child {
                N::Expression(id) => SemanticNode::Expression(id.0),
                N::Place(id) => SemanticNode::Place(id.0),
                N::Block(id) => SemanticNode::Block(id.0),
            };
            index.entry(parent).or_default().push(SemanticOperand { parent, role: *role, child });
        }
        for row in index.values_mut() {
            row.sort_unstable();
        }
        index
    })
}

fn qualified_array_fields(structure: &reference::OccurrenceStructure) -> &BTreeMap<usize, Option<(usize, usize, usize)>> {
    use reference::{OccurrenceNode as N, OccurrenceParent as P};
    use SemanticOperandRole as Role;
    structure.semantic_operands.qualified_array_fields.get_or_init(|| {
        let mut index = BTreeMap::new();
        for ((parent, role), child) in &structure.edges {
            if let (P::Expression(literal), Role::AggregateFieldAllocator(position), N::Expression(allocator)) =
                (parent, role, child)
            {
                if let Some(N::Expression(value)) = structure.edges.get(&(*parent, Role::AggregateField(*position))) {
                    index.entry(value.0).and_modify(|entry| *entry = None)
                        .or_insert(Some((literal.0, *position, allocator.0)));
                }
            }
        }
        index
    })
}

/// Trace contextual storage only through the lanes that the selected
/// block actually publishes, never through a condition or an earlier item.
fn qualified_array_context<'a>(
    structure: &'a reference::OccurrenceStructure, occurrences: &[reference::OccurrenceMetadata],
) -> &'a BTreeMap<usize, Option<usize>> {
    use SemanticOperandRole as Role;
    use SemanticOperation as Op;
    structure.semantic_operands.qualified_array_context.get_or_init(|| {
        let mut context = BTreeMap::new();
        let mut pending = qualified_array_fields(structure).keys().map(|value| (*value, *value)).collect::<Vec<_>>();
        let mut visited = HashSet::new();
        while let Some((producer, authored)) = pending.pop() {
            if !visited.insert((producer, authored)) { continue; }
            context.entry(producer).and_modify(|existing| {
                if *existing != Some(authored) { *existing = None; }
            }).or_insert(Some(authored));
            let Some(operation) = occurrences.get(producer) else { continue; };
            let blocks = operand_row(structure, SemanticNode::Expression(producer));
            for block in blocks {
                let selected = match operation.operation {
                    Op::SelectValue => matches!(block.role, Role::ThenBranch | Role::ElseBranch),
                    Op::Block => block.role == Role::BlockBody,
                    Op::Match => matches!(block.role, Role::MatchArm(_)),
                    _ => false,
                };
                let SemanticNode::Block(ordinal) = block.child else { continue; };
                if !selected { continue; }
                let Some(region) = structure.blocks.get(ordinal) else { continue; };
                let mut outputs = region.final_outputs();
                if let Some(output) = outputs.next().filter(|output| output.output == 0) {
                    if outputs.next().is_none() { pending.push((output.expression.0, authored)); }
                }
            }
        }
        context
    })
}

/// Subset of ordinary contextual widening that has a checked fixed
/// source shape before emission. A call is only a candidate here; its
/// typed materialization query must validate the complete result ABI.
fn qualified_fixed_widening(
    structure: &reference::OccurrenceStructure, occurrences: &[reference::OccurrenceMetadata], value: usize,
) -> Option<u64> {
    use SemanticOperation as Op;
    if !matches!(occurrences.get(value)?.operation,
        Op::ReadName | Op::ReadMember | Op::LoadPlace | Op::LoadIndexedPlace | Op::ProjectField | Op::InvokeName)
        || !qualified_array_context(structure, occurrences).contains_key(&value)
    { return None; }
    let ScalarType::Array { length, .. } =
        structure.checked_types.expressions.get(&reference::OccurrenceOrdinal(value))? else { return None; };
    Some(*length)
}

fn authored_indexed_places<'a>(
    structure: &'a reference::OccurrenceStructure, occurrences: &[reference::OccurrenceMetadata],
) -> &'a BTreeMap<usize, Option<SemanticAuthoredIndexedPlace>> {
    use reference::{OccurrenceNode as N, OccurrenceParent as P};
    use SemanticOperandRole as Role;
    use SemanticOperation as Op;
    structure.semantic_operands.authored_indexed_places.get_or_init(|| {
        let mut index = BTreeMap::new();
        for ((parent, role), child) in &structure.edges {
            let N::Place(outer) = child else { continue; };
            let origin = match (parent, role) {
                (P::Block(block), Role::AssignmentDestination { item, destination }) =>
                    SemanticAuthoredIndexUse::BlockAssignment { block: block.0, item: *item, destination: *destination },
                (P::Expression(expression), Role::AssignmentExpressionDestination(destination)) =>
                    SemanticAuthoredIndexUse::ExpressionAssignment { expression: expression.0, destination: *destination },
                (P::Expression(expression), Role::IndexedCallablePlace)
                    if occurrences.get(expression.0).is_some_and(|row| row.operation == Op::InvokePlace) =>
                    SemanticAuthoredIndexUse::IndexedCall { expression: expression.0 },
                (P::Expression(expression), Role::ExpressionPlace) =>
                    match occurrences.get(expression.0).map(|row| row.operation) {
                        Some(Op::LoadIndexedPlace) => SemanticAuthoredIndexUse::IndexedRead { expression: expression.0 },
                        Some(Op::CheckedAddress(_)) => SemanticAuthoredIndexUse::CheckedAddress { expression: expression.0 },
                        _ => continue,
                    },
                _ => continue,
            };
            // The emitter's place path descends into PlaceBase only.
            // DereferencePointer/PlaceIndex expressions are independent
            // authored evaluations, never places on this path.
            let mut cursor = *outer;
            loop {
                if occurrences.get(cursor.0).is_some_and(|row| row.operation == Op::IndexedPlace) {
                    let use_site = SemanticAuthoredIndexedPlace { outer_place: outer.0, origin };
                    index.entry(cursor.0).and_modify(|existing| *existing = None).or_insert(Some(use_site));
                }
                let Some(N::Place(base)) = structure.edges.get(&(P::Place(cursor), Role::PlaceBase)) else { break; };
                cursor = *base;
            }
        }
        index
    })
}

/// Inverse of each canonical binding allocator operand, not an estimate
/// of where the backend might elide physical storage.
fn binding_allocator_sites(structure: &reference::OccurrenceStructure) -> &BTreeMap<usize, Option<(usize, usize, usize)>> {
    structure.semantic_operands.binding_allocator_sites.get_or_init(|| {
        let mut index = BTreeMap::new();
        for ((parent, role), child) in &structure.edges {
            if let (reference::OccurrenceParent::Block(block), SemanticOperandRole::BindingAllocator { item, position },
                reference::OccurrenceNode::Expression(operand)) = (parent, role, child)
            {
                index.entry(operand.0).and_modify(|entry| *entry = None)
                    .or_insert(Some((block.0, *item, *position)));
            }
        }
        index
    })
}

fn match_scrutinees(structure: &reference::OccurrenceStructure) -> &std::collections::BTreeSet<usize> {
    structure.semantic_operands.match_scrutinees.get_or_init(|| {
        structure.edges.iter().filter_map(|((_, role), child)| match (role, child) {
            (SemanticOperandRole::MatchScrutinee, reference::OccurrenceNode::Expression(ordinal)) => Some(ordinal.0),
            _ => None,
        }).collect()
    })
}

fn value_field_indices(structure: &reference::OccurrenceStructure) -> &BTreeMap<usize, Option<(usize, usize)>> {
    structure.semantic_operands.value_field_indices.get_or_init(|| {
        let mut index = BTreeMap::new();
        for ((parent, role), child) in &structure.edges {
            if let (reference::OccurrenceParent::Expression(parent), SemanticOperandRole::ValueFieldIndex(position),
                reference::OccurrenceNode::Expression(child)) = (parent, role, child)
            {
                index.entry(child.0).and_modify(|row| *row = None).or_insert(Some((parent.0, *position)));
            }
        }
        index
    })
}

fn operand_graph(structure: &reference::OccurrenceStructure) -> Vec<SemanticOperand> {
    operand_index(structure).values().flatten().copied().collect()
}

fn operand_row(structure: &reference::OccurrenceStructure, parent: SemanticNode) -> &[SemanticOperand] {
    operand_index(structure).get(&parent).map_or(&[][..], Vec::as_slice)
}

/// Each address returned here is local to this prepared body. A consumer must
/// not retain it as cross-revision identity without established correspondence.
pub struct SemanticOccurrence<'a> {
    pub ordinal: usize,
    pub provenance: ByteSpan,
    pub role: SemanticOccurrenceRole,
    pub operation: SemanticOperation,
    pub constant: Option<&'a SemanticConstant>,
    pub resolved_type: Option<&'a ScalarType>,
    pub call_target: Option<&'a ResolvedCallTarget>,
    pub initializer_call: Option<SemanticInitializationCall<'a>>,
    pub symbol: Option<&'a SemanticSymbolId>,
    pub storage: Option<SemanticStorage<'a>>,
}

/// Immediate effect of evaluating this operation. This is not transitive,
/// is not an alias or liveness verdict, and does not authorize elimination.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticEffect {
    Read, Write, ReadWrite,
    FormRawAddress, FormCheckedAddress(ScalarReferenceMutability),
    Allocate, Release, ReleaseRegion, Invalidate, Rebind,
    Panic, ObserveArtifact, DeclareArtifact, ObserveExtent, ObserveLayout, ObserveRegion,
    Invoke, InvocationRepeated,
}

impl SemanticOccurrence<'_> {
    pub fn immediate_effect(&self) -> Option<SemanticEffect> {
        use SemanticEffect as E;
        use SemanticOperation as O;
        let core = self.call_target.and_then(|target| match target {
            ResolvedCallTarget::Core(op) => Some(*op),
            _ => None,
        }).or_else(|| self.initializer_call.as_ref().and_then(SemanticInitializationCall::core_operation));
        if let Some(core) = core {
            use CoreOperationId as C;
            return match core {
                C::Alloc => Some(E::Allocate),
                C::Free => Some(E::Release),
                C::FreeAll => Some(E::ReleaseRegion),
                C::Invalidate => Some(E::Invalidate),
                C::Rebind => Some(E::Rebind),
                C::Load => Some(E::Read),
                C::Store => Some(E::Write),
                C::SystemPanic => Some(E::Panic),
                C::ThisArtifactId => Some(E::ObserveArtifact),
                C::DeclareArtifact => Some(E::DeclareArtifact),
                C::ArrayLen => Some(E::ObserveExtent),
                C::SizeOf | C::AlignOf => Some(E::ObserveLayout),
                C::GlobalRegion => Some(E::ObserveRegion),
                C::IntTrunc | C::IntExtend | C::UintToFloat | C::SintToFloat
                | C::FloatToSintTrunc | C::FloatToUintTrunc | C::FloatTrunc | C::FloatExtend
                | C::Bitcast | C::Offset | C::PointerCast | C::AddWrapping | C::SubWrapping
                | C::MulWrapping | C::DivTrunc | C::Rem | C::FloatFloor | C::FloatCeil
                | C::FloatRoundNearest | C::Require | C::Narrow | C::Source | C::CompParam => None,
            };
        }
        if self.storage == Some(SemanticStorage::Null) {
            return None;
        }
        match self.operation {
            O::Assign(Some(_)) => Some(E::ReadWrite),
            O::Assign(None) => Some(E::Write),
            O::ReadName | O::ReadMember | O::LoadPlace | O::LoadIndexedPlace => Some(E::Read),
            O::RawAddress => Some(E::FormRawAddress),
            O::CheckedAddress(mutability) => Some(E::FormCheckedAddress(mutability)),
            O::InvokeName | O::InvokePlace => Some(E::Invoke),
            O::GenerateArray => Some(E::InvocationRepeated),
            _ => None,
        }
    }
}

pub struct SemanticBodyRead<'a> {
    pub query: SemanticQuery,
    pub result: SemanticLookup<SemanticBody<'a>>,
}

pub struct SemanticBody<'a> {
    id: SemanticBodyId,
    declaration: &'a ScalarFunction,
    provenance: &'a SourceIdentity,
    pub(super) prepared: &'a reference::FunctionCallSites,
    template: Option<SemanticTemplateId>,
    symbols: &'a SemanticModuleIndex,
    project: &'a ScalarProject,
}

/// The caller names a graph lineage and its successive accepted revisions.
/// An event can have the same bytes as an earlier event. The source content
/// hash is provenance, and is never substituted for this revision identity.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SemanticRevision {
    pub lineage: String,
    pub event: u64,
}

impl SemanticRevision {
    fn follows(&self, prior: &Self) -> bool {
        self.lineage == prior.lineage
            && (self.event == prior.event || prior.event.checked_add(1) == Some(self.event))
    }
}

/// Identity of an individual occurrence from its first unequivocally known
/// snapshot. Sharing a textual spelling or prepared type does not merge two
/// occurrences. The birth revision does not stand for current provenance.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticOccurrenceId {
    owner: SemanticExecutionId,
    birth_revision: SemanticRevision,
    birth_ordinal: usize,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
enum SemanticExecutionId {
    Callable { body: SemanticBodyId, template: Option<SemanticTemplateId> },
    Initialization(SemanticModuleId),
    Closure(SemanticClosureIdentity),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
enum SemanticClosureOwner {
    Callable { body: SemanticBodyId, template: Option<SemanticTemplateId> },
    Initialization(SemanticModuleId),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticStorageIdentity {
    body: SemanticBodyId,
    template: Option<SemanticTemplateId>,
    birth_revision: SemanticRevision,
    slot: SemanticLocalSlot,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticClosureIdentity {
    owner: SemanticClosureOwner,
    birth_revision: SemanticRevision,
    path: Vec<SemanticClosureSite>,
}

pub struct SemanticBodySnapshot<'a> {
    current: SemanticRevision,
    birth_revision: SemanticRevision,
    local_slots: BTreeSet<SemanticLocalSlot>,
    closure_sites: BTreeSet<SemanticClosureSite>,
    body: SemanticBodyId,
    template: Option<SemanticTemplateId>,
    declaration: &'a ScalarFunction,
    prepared: &'a reference::FunctionCallSites,
    symbols: &'a SemanticModuleIndex,
    project: &'a ScalarProject,
}

impl SemanticBodySnapshot<'_> {
    pub fn storage_id(&self, slot: SemanticLocalSlot) -> Option<SemanticStorageIdentity> {
        self.local_slots.contains(&slot).then(|| SemanticStorageIdentity {
            body: self.body.clone(), template: self.template.clone(),
            birth_revision: self.birth_revision.clone(), slot,
        })
    }

    pub fn closure_id(&self, site: SemanticClosureSite) -> Option<SemanticClosureIdentity> {
        self.closure_sites.contains(&site).then(|| SemanticClosureIdentity {
            owner: SemanticClosureOwner::Callable { body: self.body.clone(), template: self.template.clone() },
            birth_revision: self.birth_revision.clone(), path: vec![site],
        })
    }

    pub fn place_id(&self, ordinal: usize) -> Option<SemanticOccurrenceId> {
        (self.prepared.occurrences.get(ordinal).is_some_and(|row| row.role == reference::OccurrenceRole::Place))
            .then(|| self.occurrence_id(ordinal)).flatten()
    }

    pub fn occurrence_id(&self, ordinal: usize) -> Option<SemanticOccurrenceId> {
        self.prepared.occurrences.get(ordinal).map(|_| SemanticOccurrenceId {
            owner: SemanticExecutionId::Callable { body: self.body.clone(), template: self.template.clone() },
            birth_revision: self.birth_revision.clone(),
            birth_ordinal: ordinal,
        })
    }
}

/// Structural comparison uses transient identity shapes but never retains
/// a second tree in a snapshot. Lowering's stricter identity is unchanged.
fn lineage_shape(source: &ScalarBlock) -> ScalarBlockIdentity {
    fn place(value: &mut ScalarPlaceIdentity) {
        use ScalarPlaceIdentity as P;
        match value {
            P::Name(_) => {},
            P::Field(base, _) => place(base),
            P::Dereference(pointer) => expression(pointer),
            P::Index(base, index) => {
                place(base);
                expression(index);
            }
        }
    }

    fn expression(value: &mut ScalarExpressionIdentity) {
        use ScalarExpressionIdentity as E;
        match value {
            E::CallableLiteral(span, _, body) => { *span = ByteSpan::new(0, 0); block(body); }
            E::Assignment(_, places, values) => { places.iter_mut().for_each(place); values.iter_mut().for_each(expression); }
            E::EnumConstructor(_, _, args) | E::ArrayLiteral(args) | E::Call(_, _, _, args) => args.iter_mut().for_each(expression),
            E::Match(main, arms) => {
                expression(main);
                for (_, _, arm) in arms { block(arm); }
            }
            E::ValueField(receiver, _, indexes) => { expression(receiver); indexes.iter_mut().for_each(expression); }
            E::RawAddress(p) | E::CheckedAddress(_, p) | E::Dereference(p) | E::IndexedRead(p) => place(p),
            E::StructLiteral(fields) => { for (_, value) in fields { expression(value); } }
            E::AllocatorQualifiedStructLiteral(fields) => {
                for (_, allocator, value) in fields {
                    if let Some(allocator) = allocator { expression(allocator); }
                    expression(value);
                }
            }
            E::GeneratedArray(left, right) | E::Binary(_, left, right) => { expression(left); expression(right); }
            E::IndexedCall(p, args) => { place(p); args.iter_mut().for_each(expression); }
            E::Unary(_, value) => expression(value),
            E::If(value, yes, no) => { expression(value); block(yes); block(no); }
            E::UnitIf(value, yes) => { expression(value); block(yes); }
            E::Block(value) => block(value),
            _ => {},
        }
    }

    fn block(body: &mut ScalarBlockIdentity) {
        for item in &mut body.items {
            use ScalarBlockItemIdentity as I;
            match item {
                I::LocalFunction(span, _, _, _, body) => { *span = ByteSpan::new(0, 0); block(body); }
                I::LocalBinding(_, _, value, _) | I::Expression(value) => expression(value),
                I::Assignment(_, places, values) => {
                    places.iter_mut().for_each(place);
                    values.iter_mut().for_each(expression);
                }
            }
        }
        for (_, _, output) in &mut body.final_output_values { expression(output); }
    }

    let mut shape = scalar_block_identity(source);
    block(&mut shape);
    shape
}

/// Executed module items in Prepare order, including namespace dispatch.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticInitializationStep {
    Dispatch { item: usize, binding: String, target: Option<SemanticModuleId> },
    Binding { item: usize },
    Evaluate { item: usize },
}

/// The checked invocation receives a typed target even when its invocation
/// mechanism differs from that used inside an ordinary callable.
pub struct SemanticInitializationCall<'a>(&'a control::ModuleInitializationCallTarget);

impl SemanticInitializationCall<'_> {
    pub fn core_operation(&self) -> Option<CoreOperationId> {
        match self.0 {
            control::ModuleInitializationCallTarget::Core(op) => Some(*op),
            _ => None,
        }
    }

    pub fn declaration_provenance(&self) -> Option<&SourceSpan> {
        use control::ModuleInitializationCallTarget as Target;
        match self.0 {
            Target::Direct { declaration, .. } | Target::Generic { declaration, .. }
            | Target::Extern(declaration) | Target::CallableBinding(declaration) => Some(declaration),
            Target::CallableField { receiver, .. } => Some(receiver),
            Target::Core(_) => None,
        }
    }
}

pub struct SemanticInitializationRead<'a> {
    pub query: SemanticQuery,
    pub result: SemanticLookup<SemanticInitialization<'a>>,
}

pub struct SemanticInitialization<'a> {
    module: SemanticModuleId,
    region: &'a control::ModuleInitializationRegion,
    topology: &'a control::ModuleInitializationTopology,
    symbols: &'a SemanticModuleIndex,
    project: &'a ScalarProject,
}

impl<'a> SemanticInitialization<'a> {
    pub fn module_id(&self) -> &SemanticModuleId { &self.module }

    /// Data operands and authored roles, independent of CFG reachability.
    pub fn operand_graph(&self) -> Vec<SemanticOperand> {
        operand_graph(&self.topology.structure)
    }

    pub fn closure(&self, site: SemanticClosureSite) -> SemanticLookup<SemanticClosure<'a>> {
        lexical::initializer_closure(self, site)
    }

    pub fn flow(&self) -> SemanticFlow {
        flow::graph(&self.topology.structure, &self.topology.occurrences, Some(self.region), |ordinal| {
            matches!(self.topology.call_targets.get(&reference::OccurrenceOrdinal(ordinal)),
                Some(control::ModuleInitializationCallTarget::Core(CoreOperationId::SystemPanic)))
        })
    }

    pub fn canonical_type(&self, ordinal: usize) -> Option<SemanticType> {
        let row = self.topology.occurrences.get(ordinal)?;
        let (_, ty) = checked_occurrence_type(
            &self.topology.structure, row.role, reference::OccurrenceOrdinal(ordinal),
        );
        self.symbols.resolved_type(self.project, ty?)
    }

    pub fn projection(&self, ordinal: usize) -> Option<SemanticProjection> {
        projection::initialization(self, ordinal)
    }

    pub fn invocation(&self, ordinal: usize) -> SemanticLookup<SemanticInvocation> {
        invocation::initialization(self, ordinal)
    }

    pub fn steps(&self) -> impl Iterator<Item = SemanticInitializationStep> + '_ {
        use control::{ModuleInitializationStepKind as Step, NamespaceTarget};
        self.region.steps.iter().map(|step| match &step.kind {
            Step::NamespaceDispatch { binding, target, .. } => {
                let target = match target {
                    NamespaceTarget::Bound(source) => Some(source.into()),
                    NamespaceTarget::Unbound => None,
                };
                SemanticInitializationStep::Dispatch { item: step.item, binding: binding.clone(), target }
            }
            Step::BindingInitialization => SemanticInitializationStep::Binding { item: step.item },
            Step::ExecutableItem => SemanticInitializationStep::Evaluate { item: step.item },
        })
    }

    pub fn occurrences(&self) -> impl Iterator<Item = SemanticOccurrence<'a>> + '_ {
        self.topology.occurrences.iter().enumerate().map(|(ordinal, row)| {
            let key = reference::OccurrenceOrdinal(ordinal);
            let (role, resolved_type) = checked_occurrence_type(&self.topology.structure, row.role, key);
            let call = self.topology.call_targets.get(&key).map(SemanticInitializationCall);
            let symbol = call.as_ref().and_then(|call| match call.0 {
                control::ModuleInitializationCallTarget::CallableField { .. } => None,
                _ => call.declaration_provenance()
                    .and_then(|origin| self.symbols.symbol(&origin.source, origin.range)),
            });
            SemanticOccurrence {
                ordinal,
                provenance: row.span,
                role,
                operation: row.operation,
                constant: self.topology.structure.constants.get(&key),
                resolved_type,
                call_target: None,
                initializer_call: call,
                symbol,
                storage: storage::initialization(self, key),
            }
        })
    }

    pub fn call_outputs(&self, ordinal: usize) -> Option<&'a ScalarOutputSequence> {
        Some(&self.topology.checked_call_signatures.get(&reference::OccurrenceOrdinal(ordinal))?.outputs)
    }
}

fn checked_occurrence_type(
    structure: &reference::OccurrenceStructure,
    role: reference::OccurrenceRole,
    ordinal: reference::OccurrenceOrdinal,
) -> (SemanticOccurrenceRole, Option<&ScalarType>) {
    match role {
        reference::OccurrenceRole::Expression =>
            (SemanticOccurrenceRole::Expression, structure.checked_types.expressions.get(&ordinal)),
        reference::OccurrenceRole::Place =>
            (SemanticOccurrenceRole::Place, structure.checked_types.places.get(&ordinal)),
    }
}

/// Explicit assignment stages from the Prepare topology. Output projection
/// may refer to the same producer more than once; it is not reevaluation.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticAssignment {
    pub compound: Option<BinaryOperator>,
    pub evaluations: Vec<usize>,
    pub outputs: Vec<(usize, usize)>,
    pub discarded_outputs: Vec<(usize, usize)>,
    pub unresolved_producer_arities: Vec<usize>,
    pub destinations: Vec<usize>,
    pub resume: (usize, usize),
}

impl SemanticAssignment {
    fn from_group(assignment: &control::AssignmentGroup) -> Self {
        let continuation = assignment.continuation();
        Self {
            compound: assignment.compound,
            evaluations: assignment.rhs_evaluations().map(|row| row.expression.0).collect(),
            outputs: assignment.selected_outputs().map(|row| (row.producer.expression.0, row.output)).collect(),
            discarded_outputs: assignment.discarded_outputs().map(|row| (row.producer.expression.0, row.output)).collect(),
            unresolved_producer_arities: assignment.rhs_evaluations()
                .filter(|row| row.exact_output_count.is_none()).map(|row| row.expression.0).collect(),
            destinations: assignment.destinations().map(|row| row.destination.0).collect(),
            resume: (continuation.block.0, continuation.item),
        }
    }
}

/// Prepared expression assignment, publishing the previous value lanes.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticExpressionAssignment {
    pub compound: Option<BinaryOperator>,
    pub outputs: Vec<(usize, usize)>,
    pub discarded_outputs: Vec<(usize, usize)>,
    pub unresolved_producer_arities: Vec<usize>,
    pub destinations: Vec<usize>,
}

impl SemanticExpressionAssignment {
    pub(super) fn from_prepared(
        compound: Option<BinaryOperator>,
        evaluations: Vec<control::AssignmentEvaluation>,
        destinations: Vec<reference::OccurrenceOrdinal>,
    ) -> Self {
        Self {
            compound,
            outputs: evaluations.iter().flat_map(|producer|
                (0..producer.output_count).map(move |lane| (producer.expression.0, lane))).collect(),
            discarded_outputs: evaluations.iter().flat_map(|producer|
                (producer.output_count..producer.exact_output_count.unwrap_or(0))
                    .map(move |lane| (producer.expression.0, lane))).collect(),
            unresolved_producer_arities: evaluations.iter().filter(|row| row.exact_output_count.is_none())
                .map(|row| row.expression.0).collect(),
            destinations: destinations.into_iter().map(|destination| destination.0).collect(),
        }
    }
}

/// Structural initialization steps. These describe evaluation rather than
/// deciding ownership, aliasing or whether a particular branch is reachable.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticBindingStep {
    Uninitialized,
    Values { primary: usize, secondary: Vec<SemanticBindingValue> },
    AllocationExtent(Vec<(usize, usize)>),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticBindingValue {
    Evaluate { position: usize, occurrence: usize },
    Project { output: usize },
}

impl SemanticBindingStep {
    fn from_prepared(initialization: &control::BindingInitialization) -> Self {
        match initialization {
            control::BindingInitialization::UninitializedRaw => Self::Uninitialized,
            control::BindingInitialization::Outputs(values) =>
                Self::Values {
                    primary: values.primary.0,
                    secondary: values.secondary.iter().map(|value| match value {
                        control::BindingOutput::Evaluate { position, expression } =>
                            SemanticBindingValue::Evaluate { position: *position, occurrence: expression.0 },
                        control::BindingOutput::ProjectPrimary { output } =>
                            SemanticBindingValue::Project { output: *output },
                    }).collect(),
                },
            control::BindingInitialization::Allocation { lengths } =>
                Self::AllocationExtent(lengths.iter().map(|length| (length.position, length.expression.0)).collect()),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticMaterialization {
    Infallible,
    BeforeInitializer,
    GeneratedArray,
}

impl SemanticMaterialization {
    fn from_prepared(value: control::BindingMaterialization) -> Self {
        match value {
            control::BindingMaterialization::Infallible => Self::Infallible,
            control::BindingMaterialization::BeforeInitializer => Self::BeforeInitializer,
            control::BindingMaterialization::GeneratedArray => Self::GeneratedArray,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticBindingReceiver {
    pub position: usize,
    pub storage: SemanticStorageFact,
    pub ty: SemanticType,
    pub allocator: Option<SemanticNode>,
}

/// Structural binding facts with exactly prepared receivers and operands.
/// This fact does not decide allocation placement, lifetimes or moves.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticBindingInstall {
    pub receivers: Vec<SemanticBindingReceiver>,
    pub initialization: SemanticBindingStep,
    pub materialization: SemanticMaterialization,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SemanticBlockStep {
    ConstructCallable { item: usize },
    Bind { item: usize, receivers: Vec<String>, initialization: SemanticBindingStep },
    Evaluate { item: usize, occurrence: usize },
    PublishOutput { item: usize, output: usize, occurrence: usize },
    Assign { item: usize, stages: SemanticAssignment },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SemanticControl {
    Branch {
        occurrence: usize,
        condition: usize,
        yes: usize,
        no: Option<usize>,
        join: usize,
    },
    ShortCircuit {
        occurrence: usize,
        left: usize,
        right: usize,
        evaluate_right_when: bool,
        bypass: bool,
        join: usize,
    },
}

impl<'a> SemanticBody<'a> {
    /// Data operands and authored roles, independent of CFG reachability.
    pub fn operand_graph(&self) -> Vec<SemanticOperand> {
        operand_graph(&self.prepared.structure)
    }

    pub fn id(&self) -> &SemanticBodyId { &self.id }
    pub fn template_id(&self) -> Option<&SemanticTemplateId> { self.template.as_ref() }
    pub fn provenance(&self) -> &SourceIdentity { self.provenance }

    pub fn closure(&self, site: SemanticClosureSite) -> SemanticLookup<SemanticClosure<'a>> {
        lexical::callable_closure(self.prepared, self.symbols, self.project, site)
    }

    pub fn flow(&self) -> SemanticFlow {
        callable_flow(self.prepared)
    }

    pub fn projection(&self, ordinal: usize) -> Option<SemanticProjection> {
        projection::callable(self.prepared, self.symbols, self.project, ordinal)
    }

    pub fn canonical_type(&self, ordinal: usize) -> Option<SemanticType> {
        let row = self.prepared.occurrences.get(ordinal)?;
        let (_, ty) = checked_occurrence_type(
            &self.prepared.structure, row.role, reference::OccurrenceOrdinal(ordinal),
        );
        self.symbols.resolve_bound_type(self.project, ty?, &self.prepared.boundary.generics)
    }

    /// Observe operand roles for a single current node, including an empty
    /// list for a real leaf. Nonexistent or mismatched nodes are not leaves.
    pub fn operands(&self, parent: SemanticNode) -> Option<Vec<SemanticOperand>> {
        let correct = match parent {
            SemanticNode::Block(ordinal) => self.prepared.structure.blocks.get(ordinal).is_some(),
            SemanticNode::Expression(ordinal) => self.prepared.occurrences.get(ordinal)
                .is_some_and(|row| row.role == reference::OccurrenceRole::Expression),
            SemanticNode::Place(ordinal) => self.prepared.occurrences.get(ordinal)
                .is_some_and(|row| row.role == reference::OccurrenceRole::Place),
        };
        correct.then(|| operand_row(&self.prepared.structure, parent).to_vec())
    }

    pub fn invocation(&self, ordinal: usize) -> SemanticLookup<SemanticInvocation> {
        invocation::callable(self.prepared, self.symbols, self.project, ordinal)
    }

    /// Carry identities forward when the enclosing declaration and its exact
    /// occurrence correspondence are established by unchanged rooted topology.
    /// No pair is inferred from equal spans, similar text, or matching type
    /// alone. On edited topology this path deliberately creates new identities;
    /// later CST lineage can establish mappings at a finer granularity.
    pub fn snapshot(
        &self, current: SemanticRevision, previous: Option<&SemanticBodySnapshot<'_>>,
    ) -> SemanticBodySnapshot<'a> {
        let local_slots = self.prepared.structure.binding_slots.values().filter_map(|slot| *slot).collect();
        let mut closure_sites = BTreeSet::new();
        for (block, region) in self.prepared.structure.blocks.iter().enumerate() {
            for row in &region.items {
                if matches!(row.kind, control::BlockItemKind::ClosureConstruction { .. }) {
                    closure_sites.insert(SemanticClosureSite::LocalFunction { block, item: row.position });
                }
            }
        }
        closure_sites.extend(self.prepared.occurrences.iter().enumerate().filter_map(|(occurrence, row)|
            (row.operation == SemanticOperation::ConstructCallable)
                .then_some(SemanticClosureSite::Literal { occurrence })));
        let matches = previous.filter(|old| {
            current.follows(&old.current)
                && old.body == self.id
                && old.template == self.template
                && old.declaration.parameters == self.declaration.parameters
                && old.prepared.structure.edges == self.prepared.structure.edges
                && old.prepared.occurrences.iter().map(|row| (row.role, row.operation)).eq(
                    self.prepared.occurrences.iter().map(|row| (row.role, row.operation))
                )
                && scalar_type_identity(&old.declaration.signature) == scalar_type_identity(&self.declaration.signature)
                && lineage_shape(&old.declaration.body) == lineage_shape(&self.declaration.body)
                && old.local_slots == local_slots
                && old.closure_sites == closure_sites
        });
        SemanticBodySnapshot {
            birth_revision: matches.map_or_else(|| current.clone(), |old| old.birth_revision.clone()),
            current,
            local_slots,
            closure_sites,
            body: self.id.clone(),
            template: self.template.clone(),
            declaration: self.declaration,
            prepared: self.prepared,
            symbols: self.symbols,
            project: self.project,
        }
    }

    pub fn root_block(&self) -> usize {
        self.prepared.structure.root.0
    }

    /// The statements in actual evaluation order. Nested branches refer to
    /// these same block ordinals and their expressions share the occurrence
    /// table, so consumers do not rediscover lowering by walking the CST.
    pub fn block_steps(&self, block: usize) -> Option<Vec<SemanticBlockStep>> {
        let prepared = self.prepared;
        let region = prepared.structure.blocks.get(block)?;
        let mut steps = Vec::with_capacity(region.items.len());
        for row in &region.items {
            use control::BlockItemKind::*;
            use SemanticBlockStep as S;
            let item = row.position;
            steps.push(match &row.kind {
                ClosureConstruction { .. } => S::ConstructCallable { item },
                Binding(binding) => {
                    let initialization = SemanticBindingStep::from_prepared(&binding.initialization);
                    S::Bind {
                        item,
                        receivers: binding.receivers().iter().map(|receiver| receiver.name.clone()).collect(),
                        initialization,
                    }
                }
                Evaluation { expression } => S::Evaluate { item, occurrence: expression.0 },
                FinalOutput(slot) => S::PublishOutput {
                    item,
                    output: slot.output,
                    occurrence: slot.expression.0,
                },
                Assignment { group } => S::Assign {
                    item,
                    stages: self.assignment(group.block, group.item)?,
                },
            });
        }
        Some(steps)
    }

    fn assignment(&self, block: reference::BlockOrdinal, item: usize) -> Option<SemanticAssignment> {
        self.prepared.assignments.get(&(block, item)).map(SemanticAssignment::from_group)
    }

    /// Observe the ordered evaluation/projection/destination groups in one
    /// lexical block. An absent block is different from a block with no groups.
    pub fn assignments(&self, block: usize) -> Option<Vec<SemanticAssignment>> {
        let prepared = self.prepared;
        let region = prepared.structure.blocks.get(block)?;
        let mut rows = Vec::new();
        for item in &region.items {
            let control::BlockItemKind::Assignment { group } = &item.kind else { continue; };
            rows.push(self.assignment(group.block, group.item)?);
        }
        Some(rows)
    }

    /// Prepared branch and short-circuit topology, including the actual joins.
    /// Returns a canonical occurrence ordering independent of HashMap iteration.
    pub fn branches(&self) -> Vec<SemanticControl> {
        let prepared = self.prepared;
        let mut rows = BTreeMap::new();
        for (ordinal, region) in &prepared.conditionals {
            use control::ConditionalRegion::*;
            let (condition, yes, no, join) = match region {
                Value { condition, then_block, else_block, resume, .. } =>
                    (condition.0, then_block.0, Some(else_block.0), resume.0),
                Unit { condition, then_block, fallthrough, .. } =>
                    (condition.0, then_block.0, None, fallthrough.0),
            };
            rows.insert(ordinal.0, SemanticControl::Branch {
                occurrence: ordinal.0, condition, yes, no, join,
            });
        }
        for (ordinal, region) in &prepared.short_circuits {
            rows.insert(ordinal.0, SemanticControl::ShortCircuit {
                occurrence: ordinal.0,
                left: region.left.0,
                right: region.right.0,
                evaluate_right_when: region.evaluate_right_when,
                bypass: region.bypass,
                join: region.join.0,
            });
        }
        rows.into_values().collect()
    }

    /// Canonically resolved semantic data, not a second CST walk or a Build verdict.
    pub fn occurrences(&self) -> impl Iterator<Item = SemanticOccurrence<'a>> + '_ {
        callable_occurrences(self.prepared, self.symbols)
    }
}

fn callable_flow(body: &reference::FunctionCallSites) -> SemanticFlow {
        let terminal = body.call_occurrences.iter().filter_map(|call| {
            matches!(body.sites[call.site].target, ResolvedCallTarget::Core(CoreOperationId::SystemPanic))
                .then_some(call.ordinal.0)
        }).collect::<HashSet<_>>();
        flow::graph(&body.structure, &body.occurrences, None, |ordinal| terminal.contains(&ordinal))
    }

fn callable_occurrences<'a>(
    body: &'a reference::FunctionCallSites, symbols: &'a SemanticModuleIndex,
) -> impl Iterator<Item = SemanticOccurrence<'a>> + 'a {
        // The Prepare walk registers calls before visiting their arguments.
        // A monotone cursor over those ordinals avoids copying a lookup index
        // every time a consumer iterates the prepared body.
        let mut calls = body.call_occurrences.iter().peekable();
        body.occurrences.iter().enumerate().map(move |(i, row)| {
            let ordinal = reference::OccurrenceOrdinal(i);
            let (role, resolved_type) = checked_occurrence_type(&body.structure, row.role, ordinal);
            use reference::PlainNameIdentity;
            let target = calls.next_if(|row| row.ordinal == ordinal)
                .map(|call| &body.sites[call.site].target)
                .or_else(|| body.allocation_length_call_targets.get(&ordinal));
            let symbol = match target {
                Some(ResolvedCallTarget::ModuleCallable { source, declaration_span, .. }
                    | ResolvedCallTarget::ExternCallable { source, declaration_span }) =>
                    symbols.symbol(source, *declaration_span),
                _ => match body.prepared_plain_name(ordinal) {
                    Some(PlainNameIdentity::ModuleValue(origin)) =>
                        symbols.symbol(&origin.source, origin.range),
                    _ => body.prepared_qualified_value(ordinal)
                        .and_then(|origin| symbols.symbol(&origin.source, origin.range)),
                },
            };
            SemanticOccurrence {
                ordinal: i,
                provenance: row.span,
                role,
                operation: row.operation,
                constant: body.structure.constants.get(&ordinal),
                resolved_type,
                call_target: target,
                initializer_call: None,
                symbol,
                storage: storage::callable(body, symbols, ordinal),
            }
        })
    }

#[cfg(test)]
mod tests;
