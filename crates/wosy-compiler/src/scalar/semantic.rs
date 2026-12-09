//! Build-independent queries over resolved Prepare data.
//!
//! Addresses and result values omit byte positions and file revisions. The
//! current snapshot's diagnostics may use provenance independently.

use super::*;
use serde::{Deserialize, Serialize};

mod flow;
mod invocation;
mod projection;
pub use projection::SemanticProjection;
pub use invocation::{SemanticInvocation, SemanticInvocationSignature, SemanticInvocationTarget};
mod lexical;
mod storage;
pub(super) mod nominal;
pub use nominal::{SemanticDefinition, SemanticField, SemanticLayout, SemanticNominalId, SemanticNominalKind, SemanticVariant};
pub use storage::{SemanticLocalSlot, SemanticStorage};
pub use lexical::{SemanticCapture, SemanticClosure, SemanticClosureSite};
pub use flow::{SemanticAssignmentSite, SemanticFlow, SemanticFlowEdge, SemanticFlowGuard, SemanticFlowPoint};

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

/// A named lookup, also an address for an absent result. A lookup records the
/// actual scope read, rather than only naming a declaration when it succeeds.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticQuery {
    ModuleMember { module: SemanticModuleId, name: String },
    OrdinaryBody(SemanticBodyId),
    ModuleInitialization(SemanticModuleId),
    CallableTemplates(SemanticBodyId),
    InitializationSteps(SemanticModuleId),
    NamespaceTarget { module: SemanticModuleId, binding: String },
    TargetLayout(SemanticModuleId),
    NominalDefinition(SemanticNominalId),
    NominalLayout(SemanticNominalId),
    /// An operation at a snapshot-relative position, not a claim that the
    /// occurrence itself survives a structural edit.
    Operation { template: SemanticTemplateId, ordinal: usize },
    Invocation { template: SemanticTemplateId, ordinal: usize },
    Projection { template: SemanticTemplateId, ordinal: usize },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticLookup<T> {
    Found(T),
    Absent,
    /// More than one instance matches this address. Never guess a revision.
    AmbiguousModule,
    /// The accepted legacy preparation contains data not expressible as the
    /// queried fact. Distinct from a negative lookup.
    Unavailable,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticRead<T> {
    pub query: SemanticQuery,
    pub result: SemanticLookup<T>,
}

/// The part of the query contract that can be compared across revisions
/// without consulting byte locations or an analysis verdict.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticFact {
    MemberType(SemanticType),
    CallableTemplates(Vec<SemanticTemplateId>),
    InitializationSteps(Vec<SemanticInitializationStep>),
    NamespaceTarget(SemanticModuleId),
    TargetLayout(ScalarTargetLayout),
    Definition(SemanticDefinition),
    Layout(SemanticLayout),
    Operation { operation: SemanticOperation, ty: SemanticType, constant: Option<SemanticConstant> },
    Invocation(SemanticInvocation),
    Projection(SemanticProjection),
}

/// Version of the portable query/result contract, not a cache version.
pub const SEMANTIC_QUERY_CONTRACT: u32 = 1;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticReceipt {
    pub contract: u32,
    pub query: SemanticQuery,
    pub result: SemanticLookup<SemanticFact>,
}

/// Actual reads issued against exactly one accepted Prepare snapshot.
pub struct SemanticQuerySession<'a> {
    prepared: &'a PreparedScalarProject,
    receipts: SemanticReads,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SemanticReads {
    rows: BTreeMap<SemanticQuery, SemanticLookup<SemanticFact>>,
}

impl<'a> SemanticQuerySession<'a> {
    pub(super) fn new(prepared: &'a PreparedScalarProject) -> Self {
        Self { prepared, receipts: SemanticReads::default() }
    }

    pub fn read(&mut self, query: SemanticQuery) -> SemanticLookup<SemanticFact> {
        let fact = compare_query(self.prepared, &query);
        self.receipts.rows.insert(query, fact.clone());
        if let SemanticLookup::Found(SemanticFact::Invocation(row)) = &fact {
            if let Some(owner) = invocation_candidates(row) {
                self.read(SemanticQuery::CallableTemplates(owner));
            }
        }
        fact
    }

    /// Resolve through the exact namespace selected by the prepared package
    /// graph. If the binding is absent, no target-member read is recorded.
    pub fn namespace_member(
        &mut self, module: &SemanticModuleId, binding: &str, name: &str,
    ) -> SemanticLookup<SemanticFact> {
        match self.read(SemanticQuery::NamespaceTarget { module: module.clone(), binding: binding.to_owned() }) {
            SemanticLookup::Found(SemanticFact::NamespaceTarget(target)) =>
                self.read(SemanticQuery::ModuleMember { module: target, name: name.to_owned() }),
            SemanticLookup::Absent => SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => SemanticLookup::AmbiguousModule,
            _ => SemanticLookup::Unavailable,
        }
    }

    /// Observe a prepared invocation with the candidate set actually used by
    /// resolved calls. No read of a candidate set is fabricated for an
    /// indirect call. An invocation borrowed from another Prepare is rejected.
    pub fn selected_invocation(
        &mut self, body: &SemanticBody<'a>, ordinal: usize,
    ) -> SemanticLookup<SemanticInvocation> {
        if !std::ptr::eq(self.prepared.project(), body.project) {
            return SemanticLookup::Unavailable;
        }
        let Some(template) = body.template.clone() else { return SemanticLookup::Unavailable; };
        self.read(SemanticQuery::Invocation { template, ordinal }).and_then(|read| match read {
            SemanticFact::Invocation(row) => Some(row),
            _ => None,
        })
    }

    pub fn finish(self) -> SemanticReads {
        self.receipts
    }
}

impl SemanticReads {
    pub fn reads(&self) -> impl Iterator<Item = (&SemanticQuery, &SemanticLookup<SemanticFact>)> {
        self.rows.iter()
    }

    /// Result values can be handed to an independent consumer without copying
    /// the typed tree or retaining snapshot-local source locations.
    pub fn receipts(&self) -> impl Iterator<Item = SemanticReceipt> + '_ {
        self.rows.iter().map(|(query, result)| SemanticReceipt {
            contract: SEMANTIC_QUERY_CONTRACT,
            query: query.clone(),
            result: result.clone(),
        })
    }

    /// Re-read precisely the addresses observed previously. Unknown results
    /// never authorize reuse, even when both lookups are unknown.
    pub fn changed(&self, prepared: &PreparedScalarProject) -> Vec<SemanticQuery> {
        self.rows.iter().filter_map(|(query, previous)| {
            let now = compare_query(prepared, query);
            if matches!(previous, SemanticLookup::AmbiguousModule | SemanticLookup::Unavailable)
                || previous != &now
            {
                return Some(query.clone());
            }
            None
        }).collect()
    }
}

fn invocation_candidates(row: &SemanticInvocation) -> Option<SemanticBodyId> {
    match &row.target {
        SemanticInvocationTarget::Instance(id) => Some(id.template.function.clone()),
        SemanticInvocationTarget::Template { target, .. } => Some(target.function.clone()),
        _ => None,
    }
}

fn template_body<'a>(
    prepared: &'a PreparedScalarProject, template: &SemanticTemplateId,
) -> SemanticLookup<SemanticBody<'a>> {
    match prepared.semantic_templates(&template.function).result {
        SemanticLookup::Found(templates) => templates.into_iter().find(|row| row.id == *template)
            .map_or(SemanticLookup::Absent, |row| SemanticLookup::Found(row.body)),
        SemanticLookup::Absent => SemanticLookup::Absent,
        SemanticLookup::AmbiguousModule => SemanticLookup::AmbiguousModule,
        SemanticLookup::Unavailable => SemanticLookup::Unavailable,
    }
}

fn compare_query(
    prepared: &PreparedScalarProject, query: &SemanticQuery,
) -> SemanticLookup<SemanticFact> {
    match query {
        SemanticQuery::ModuleMember { module, name } =>
            prepared.semantic_module_member(module, name).result.map(SemanticFact::MemberType),
        SemanticQuery::CallableTemplates(id) =>
            prepared.semantic_templates(id).result.map(|templates| {
                let mut identities = templates.into_iter().map(|template| template.id).collect::<Vec<_>>();
                identities.sort_unstable();
                SemanticFact::CallableTemplates(identities)
            }),
        SemanticQuery::InitializationSteps(module) =>
            prepared.semantic_initialization(module).result.map(|initialization| {
                SemanticFact::InitializationSteps(initialization.steps().collect())
            }),
        SemanticQuery::NamespaceTarget { module, binding } =>
            prepared.semantic_namespace_target(module, binding).map(SemanticFact::NamespaceTarget),
        SemanticQuery::TargetLayout(module) =>
            prepared.semantic_target_layout(module).map(SemanticFact::TargetLayout),
        SemanticQuery::NominalDefinition(id) =>
            prepared.semantic_definition(id).map(SemanticFact::Definition),
        SemanticQuery::NominalLayout(id) =>
            prepared.semantic_layout(id).map(SemanticFact::Layout),
        SemanticQuery::Operation { template, ordinal } => template_body(prepared, template)
            .bind(|body| {
                let Some(row) = body.prepared.occurrences.get(*ordinal) else {
                    return SemanticLookup::Absent;
                };
                let Some(ty) = body.canonical_type(*ordinal) else {
                    return SemanticLookup::Unavailable;
                };
                let constant = body.prepared.structure.constants.get(&reference::OccurrenceOrdinal(*ordinal)).cloned();
                SemanticLookup::Found(SemanticFact::Operation { operation: row.operation, ty, constant })
            }),
        SemanticQuery::Invocation { template, ordinal } => template_body(prepared, template)
            .bind(|body| body.invocation(*ordinal).map(SemanticFact::Invocation)),
        SemanticQuery::Projection { template, ordinal } => template_body(prepared, template)
            .bind(|body| {
                if let Some(projection) = body.projection(*ordinal) {
                    return SemanticLookup::Found(SemanticFact::Projection(projection));
                }
                match body.prepared.occurrences.get(*ordinal).map(|row| row.operation) {
                    Some(SemanticOperation::ProjectField | SemanticOperation::FieldPlace
                         | SemanticOperation::ConstructEnum | SemanticOperation::ReadMember) =>
                        SemanticLookup::Unavailable,
                    _ => SemanticLookup::Absent,
                }
            }),
        // These borrowed results include provenance. An observer cannot
        // accidentally claim equivalence on those whole nodes.
        SemanticQuery::ModuleInitialization(_) | SemanticQuery::OrdinaryBody(_) =>
            SemanticLookup::Unavailable,
    }
}

impl<T> SemanticLookup<T> {
    fn bind<U>(self, map: impl FnOnce(T) -> SemanticLookup<U>) -> SemanticLookup<U> {
        match self {
            Self::Found(value) => map(value),
            Self::Absent => SemanticLookup::Absent,
            Self::AmbiguousModule => SemanticLookup::AmbiguousModule,
            Self::Unavailable => SemanticLookup::Unavailable,
        }
    }

    fn and_then<U>(self, map: impl FnOnce(T) -> Option<U>) -> SemanticLookup<U> {
        match self {
            Self::Found(value) => map(value).map_or(SemanticLookup::Unavailable, SemanticLookup::Found),
            Self::Absent => SemanticLookup::Absent,
            Self::AmbiguousModule => SemanticLookup::AmbiguousModule,
            Self::Unavailable => SemanticLookup::Unavailable,
        }
    }

    pub(super) fn map<U>(self, map: impl FnOnce(T) -> U) -> SemanticLookup<U> {
        match self {
            Self::Found(value) => SemanticLookup::Found(map(value)),
            Self::Absent => SemanticLookup::Absent,
            Self::AmbiguousModule => SemanticLookup::AmbiguousModule,
            Self::Unavailable => SemanticLookup::Unavailable,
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

impl SemanticTemplateId {
    /// Identity of a concrete specialization. A symbolic parameter anywhere
    /// inside an argument makes it a template, not a concrete instance.
    pub fn instance(&self, type_arguments: Vec<SemanticType>) -> Option<SemanticInstanceId> {
        fn concrete(ty: &SemanticType) -> bool {
            match ty {
                SemanticType::TypeParameter(_) => false,
                SemanticType::RawPointer(inner) | SemanticType::CheckedReference { inner, .. }
                | SemanticType::Array { element: inner, .. } | SemanticType::RuntimeArray { element: inner } =>
                    concrete(inner),
                SemanticType::Callable { outputs, parameters } =>
                    outputs.iter().chain(parameters).all(concrete),
                _ => true,
            }
        }
        (type_arguments.len() == self.generic_arity && type_arguments.iter().all(concrete))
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
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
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

fn operand_graph(structure: &reference::OccurrenceStructure) -> Vec<SemanticOperand> {
    use reference::{OccurrenceNode as N, OccurrenceParent as P};
    let mut edges = structure.edges.iter().map(|((parent, role), child)| SemanticOperand {
        parent: match parent {
            P::Expression(id) => SemanticNode::Expression(id.0),
            P::Place(id) => SemanticNode::Place(id.0),
            P::Block(id) => SemanticNode::Block(id.0),
        },
        role: *role,
        child: match child {
            N::Expression(id) => SemanticNode::Expression(id.0),
            N::Place(id) => SemanticNode::Place(id.0),
            N::Block(id) => SemanticNode::Block(id.0),
        },
    }).collect::<Vec<_>>();
    edges.sort_unstable();
    edges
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
    Panic, ObserveArtifact, DeclareArtifact,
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
                C::ArrayLen | C::IntTrunc | C::IntExtend | C::UintToFloat | C::SintToFloat
                | C::FloatToSintTrunc | C::FloatToUintTrunc | C::FloatTrunc | C::FloatExtend
                | C::Bitcast | C::Offset | C::PointerCast | C::AddWrapping | C::SubWrapping
                | C::MulWrapping | C::DivTrunc | C::Rem | C::FloatFloor | C::FloatCeil
                | C::FloatRoundNearest | C::SizeOf | C::AlignOf | C::GlobalRegion => None,
            };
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
    pub id: SemanticBodyId,
    pub declaration: &'a ScalarFunction,
    pub provenance: &'a SourceIdentity,
    pub(super) prepared: &'a reference::FunctionCallSites,
    pub template: Option<SemanticTemplateId>,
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
        self.lineage == prior.lineage && prior.event.checked_add(1) == Some(self.event)
    }
}

/// Identity of an individual occurrence from its first unequivocally known
/// snapshot. Sharing a textual spelling or prepared type does not merge two
/// occurrences. The birth revision does not stand for current provenance.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticOccurrenceId {
    body: SemanticBodyId,
    template: Option<SemanticTemplateId>,
    birth_revision: SemanticRevision,
    birth_ordinal: usize,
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
    body: SemanticBodyId,
    template: Option<SemanticTemplateId>,
    birth_revision: SemanticRevision,
    site: SemanticClosureSite,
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
    ids: Vec<SemanticOccurrenceId>,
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
            body: self.body.clone(), template: self.template.clone(),
            birth_revision: self.birth_revision.clone(), site,
        })
    }

    pub fn place_id(&self, ordinal: usize) -> Option<&SemanticOccurrenceId> {
        (self.prepared.occurrences.get(ordinal).is_some_and(|row| row.role == reference::OccurrenceRole::Place))
            .then(|| self.ids.get(ordinal)).flatten()
    }

    pub fn occurrence_id(&self, ordinal: usize) -> Option<&SemanticOccurrenceId> {
        self.ids.get(ordinal)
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
    pub module: SemanticModuleId,
    region: &'a control::ModuleInitializationRegion,
    topology: &'a control::ModuleInitializationTopology,
    symbols: &'a SemanticModuleIndex,
    project: &'a ScalarProject,
}

impl<'a> SemanticInitialization<'a> {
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
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SemanticAssignment {
    pub evaluations: Vec<usize>,
    pub outputs: Vec<(usize, usize)>,
    pub destinations: Vec<usize>,
    pub resume: (usize, usize),
}

/// Structural initialization steps. These describe evaluation rather than
/// deciding ownership, aliasing or whether a particular branch is reachable.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SemanticBindingStep {
    Uninitialized,
    Values { primary: usize, secondary: Vec<SemanticBindingValue> },
    AllocationExtent(Vec<(usize, usize)>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SemanticBindingValue {
    Evaluate { position: usize, occurrence: usize },
    Project { output: usize },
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

    pub fn closure(&self, site: SemanticClosureSite) -> SemanticLookup<SemanticClosure<'a>> {
        lexical::callable_closure(self.prepared, self.symbols, site)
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
        let ids = match matches {
            Some(old) => old.ids.clone(),
            None => (0..self.prepared.occurrences.len()).map(|birth_ordinal| SemanticOccurrenceId {
                body: self.id.clone(),
                template: self.template.clone(),
                birth_revision: current.clone(),
                birth_ordinal,
            }).collect(),
        };
        SemanticBodySnapshot {
            birth_revision: matches.map_or_else(|| current.clone(), |old| old.birth_revision.clone()),
            current,
            local_slots,
            closure_sites,
            body: self.id.clone(),
            template: self.template.clone(),
            declaration: self.declaration,
            prepared: self.prepared,
            ids,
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
                    let initialization = match &binding.initialization {
                        control::BindingInitialization::UninitializedRaw =>
                            SemanticBindingStep::Uninitialized,
                        control::BindingInitialization::Outputs(values) =>
                            SemanticBindingStep::Values {
                                primary: values.primary.0,
                                secondary: values.secondary.iter().map(|value| match value {
                                    control::BindingOutput::Evaluate { position, expression } =>
                                        SemanticBindingValue::Evaluate {
                                            position: *position,
                                            occurrence: expression.0,
                                        },
                                    control::BindingOutput::ProjectPrimary { output } =>
                                        SemanticBindingValue::Project { output: *output },
                                }).collect(),
                            },
                        control::BindingInitialization::Allocation { lengths } =>
                            SemanticBindingStep::AllocationExtent(
                                lengths.iter().map(|length| (length.position, length.expression.0)).collect(),
                            ),
                    };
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
        let assignment = self.prepared.assignments.get(&(block, item))?;
        let continuation = assignment.continuation();
        Some(SemanticAssignment {
            evaluations: assignment.rhs_evaluations().map(|row| row.expression.0).collect(),
            outputs: assignment.projected_outputs().map(|row| (row.producer.expression.0, row.output)).collect(),
            destinations: assignment.destinations().map(|row| row.destination.0).collect(),
            resume: (continuation.block.0, continuation.item),
        })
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
        // The indexing walk builds the call sites in occurrence order. Retain
        // the explicit ordinal mapping rather than equating call-array indexes
        // with semantic positions.
        let mut targets = HashMap::new();
        for call in &body.call_occurrences {
            targets.insert(call.ordinal, &body.sites[call.site].target);
        }
        body.occurrences.iter().enumerate().map(move |(i, row)| {
            let ordinal = reference::OccurrenceOrdinal(i);
            let (role, resolved_type) = checked_occurrence_type(&body.structure, row.role, ordinal);
            use reference::PlainNameIdentity;
            let target = targets.get(&ordinal).copied();
            let symbol = match target {
                Some(ResolvedCallTarget::ModuleCallable { source, declaration_span, .. }
                    | ResolvedCallTarget::ExternCallable { source, declaration_span }) =>
                    symbols.symbol(source, *declaration_span),
                _ => match body.prepared_plain_name(ordinal) {
                    Some(PlainNameIdentity::ModuleValue(origin)) =>
                        symbols.symbol(&origin.source, origin.range),
                    _ => body.prepared_qualified_callable(ordinal)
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

#[derive(Default)]
pub(super) struct SemanticModuleIndex {
    rows: BTreeMap<SemanticModuleId, Option<usize>>,
    symbols: HashMap<SourceSpan, Option<SemanticSymbolId>>,
}

impl SemanticModuleIndex {
    pub(super) fn new(project: &ScalarProject) -> Self {
        let mut rows = BTreeMap::new();
        for (ordinal, module) in project.modules.iter().enumerate() {
            rows.entry(SemanticModuleId::from(&module.source))
                .and_modify(|row| *row = None)
                .or_insert(Some(ordinal));
        }
        let mut symbols = HashMap::new();
        for module in &project.modules {
            let id = SemanticModuleId::from(&module.source);
            if !rows.get(&id).is_some_and(Option::is_some) {
                continue;
            }
            let mut add = |span, name: &str, kind| {
                symbols.entry(SourceSpan::new(module.source.clone(), span))
                    .and_modify(|old| *old = None)
                    .or_insert_with(|| Some(SemanticSymbolId { module: id.clone(), kind, name: name.to_owned() }));
            };
            for item in &module.items {
                match item {
                    ScalarItem::Function(f) => add(f.name_span, &f.name, SemanticSymbolKind::Function),
                    ScalarItem::Binding(b) => {
                        if b.receivers.is_empty() {
                            add(b.name_span, &b.name, SemanticSymbolKind::Value);
                        } else {
                            for r in &b.receivers {
                                add(r.name_span, &r.name, SemanticSymbolKind::Value);
                            }
                        }
                    }
                    ScalarItem::Extern(e) => {
                        for f in &e.functions {
                            add(f.name_span, &f.name, SemanticSymbolKind::External { binding: e.binding.clone() });
                        }
                    }
                    _ => {}
                }
            }
            for (name, (span, _)) in &module.inferred_storage {
                add(*span, name, SemanticSymbolKind::Value);
            }
        }
        Self { rows, symbols }
    }

    fn symbol(&self, source: &SourceIdentity, span: ByteSpan) -> Option<&SemanticSymbolId> {
        self.symbols.get(&SourceSpan::new(source.clone(), span)).and_then(Option::as_ref)

    }

    fn indexed_function<'a>(&self, project: &'a ScalarProject, id: &SemanticBodyId) -> Option<&'a ScalarFunction> {
        let index = self.rows.get(&id.module).copied().flatten()?;
        let mut matches = project.modules[index].items.iter().filter_map(|item| {
            let ScalarItem::Function(function) = item else { return None; };
            (function.name == id.name).then_some(function)
        });
        let found = matches.next()?;
        matches.next().is_none().then_some(found)
    }

    fn template_id(
        &self, project: &ScalarProject, id: &SemanticBodyId, declaration: &ScalarFunction,
    ) -> Option<SemanticTemplateId> {
        Some(SemanticTemplateId {
            function: id.clone(),
            generic_arity: declaration.generic_parameters.len(),
            signature: self.resolve_bound_type(project, &declaration.signature, &declaration.generic_parameters)?,
        })
    }

    pub(super) fn module<'a>(
        &self, project: &'a ScalarProject, id: &SemanticModuleId,
    ) -> SemanticLookup<&'a ScalarModule> {
        match self.rows.get(id) {
            None => SemanticLookup::Absent,
            Some(None) => SemanticLookup::AmbiguousModule,
            Some(Some(ordinal)) => SemanticLookup::Found(&project.modules[*ordinal]),
        }
    }

    pub(super) fn namespace_target(
        &self, project: &ScalarProject, id: &SemanticModuleId, name: &str,
    ) -> SemanticLookup<SemanticModuleId> {
        let module = match self.module(project, id) {
            SemanticLookup::Found(module) => module,
            SemanticLookup::Absent => return SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
            SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
        };
        let mut rows = module.namespace_bindings.iter().filter(|row| row.binding == name);
        let Some(first) = rows.next() else { return SemanticLookup::Absent; };
        let target = SemanticModuleId::from(&first.target);
        if rows.next().is_some() {
            return SemanticLookup::Unavailable;
        }
        match self.module(project, &target) {
            SemanticLookup::Found(actual) if actual.source == first.target => SemanticLookup::Found(target),
            SemanticLookup::AmbiguousModule => SemanticLookup::AmbiguousModule,
            _ => SemanticLookup::Unavailable,
        }
    }

    pub(super) fn initialization<'a>(
        &'a self, project: &'a ScalarProject, calls: &'a reference::ProjectCallSiteResults, module: &SemanticModuleId,
    ) -> SemanticInitializationRead<'a> {
        let result = match self.rows.get(module) {
            None => SemanticLookup::Absent,
            Some(None) => SemanticLookup::AmbiguousModule,
            Some(Some(ordinal)) => {
                match calls.initialization_region(*ordinal) {
                    Some(region) => match &region.detail {
                        control::ModuleInitializationDetail::Occurrences(topology) =>
                            SemanticLookup::Found(SemanticInitialization {
                                module: module.clone(), region, topology, symbols: self, project,
                            }),
                        control::ModuleInitializationDetail::DispatchOnly => SemanticLookup::Unavailable,
                    },
                    None => SemanticLookup::Unavailable,
                }
            }
        };
        SemanticInitializationRead { query: SemanticQuery::ModuleInitialization(module.clone()), result }
    }

    pub(super) fn member(
        &self, project: &ScalarProject, module: &SemanticModuleId, name: &str,
    ) -> SemanticRead<SemanticType> {
        let result = match self.rows.get(module) {
            None => SemanticLookup::Absent,
            Some(None) => SemanticLookup::AmbiguousModule,
            Some(Some(index)) => match project.modules[*index].members.get(name) {
                None => SemanticLookup::Absent,
                Some(ty) => match self.resolved_type(project, ty) {
                    Some(ty) => SemanticLookup::Found(ty),
                    None => SemanticLookup::Unavailable,
                },
            },
        };
        SemanticRead {
            query: SemanticQuery::ModuleMember { module: module.clone(), name: name.to_owned() },
            result,
        }
    }

    pub(super) fn body<'a>(
        &'a self, project: &'a ScalarProject, calls: &'a reference::ProjectCallSiteResults,
        id: &SemanticBodyId,
    ) -> SemanticLookup<SemanticBody<'a>> {
        let module = match self.rows.get(&id.module) {
            None => return SemanticLookup::Absent,
            Some(None) => return SemanticLookup::AmbiguousModule,
            Some(Some(index)) => *index,
        };
        let source = &project.modules[module];
        let mut matches = source.items.iter().enumerate().filter_map(|(i, item)| {
            let ScalarItem::Function(function) = item else { return None; };
            (function.name == id.name).then_some((i, function))
        });
        let Some((item, declaration)) = matches.next() else { return SemanticLookup::Absent; };
        if matches.next().is_some() || !declaration.overload_arms.is_empty() {
            return SemanticLookup::Unavailable;
        }
        let Some(prepared) = calls.function_body(module, item, None) else {
            return SemanticLookup::Unavailable;
        };
        let template = self.template_id(project, id, declaration);
        SemanticLookup::Found(SemanticBody { id: id.clone(), declaration, provenance: &source.source, prepared, template, symbols: self, project })
    }

    pub(super) fn templates<'a>(
        &'a self, project: &'a ScalarProject, calls: &'a reference::ProjectCallSiteResults,
        id: &SemanticBodyId,
    ) -> SemanticTemplateRead<'a> {
        let result = self.lookup_templates(project, calls, id);
        SemanticTemplateRead { query: SemanticQuery::CallableTemplates(id.clone()), result }
    }

    fn lookup_templates<'a>(
        &'a self, project: &'a ScalarProject, calls: &'a reference::ProjectCallSiteResults,
        id: &SemanticBodyId,
    ) -> SemanticLookup<Vec<SemanticTemplate<'a>>> {
        let module = match self.rows.get(&id.module) {
            None => return SemanticLookup::Absent,
            Some(None) => return SemanticLookup::AmbiguousModule,
            Some(Some(index)) => *index,
        };
        let source = &project.modules[module];
        let mut found = source.items.iter().enumerate().filter_map(|(i, item)| {
            let ScalarItem::Function(f) = item else { return None; };
            (f.name == id.name).then_some((i, f))
        });
        let Some((item, declaration)) = found.next() else { return SemanticLookup::Absent; };
        if found.next().is_some() {
            return SemanticLookup::Unavailable;
        }
        let declarations: Vec<_> = if declaration.overload_arms.is_empty() {
            vec![(None, declaration)]
        } else {
            declaration.overload_arms.iter().enumerate().map(|(i, arm)| (Some(i), arm)).collect()
        };
        let mut templates: Vec<SemanticTemplate<'_>> = Vec::with_capacity(declarations.len());
        for (arm, declaration) in declarations {
            let Some(template) = self.template_id(project, id, declaration) else {
                return SemanticLookup::Unavailable;
            };
            if templates.iter().any(|row| row.id == template) {
                return SemanticLookup::Unavailable;
            }
            let Some(prepared) = calls.function_body(module, item, arm) else { return SemanticLookup::Unavailable; };
            templates.push(SemanticTemplate {
                id: template.clone(),
                body: SemanticBody {
                    id: id.clone(), declaration, provenance: &source.source,
                    prepared, template: Some(template), symbols: self, project,
                },
            });
        }
        SemanticLookup::Found(templates)
    }

    fn exact_source<'a>(
        &self, project: &'a ScalarProject, source: &SourceIdentity,
    ) -> Option<&'a ScalarModule> {
        let ordinal = self.rows.get(&SemanticModuleId::from(source)).copied().flatten()?;
        let actual = &project.modules[ordinal];
        (actual.source == *source).then_some(actual)
    }

    fn resolved_type(&self, project: &ScalarProject, ty: &ScalarType) -> Option<SemanticType> {
        self.resolve_bound_type(project, ty, &[])
    }

    fn resolve_bound_type(
        &self, project: &ScalarProject, ty: &ScalarType, parameters: &[ScalarGenericParameter],
    ) -> Option<SemanticType> {
        use ScalarType as T;
        use SemanticPrimitive as P;
        use SemanticType as S;
        let primitive = match ty {
            T::Unit => P::Unit,
            T::Bool => P::Bool,
            T::I8 => P::I8,
            T::I16 => P::I16,
            T::I32 => P::I32,
            T::I64 => P::I64,
            T::I128 => P::I128,
            T::U8 => P::U8,
            T::U16 => P::U16,
            T::U32 => P::U32,
            T::U64 => P::U64,
            T::U128 => P::U128,
            T::F32 => P::F32,
            T::F64 => P::F64,
            T::Char => P::Char,
            T::ArtifactId => P::ArtifactId,
            T::StorageRegion => P::StorageRegion,
            T::RawPointer(inner) => return Some(S::RawPointer(Box::new(self.resolve_bound_type(project, inner, parameters)?))),
            T::CheckedReference { mutability, inner } => return Some(S::CheckedReference {
                mutability: *mutability,
                inner: Box::new(self.resolve_bound_type(project, inner, parameters)?),
            }),
            T::Callable { outputs, parameters: inputs } => return Some(S::Callable {
                outputs: outputs.outputs.iter().map(|o| self.resolve_bound_type(project, &o.ty, parameters)).collect::<Option<_>>()?,
                parameters: inputs.iter().map(|p| self.resolve_bound_type(project, p, parameters)).collect::<Option<_>>()?,
            }),
            T::Struct(id) => {
                let source = self.exact_source(project, &id.source)?;
                let declaration = source.structs.iter().find(|decl| decl.id == *id)?;
                return Some(S::Struct { module: (&id.source).into(), name: declaration.name.clone() });
            }
            T::Enum(id) => {
                let source = self.exact_source(project, &id.source)?;
                let declaration = source.enums.iter().find(|decl| decl.id == *id)?;
                return Some(S::Enum { module: (&id.source).into(), name: declaration.name.clone() });
            }
            T::Array { element, length, .. } => return Some(S::Array {
                element: Box::new(self.resolve_bound_type(project, element, parameters)?),
                length: *length,
            }),
            T::RuntimeArray { element, .. } => return Some(S::RuntimeArray {
                element: Box::new(self.resolve_bound_type(project, element, parameters)?),
            }),
            T::Named { name, .. } => return parameters.iter().position(|p| p.name == *name).map(S::TypeParameter),
            T::Qualified { .. } | T::Error => return None,
        };
        Some(S::Primitive(primitive))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prepare(source: SourceIdentity, declarations: &str, layout: ScalarTargetLayout) -> PreparedScalarProject {
        let text = format!("%%start\n{declarations}\n%%end");
        let parsed = crate::parse_source(source.clone(), text, &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout: layout },
        )
        .unwrap_or_else(|error| panic!("Prepare failed: {:?}", error.diagnostics))
    }

    fn source(package: &str, revision: &str) -> SourceIdentity {
        SourceIdentity::new("project".into(), package.into(), "main.w".into(), revision.into())
    }

    fn event(event: u64) -> SemanticRevision {
        SemanticRevision { lineage: "test graph".to_owned(), event }
    }

    #[test]
    fn layout_is_read_only_by_consumers_that_ask_for_it() {
        let from = source("p", "layout");
        let id = SemanticNominalId {
            module: (&from).into(), name: "Reading".to_owned(), kind: SemanticNominalKind::Struct,
        };
        let text = "struct Reading { *?u8 data; }";
        let native = prepare(from.clone(), text, ScalarTargetLayout::NATIVE64);
        let wasm = prepare(from, text, ScalarTargetLayout::WASM32);
        let mut reads = native.semantic_queries();
        let definition = SemanticQuery::NominalDefinition(id.clone());
        let layout = SemanticQuery::NominalLayout(id);
        assert!(matches!(reads.read(definition), SemanticLookup::Found(SemanticFact::Definition(_))));
        assert!(matches!(reads.read(layout.clone()), SemanticLookup::Found(SemanticFact::Layout(_))));
        assert_eq!(reads.finish().changed(&wasm), vec![layout]);
    }

    #[test]
    fn previous_values_are_observed_after_all_places_and_before_first_write() {
        let from = source("p", "assignment");
        let id = SemanticBodyId { module: (&from).into(), name: "f".into() };
        let prepared = prepare(from,
            "i32() f = fn() { i32 left = 1; i32 right = 2; left, right = 3, 4; left };",
            ScalarTargetLayout::NATIVE64);
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("f"); };
        let block = body.root_block();
        let assignments = body.assignments(block).expect("root block");
        let [record] = assignments.as_slice() else { panic!("one authored assignment: {assignments:?}"); };
        assert_eq!(record.destinations.len(), 2);
        let flow = body.flow();
        let previous = SemanticFlowPoint::PreviousValues(SemanticAssignmentSite::Block { block, item: 2 });
        assert!(flow.edges.iter().any(|edge|
            edge.from == SemanticFlowPoint::Leave(SemanticNode::Place(record.destinations[1]))
                && edge.to == previous));
        assert!(flow.edges.iter().any(|edge| edge.from == previous
            && edge.to == (SemanticFlowPoint::Install { block, item: 2 })));
    }

    #[test]
    fn short_circuit_cfg_orders_operands_and_only_enters_the_selected_branch() {
        let from = source("p", "flow");
        let id = SemanticBodyId { module: (&from).into(), name: "route".into() };
        let text = "bool(bool, bool) route = fn(left, right) { left && right };";
        for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare(from.clone(), text, layout);
            let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("body"); };
            let branches = body.branches();
            let [SemanticControl::ShortCircuit { occurrence, left, right, .. }] = branches.as_slice() else { panic!("one short circuit"); };
            let chart = body.flow();
            let left = SemanticNode::Expression(*left);
            assert!(chart.edges.iter().any(|edge| edge.from == SemanticFlowPoint::Leave(left)
                && edge.to == SemanticFlowPoint::Enter(SemanticNode::Expression(*right))
                && matches!(edge.guard, SemanticFlowGuard::Boolean { value: true, .. })));
            assert!(chart.edges.iter().any(|edge| edge.from == SemanticFlowPoint::Leave(left)
                && edge.to == SemanticFlowPoint::Execute(SemanticNode::Expression(*occurrence))
                && matches!(edge.guard, SemanticFlowGuard::Boolean { value: false, .. })));
        }
    }

    #[test]
    fn exposes_checked_occurrences_without_running_build() {
        let from = source("p", "first");
        let id = SemanticBodyId { module: (&from).into(), name: "caller".into() };
        let text = "u8(u8) id = fn(value) { value };\n u8(u8) caller = fn(input) { id(input) };";
        for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare(from.clone(), text, layout);
            let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else {
                panic!("unique ordinary callable");
            };
            let rows = body.occurrences().collect::<Vec<_>>();
            assert_eq!(rows.iter().filter(|row| row.call_target.is_some()).count(), 1);
            assert!(rows.iter().any(|row| row.resolved_type.is_some_and(|ty| *ty == ScalarType::U8)));
            assert_eq!(body.assignments(body.root_block()), Some(Vec::new()));
            let steps = body.block_steps(body.root_block()).expect("root block");
            let [SemanticBlockStep::PublishOutput { output: 0, occurrence, .. }] =
                steps.as_slice() else { panic!("one final output: {steps:?}"); };
            assert!(rows.iter().any(|row| row.ordinal == *occurrence && row.call_target.is_some()));
            let call = rows.iter().find(|row| row.call_target.is_some()).unwrap();
            assert_eq!(call.symbol.unwrap().name, "id");
            assert_eq!(call.operation, SemanticOperation::InvokeName);
            assert_eq!(call.immediate_effect(), Some(SemanticEffect::Invoke));
            let SemanticLookup::Found(invocation) = body.invocation(call.ordinal).clone() else { panic!("resolved invocation"); };
            assert!(matches!(invocation.target, SemanticInvocationTarget::Instance(id) if id.template.function.name == "id"));
            assert_eq!(invocation.signature.outputs, vec![SemanticType::Primitive(SemanticPrimitive::U8)]);
            let mut observer = prepared.semantic_queries();
            assert!(matches!(observer.selected_invocation(&body, call.ordinal), SemanticLookup::Found(_)));
            assert!(observer.finish().reads().any(|(query, _)| matches!(
                query, SemanticQuery::CallableTemplates(callee) if callee.name == "id"
            )));
            assert!(body.operand_graph().iter().any(|edge|
                edge.parent == SemanticNode::Expression(call.ordinal)
                    && edge.role == SemanticOperandRole::CallArgument(0)
                    && matches!(edge.child, SemanticNode::Expression(_))));
            assert!(rows.iter().any(|row| row.storage == Some(
                SemanticStorage::Local(SemanticLocalSlot::Parameter { position: 0 }))));
            assert!(body.branches().is_empty());
        }
    }

    #[test]
    fn nested_callable_reads_exact_captured_binding_without_ownership_pass() {
        let from = source("p", "capture");
        let id = SemanticBodyId { module: (&from).into(), name: "outer".into() };
        let text = "i32(i32) outer = fn(bias) { i32(i32) inner = fn(input) { input + bias }; inner(1) };";
        let prepared = prepare(from, text, ScalarTargetLayout::NATIVE64);
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("outer"); };
        let site = SemanticClosureSite::LocalFunction { block: body.root_block(), item: 0 };
        let SemanticLookup::Found(closure) = body.closure(site) else { panic!("inner"); };
        let capture = closure.captures().next().expect("captures bias");
        assert_eq!(capture.name, "bias");
        let identity = body.snapshot(event(0), None);
        assert!(identity.closure_id(site).is_some());
        assert!(identity.storage_id(SemanticLocalSlot::Parameter { position: 0 }).is_some());
        assert_eq!(*capture.ty, ScalarType::I32);
        assert!(closure.occurrences().any(|row| row.storage == Some(SemanticStorage::Capture { slot: 0 })));
        assert!(closure.occurrences().any(|row| row.storage == Some(
            SemanticStorage::Local(SemanticLocalSlot::Parameter { position: 0 }))));
    }

    #[test]
    fn overload_template_keys_do_not_use_source_arm_order() {
        let from = source("p", "overloads");
        let id = SemanticBodyId { module: (&from).into(), name: "convert".into() };
        let low = "u8(u8) => fn(value) { value };";
        let high = "u16(u16) => fn(value) { value };";
        let layout = ScalarTargetLayout::NATIVE64;
        let before = prepare(from, &format!("convert = overload {{ {low} {high} }};"), layout);
        let after = prepare(source("p", "reordered"), &format!("convert = overload {{ {high} {low} }};"), layout);
        let mut reads = before.semantic_queries();
        let query = SemanticQuery::CallableTemplates(id.clone());
        assert!(matches!(reads.read(query.clone()), SemanticLookup::Found(_)));
        let extra = "u32(u32) => fn(value) { value };";
        let added = prepare(source("p", "added"),
            &format!("convert = overload {{ {high} {low} {extra} }};"), layout);
        let receipts = reads.finish();
        assert!(receipts.changed(&after).is_empty());
        assert_eq!(receipts.changed(&added), vec![query]);
        let SemanticLookup::Found(before) = before.semantic_templates(&id).result else { panic!("original arms"); };
        let SemanticLookup::Found(after) = after.semantic_templates(&id).result else { panic!("reordered arms"); };
        assert_eq!(before.len(), 2);
        assert_ne!(before[0].id, before[1].id);
        assert_eq!(before[0].id, after[1].id);
        assert_eq!(before[1].id, after[0].id);
        let before_ids = before[0].body.snapshot(event(0), None);
        let after_ids = after[1].body.snapshot(event(1), Some(&before_ids));
        assert_eq!(before_ids.occurrence_id(0), after_ids.occurrence_id(0));
        assert_ne!(before_ids.occurrence_id(0), before[1].body.snapshot(event(0), None).occurrence_id(0));
        assert!(before[0].id.instance(vec![]).is_some());
        assert!(before[0].id.instance(vec![SemanticType::Primitive(SemanticPrimitive::U8)]).is_none());
    }

    #[test]
    fn initializer_exposes_order_and_checked_invocation_without_build() {
        for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let from = source("p", "init");
            let module = SemanticModuleId::from(&from);
            let prepared = prepare(from, "u8() id = fn() { 7 }; u8 a = id(); u8 b = a;", layout);
            let read = prepared.semantic_initialization(&module);
            assert_eq!(read.query, SemanticQuery::ModuleInitialization(module));
            let SemanticLookup::Found(init) = read.result else { panic!("typed initializer"); };
            assert_eq!(init.steps().collect::<Vec<_>>(), vec![
                SemanticInitializationStep::Binding { item: 1 },
                SemanticInitializationStep::Binding { item: 2 },
            ]);
            let row = init.occurrences().find(|row| row.initializer_call.is_some()).expect("prepared call");
            assert!(row.initializer_call.unwrap().declaration_provenance().is_some());
            assert_eq!(init.call_outputs(row.ordinal).unwrap().outputs[0].ty, ScalarType::U8);
        }
    }

    #[test]
    fn retains_correspondence_across_relocation_without_merging_twins() {
        let first = source("p", "first");
        let id = SemanticBodyId { module: (&first).into(), name: "caller".into() };
        let text = "u8() id = fn() { 7 };\n u8() caller = fn() { id(); id() };";
        let layout = ScalarTargetLayout::WASM32;
        let one = prepare(first, text, layout);
        let two = prepare(source("p", "second"), &format!("\n\n{text}"), layout);
        let three = prepare(source("p", "third"), &text.replace("id(); id()", "id()"), layout);
        let SemanticLookup::Found(one) = one.semantic_ordinary_body(&id).result else { panic!("caller"); };
        let SemanticLookup::Found(two) = two.semantic_ordinary_body(&id).result else { panic!("caller"); };
        let SemanticLookup::Found(three) = three.semantic_ordinary_body(&id).result else { panic!("caller"); };
        let first = one.snapshot(event(0), None);
        let moved = two.snapshot(event(1), Some(&first));
        let edited = three.snapshot(event(2), Some(&moved));
        let calls = one.occurrences().filter(|row| row.call_target.is_some()).collect::<Vec<_>>();
        assert_eq!(calls.len(), 2);
        assert_ne!(first.occurrence_id(calls[0].ordinal), first.occurrence_id(calls[1].ordinal));
        let moved_rows = two.occurrences().filter(|row| row.call_target.is_some()).collect::<Vec<_>>();
        for (before, after) in calls.iter().zip(moved_rows) {
            assert_ne!(before.provenance, after.provenance);
            assert_eq!(first.occurrence_id(before.ordinal), moved.occurrence_id(after.ordinal));
        }
        let remaining = three.occurrences().find(|row| row.call_target.is_some()).expect("remaining call");
        assert!(calls.iter().all(|row| first.occurrence_id(row.ordinal) != edited.occurrence_id(remaining.ordinal)));
        let reintroduced = one.snapshot(event(3), None);
        assert_ne!(first.occurrence_id(calls[0].ordinal), reintroduced.occurrence_id(calls[0].ordinal));
    }

    #[test]
    fn observes_named_scope_including_absence_without_build() {
        for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let original = source("package", "r1");
            let module = SemanticModuleId::from(&original);
            let before = prepare(original, "u8 first = 3;", layout);
            let after = prepare(source("package", "r2"), "\n\nu8 first = 4;\nu16 second = 5;", layout);
            let first = before.semantic_module_member(&module, "first");
            assert_eq!(first.result, SemanticLookup::Found(SemanticType::Primitive(SemanticPrimitive::U8)));
            assert_eq!(first, after.semantic_module_member(&module, "first"));
            let missing = before.semantic_module_member(&module, "second");
            let present = after.semantic_module_member(&module, "second");
            assert_eq!(missing.query, present.query);
            assert_eq!(missing.result, SemanticLookup::Absent);
            assert_eq!(present.result, SemanticLookup::Found(SemanticType::Primitive(SemanticPrimitive::U16)));
            let mut session = before.semantic_queries();
            assert_eq!(session.read(first.query), first.result.map(SemanticFact::MemberType));
            assert_eq!(session.read(missing.query.clone()), SemanticLookup::Absent);
            let missing_template = SemanticQuery::CallableTemplates(SemanticBodyId {
                module: module.clone(), name: "not_a_function".to_owned(),
            });
            assert_eq!(session.read(missing_template), SemanticLookup::Absent);
            assert_eq!(session.namespace_member(&module, "absent_namespace", "unread"), SemanticLookup::Absent);
            let reads = session.finish();
            assert_eq!(reads.reads().count(), 4);
            for receipt in reads.receipts() {
                let encoded = serde_json::to_vec(&receipt).unwrap();
                let decoded: SemanticReceipt = serde_json::from_slice(&encoded).unwrap();
                assert_eq!(receipt, decoded);
            }
            assert!(!reads.reads().any(|(query, _)| matches!(query, SemanticQuery::ModuleMember { name, .. } if name == "unread")));
            assert!(reads.changed(&before).is_empty());
            assert_eq!(reads.changed(&after), vec![missing.query]);
            let other_package = SemanticModuleId::from(&source("other", "r1"));
            assert_ne!(other_package, module);
            assert_eq!(before.semantic_module_member(&other_package, "first").result, SemanticLookup::Absent);
        }
    }
}
