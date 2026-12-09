#[cfg(test)]
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use num_bigint::BigInt;
use rowan::NodeOrToken;
use serde::{Deserialize, Serialize};
use wosy_syntax::{
    ByteSpan, CanonicalCstRoot, CstNode, CstToken, ParseResult, SourceIdentity, SourceSpan,
    SyntaxKind,
};

use super::{Diagnostic, DiagnosticLabel, DiagnosticLabelKind, DiagnosticSeverity};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ScalarType {
    Unit,
    Bool,
    I8,
    I16,
    I32,
    I64,
    I128,
    U8,
    U16,
    U32,
    U64,
    U128,
    F32,
    F64,
    Char,
    ArtifactId,
    StorageRegion,
    RawPointer(Box<ScalarType>),
    CheckedReference {
        mutability: ScalarReferenceMutability,
        inner: Box<ScalarType>,
    },
    Callable {
        outputs: ScalarOutputSequence,
        parameters: Vec<ScalarType>,
    },
    Named {
        name: String,
        span: ByteSpan,
    },
    Qualified {
        receiver: String,
        receiver_span: ByteSpan,
        member: String,
        member_span: ByteSpan,
        span: ByteSpan,
    },
    Struct(ScalarStructId),
    Enum(ScalarEnumId),
    Array {
        element: Box<ScalarType>,
        length: u64,
        length_span: ByteSpan,
        span: ByteSpan,
    },
    RuntimeArray {
        element: Box<ScalarType>,
        span: ByteSpan,
    },
    Error,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum ScalarReferenceMutability {
    Shared,
    Mutable,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum CopyPolicy {
    Copy,
    Move,
    Deferred,
}

pub fn copy_policy(
    ty: &ScalarType,
    structs: &[ScalarStruct],
    enums: &[ScalarEnum],
    generic_parameters: &BTreeSet<String>,
) -> Result<CopyPolicy, ScalarType> {
    copy_policy_with(
        ty,
        generic_parameters,
        &mut |id| {
            structs
                .iter()
                .find(|structure| structure.id == *id)
                .map(|structure| structure.copy_policy)
        },
        &mut |id| {
            enums
                .iter()
                .find(|enumeration| enumeration.id == *id)
                .map(|enumeration| enumeration.copy_policy)
        },
    )
}

fn copy_policy_with(
    ty: &ScalarType,
    generic_parameters: &BTreeSet<String>,
    struct_policy: &mut impl FnMut(&ScalarStructId) -> Option<CopyPolicy>,
    enum_policy: &mut impl FnMut(&ScalarEnumId) -> Option<CopyPolicy>,
) -> Result<CopyPolicy, ScalarType> {
    match ty {
        ScalarType::Unit
        | ScalarType::Bool
        | ScalarType::I8
        | ScalarType::I16
        | ScalarType::I32
        | ScalarType::I64
        | ScalarType::I128
        | ScalarType::U8
        | ScalarType::U16
        | ScalarType::U32
        | ScalarType::U64
        | ScalarType::U128
        | ScalarType::F32
        | ScalarType::F64
        | ScalarType::Char
        | ScalarType::ArtifactId
        | ScalarType::StorageRegion
        | ScalarType::RawPointer(_)
        | ScalarType::Callable { .. }
        | ScalarType::CheckedReference {
            mutability: ScalarReferenceMutability::Shared,
            ..
        } => Ok(CopyPolicy::Copy),
        ScalarType::Struct(id) => struct_policy(id).ok_or_else(|| ty.clone()),
        ScalarType::Enum(id) => enum_policy(id).ok_or_else(|| ty.clone()),
        ScalarType::Array { element, .. } => {
            copy_policy_with(element, generic_parameters, struct_policy, enum_policy)
        }
        ScalarType::CheckedReference {
            mutability: ScalarReferenceMutability::Mutable,
            ..
        }
        | ScalarType::RuntimeArray { .. } => Ok(CopyPolicy::Move),
        ScalarType::Named { name, .. } if generic_parameters.contains(name) => {
            Ok(CopyPolicy::Deferred)
        }
        ScalarType::Named { .. } | ScalarType::Qualified { .. } | ScalarType::Error => {
            Err(ty.clone())
        }
    }
}

fn resolve_copy_policies(
    structs: &mut [ScalarStruct],
    enums: &mut [ScalarEnum],
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    if structs.iter().all(|item| item.copy_modifier_span.is_none())
        && enums.iter().all(|item| item.copy_modifier_span.is_none())
    {
        return;
    }
    let (struct_policies, enum_policies) = compute_copy_policies(
        &structs.iter().collect::<Vec<_>>(),
        &enums.iter().collect::<Vec<_>>(),
        false,
        diagnostics,
    );
    for (structure, policy) in structs.iter_mut().zip(struct_policies) {
        structure.copy_policy = policy;
    }
    for (enumeration, policy) in enums.iter_mut().zip(enum_policies) {
        enumeration.copy_policy = policy;
    }
}

fn compute_copy_policies(
    structs: &[&ScalarStruct],
    enums: &[&ScalarEnum],
    project_copyback: bool,
    diagnostics: &mut Vec<super::Diagnostic>,
) -> (Vec<CopyPolicy>, Vec<CopyPolicy>) {
    let mut struct_indices = BTreeMap::new();
    for (index, structure) in structs.iter().enumerate() {
        struct_indices.entry(&structure.id).or_insert(index);
    }
    let mut enum_indices = BTreeMap::new();
    for (index, enumeration) in enums.iter().enumerate() {
        enum_indices.entry(&enumeration.id).or_insert(index);
    }
    let split = structs.len();
    let count = split + enums.len();
    let mut policies: Vec<_> = structs.iter().map(|item| item.copy_policy)
        .chain(enums.iter().map(|item| item.copy_policy)).collect();
    let modifier = |index: usize| {
        if index < split { structs[index].copy_modifier_span }
        else { enums[index - split].copy_modifier_span }
    };
    let mut dependents = vec![Vec::new(); count];
    let mut pending = vec![0; count];
    let mut unknown = vec![false; count];
    let mut ready = Vec::new();
    let generic_parameters = BTreeSet::new();
    for index in 0..count {
        if modifier(index).is_none() || policies[index] != CopyPolicy::Move { continue; }
        let (fields, variants): (&[ScalarStructField], &[ScalarEnumVariant]) = if index < split {
            (&structs[index].fields, &[])
        } else {
            (&[], &enums[index - split].variants)
        };
        let types = fields.iter().map(|field| &field.ty)
            .chain(variants.iter().flat_map(|variant| &variant.payload));
        let mut requires = Vec::new();
        let mut blocked = false;
        for ty in types {
            let mut leaf = ty;
            while let ScalarType::Array { element, .. } = leaf { leaf = element; }
            let dependency = match leaf {
                ScalarType::Struct(id) => struct_indices.get(id).copied(),
                ScalarType::Enum(id) => enum_indices.get(id).map(|ordinal| split + ordinal),
                _ => None,
            };
            if let Some(dependency) = dependency {
                if policies[dependency] == CopyPolicy::Copy { continue; }
                if modifier(dependency).is_some() && policies[dependency] == CopyPolicy::Move {
                    requires.push(dependency);
                } else {
                    blocked = true;
                }
            } else {
                let policy = copy_policy_with(leaf, &generic_parameters, &mut |_| None, &mut |_| None);
                unknown[index] |= policy.is_err();
                blocked |= policy != Ok(CopyPolicy::Copy);
            }
        }
        if blocked { continue; }
        pending[index] = requires.len();
        for dependency in requires { dependents[dependency].push(index); }
        if pending[index] == 0 { ready.push(index); }
    }
    while let Some(index) = ready.pop() {
        policies[index] = CopyPolicy::Copy;
        for &dependent in &dependents[index] {
            pending[dependent] -= 1;
            if pending[dependent] == 0 { ready.push(dependent); }
        }
    }
    for index in 0..count {
        let Some(span) = modifier(index) else { continue; };
        if policies[index] == CopyPolicy::Copy || unknown[index] { continue; }
        let source = if index < split { &structs[index].id.source } else { &enums[index - split].id.source };
        let message = "copy declaration contains a move-only member";
        diagnostics.push(Diagnostic {
            code: "B0003".into(), severity: DiagnosticSeverity::Error, message: message.into(),
            labels: vec![DiagnosticLabel { kind: DiagnosticLabelKind::Primary,
                span: SourceSpan::new(source.clone(), span), message: message.into() }], notes: Vec::new(),
        });
    }
    let mut enum_policies = policies.split_off(split);
    let mut struct_policies = policies;
    if project_copyback {
        for (index, structure) in structs.iter().enumerate() {
            struct_policies[index] = struct_policies[struct_indices[&&structure.id]];
        }
        for (index, enumeration) in enums.iter().enumerate() {
            enum_policies[index] = enum_policies[enum_indices[&&enumeration.id]];
        }
    }
    (struct_policies, enum_policies)
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ReferencePlaceId {
    pub source: SourceIdentity,
    pub function_span: ByteSpan,
    pub declaration_span: ByteSpan,
    pub block_span: ByteSpan,
    pub binding: ReferenceBindingId,
    pub projections: Vec<ReferencePlaceProjection>,
    pub place: ScalarPlace,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct ReferenceBindingId {
    pub source: SourceIdentity,
    pub function_span: ByteSpan,
    pub declaration_span: ByteSpan,
    pub block_span: ByteSpan,
    pub kind: ReferenceBindingKind,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum ReferenceBindingKind {
    Declared,
    ModuleStorage,
    CallOutput { point: CfgPointId, output: usize },
    CheckerSnapshotField(usize),
    ContextualFormal,
    CheckerArrayObservation { occurrence: usize, coordinate: bool },
    ProjectedTreeFormalLane { formal: usize, lane: usize },
}

impl Ord for ReferenceBindingId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (
            &self.source.project,
            &self.source.package,
            &self.source.path,
            &self.source.revision,
            self.function_span.start,
            self.function_span.end,
            self.declaration_span.start,
            self.declaration_span.end,
            self.block_span.start,
            self.block_span.end,
            &self.kind,
        )
            .cmp(&(
                &other.source.project,
                &other.source.package,
                &other.source.path,
                &other.source.revision,
                other.function_span.start,
                other.function_span.end,
                other.declaration_span.start,
                other.declaration_span.end,
                other.block_span.start,
                other.block_span.end,
                &other.kind,
            ))
    }
}

impl PartialOrd for ReferenceBindingId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ReferencePlaceProjection {
    Field(ScalarFieldReference),
    EnumPayload { enumeration: ScalarEnumId, variant: u32, position: usize },
    Index(ScalarExpression),
    Dereference(Box<ReferenceLoanId>),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ReferenceLoanId {
    pub mode: ScalarReferenceMutability,
    pub origin_place: ReferencePlaceId,
    pub creation_span: ByteSpan,
    pub parent: Option<Box<ReferenceLoanId>>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct ReturnedAllocationId {
    pub source: SourceIdentity,
    pub function_span: ByteSpan,
    pub declaration_span: ByteSpan,
    pub creation_span: ByteSpan,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ReferenceOrigin {
    ModuleStorage {
        loan: ReferenceLoanId,
    },
    Fresh {
        allocation: ReturnedAllocationId,
        loan: ReferenceLoanId,
    },
    BorrowedFrom {
        parameter: usize,
        loan: ReferenceLoanId,
    },
    Null {
        span: ByteSpan,
    },
    Invalid {
        origin_span: ByteSpan,
        conflict_span: ByteSpan,
    },
}

// Both graph views share instruction identity, source, and edges. The
// transfer solver usually updates only its origin facts, which are kept
// outside the shared point so such an update cannot copy an instruction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReferenceFlowPoint {
    fixed: std::sync::Arc<ReferenceFlowPointFixed>,
    pub possible_origins: Option<BTreeSet<ReferenceOriginId>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReferenceFlowPointFixed {
    pub id: CfgPointId,
    pub kind: CfgPointKind,
    pub source_span: SourceSpan,
    pub scope: ReferenceScopeId,
    pub successors: Vec<CfgPointId>,
}

#[derive(Deserialize)]
pub(super) struct ReferenceFlowPointWire {
    pub id: CfgPointId,
    pub kind: CfgPointKind,
    pub source_span: SourceSpan,
    pub scope: ReferenceScopeId,
    pub possible_origins: Option<BTreeSet<ReferenceOriginId>>,
    pub successors: Vec<CfgPointId>,
}

impl ReferenceFlowPoint {
    pub(super) fn from_fields(point: ReferenceFlowPointWire) -> Self {
        Self {
            fixed: std::sync::Arc::new(ReferenceFlowPointFixed {
                id: point.id, kind: point.kind, source_span: point.source_span,
                scope: point.scope, successors: point.successors,
            }),
            possible_origins: point.possible_origins,
        }
    }

    pub(super) fn fields(&self) -> &ReferenceFlowPointFixed {
        &self.fixed
    }
    pub(super) fn fields_and_origins_mut(&mut self)
        -> (&mut ReferenceFlowPointFixed, &mut Option<BTreeSet<ReferenceOriginId>>)
    {
        (std::sync::Arc::make_mut(&mut self.fixed), &mut self.possible_origins)
    }

}

impl std::ops::Deref for ReferenceFlowPoint {
    type Target = ReferenceFlowPointFixed;

    fn deref(&self) -> &Self::Target { &self.fixed }
}

impl std::ops::DerefMut for ReferenceFlowPoint {
    fn deref_mut(&mut self) -> &mut Self::Target { std::sync::Arc::make_mut(&mut self.fixed) }
}

impl Serialize for ReferenceFlowPoint {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        let mut state = serializer.serialize_struct("ReferenceFlowPoint", 6)?;
        state.serialize_field("id", &self.id)?;
        state.serialize_field("kind", &self.kind)?;
        state.serialize_field("source_span", &self.source_span)?;
        state.serialize_field("scope", &self.scope)?;
        state.serialize_field("possible_origins", &self.possible_origins)?;
        state.serialize_field("successors", &self.successors)?;
        state.end()
    }
}

impl<'de> Deserialize<'de> for ReferenceFlowPoint {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        ReferenceFlowPointWire::deserialize(deserializer).map(Self::from_fields)
    }
}

#[cfg(test)]
#[test]
fn reference_graph_shares_stable_instructions_without_sharing_transfer_writes() {
    let source = SourceIdentity::new("p".into(), "pkg".into(), "path".into(), "r1".into());
    let initial = ReferenceFlowPoint::from_fields(ReferenceFlowPointWire {
        id: CfgPointId(0), kind: CfgPointKind::Entry,
        source_span: SourceSpan::new(source, ByteSpan::new(0, 1)), scope: ReferenceScopeId(0),
        possible_origins: None, successors: vec![CfgPointId(1)],
    });
    let mut working = initial.clone();
    working.possible_origins = Some([ReferenceOriginId(1)].into_iter().collect());
    assert!(std::sync::Arc::ptr_eq(&initial.fixed, &working.fixed));
    working.successors.push(CfgPointId(2));
    assert!(!std::sync::Arc::ptr_eq(&initial.fixed, &working.fixed));
    assert_eq!(initial.successors, [CfgPointId(1)]);
    assert!(initial.possible_origins.is_none());
    let wire = serde_json::to_value(&working).unwrap();
    assert_eq!(wire.as_object().unwrap().len(), 6);
    assert_eq!(wire["source_span"]["source"]["path"], "path");
    assert_eq!(serde_json::from_value::<ReferenceFlowPoint>(wire).unwrap(), working);
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd, Serialize, Deserialize)]
pub struct ReferenceOriginId(pub usize);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct CfgPointId(pub usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ReferenceScopeId(pub usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum CoreOperationId {
    ArrayLen,
    Alloc,
    Free,
    Invalidate,
    Rebind,
    SystemPanic,
    ThisArtifactId,
    DeclareArtifact,
    IntTrunc,
    IntExtend,
    UintToFloat,
    SintToFloat,
    FloatToSintTrunc,
    FloatToUintTrunc,
    FloatTrunc,
    FloatExtend,
    Bitcast,
    Offset,
    Load,
    PointerCast,
    AddWrapping,
    SubWrapping,
    MulWrapping,
    DivTrunc,
    Rem,
    FloatFloor,
    FloatCeil,
    FloatRoundNearest,
    SizeOf,
    AlignOf,
    Store,
    GlobalRegion,
    FreeAll,
}

impl CoreOperationId {
    pub(crate) fn float_rounding_intrinsic(self) -> Option<&'static str> {
        Some(match self {
            Self::FloatFloor => "llvm.floor",
            Self::FloatCeil => "llvm.ceil",
            Self::FloatRoundNearest => "llvm.roundeven",
            _ => return None,
        })
    }

    pub(crate) fn integer_arithmetic(self) -> Option<BinaryOperator> {
        Some(match self {
            Self::AddWrapping => BinaryOperator::Add,
            Self::SubWrapping => BinaryOperator::Subtract,
            Self::MulWrapping => BinaryOperator::Multiply,
            Self::DivTrunc => BinaryOperator::Divide,
            Self::Rem => BinaryOperator::Remainder,
            _ => return None,
        })
    }

    pub(crate) fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "array_len" => Self::ArrayLen,
            "alloc" => Self::Alloc,
            "free" => Self::Free,
            "invalidate" => Self::Invalidate,
            "rebind" => Self::Rebind,
            "system_panic" => Self::SystemPanic,
            "this_artifact_id" => Self::ThisArtifactId,
            "declare_artifact" => Self::DeclareArtifact,
            "int_trunc" => Self::IntTrunc,
            "int_extend" => Self::IntExtend,
            "uint_to_float" => Self::UintToFloat,
            "sint_to_float" => Self::SintToFloat,
            "float_to_sint_trunc" => Self::FloatToSintTrunc,
            "float_to_uint_trunc" => Self::FloatToUintTrunc,
            "float_trunc" => Self::FloatTrunc,
            "float_extend" => Self::FloatExtend,
            "bitcast" => Self::Bitcast,
            "offset" => Self::Offset,
            "load" => Self::Load,
            "store" => Self::Store,
            "global_region" => Self::GlobalRegion,
            "free_all" => Self::FreeAll,
            "pointer_cast" => Self::PointerCast,
            "add_wrapping" => Self::AddWrapping,
            "sub_wrapping" => Self::SubWrapping,
            "mul_wrapping" => Self::MulWrapping,
            "div_trunc" => Self::DivTrunc,
            "rem" => Self::Rem,
            "float_floor" => Self::FloatFloor,
            "float_ceil" => Self::FloatCeil,
            "float_round_nearest" => Self::FloatRoundNearest,
            "size_of" => Self::SizeOf,
            "align_of" => Self::AlignOf,
            _ => return None,
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ConcreteCallSelection {
    Declaration,
    Overload(ScalarOverloadSelection),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ResolvedCallTarget {
    Core(CoreOperationId),
    LocalCallable(ReferenceBindingId),
    ModuleCallable {
        source: SourceIdentity,
        declaration_span: ByteSpan,
        concrete: ConcreteCallSelection,
    },
    ExternCallable {
        source: SourceIdentity,
        declaration_span: ByteSpan,
    },
    CallableField {
        receiver_place: ReferencePlaceId,
        field: ScalarStructFieldId,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ResolvedCallSite {
    source_span: SourceSpan,
    target: ResolvedCallTarget,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum InvalidationInputs {
    Invalidate,
    Free,
    Rebind {
        raw_address: ScalarExpression,
        raw_span: SourceSpan,
        length: ScalarExpression,
        length_span: SourceSpan,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct InvalidationCandidate {
    pub origin: ReferenceOriginId,
    pub place: ReferencePlaceId,
    pub loan: ReferenceLoanId,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ReleaseTarget {
    Raw {
        binding: ReferenceBindingId,
    },
    Checked {
        address_point: CfgPointId,
        candidates: Vec<InvalidationCandidate>,
        address_span: SourceSpan,
        #[serde(default)]
        addresses_runtime_array_descriptor: bool,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum CfgPointKind {
    Entry,
    CaptureAssignmentPrevious {
        writes: Vec<CfgPointId>,
    },
    MatchDispatch { scrutinee: CfgPointId, borrowed: bool },
    MatchOutput(Vec<CfgPointId>),
    ProjectedOutputForward { captured: CfgPointId },
    BorrowEnumPayload {
        scrutinee: CfgPointId,
        enumeration: ScalarEnumId,
        variant: u32,
        position: usize,
        mode: ScalarReferenceMutability,
    },
    ScopeEnter,
    ScopeExit,
    Evaluate(ScalarExpression),
    Borrow {
        place: ReferencePlaceId,
        loan: ReferenceLoanId,
    },
    ReborrowThrough {
        mode: ScalarReferenceMutability,
        place: ScalarPlace,
        pointer_point: CfgPointId,
    },
    Bind {
        binding: ReferenceBindingId,
    },
    Assign {
        target: ReferencePlaceId,
        rhs_point: CfgPointId,
        previous_origins: BTreeSet<ReferenceOriginId>,
        previous_loans: Vec<ReferenceLoanId>,
    },
    AssignThrough {
        place: ScalarPlace,
        pointer_point: CfgPointId,
        rhs_point: CfgPointId,
        candidates: Vec<InvalidationCandidate>,
        previous_origins: BTreeSet<ReferenceOriginId>,
        previous_loans: Vec<ReferenceLoanId>,
    },
    Read {
        binding: ReferenceBindingId,
    },
    ReadPlace {
        place: ScalarPlace,
        pointer_point: Option<CfgPointId>,
        candidates: Vec<ReferencePlaceId>,
        reads_origin: bool,
    },
    Call {
        expression: ScalarExpression,
        output: usize,
        target: ResolvedCallTarget,
        argument_points: Vec<CfgPointId>,
    },
    Move {
        place: ReferencePlaceId,
        ty: ScalarType,
        owner: ReferenceBindingId,
    },
    DeferredMove {
        place: ReferencePlaceId,
        ty: ScalarType,
        owner: ReferenceBindingId,
    },
    DeferredArrayElement {
        place: ScalarPlace,
        ty: ScalarType,
    },
    MoveThrough {
        place: ScalarPlace,
        ty: ScalarType,
        pointer_point: CfgPointId,
        candidates: Vec<InvalidationCandidate>,
    },
    DeferredMoveThrough {
        place: ScalarPlace,
        ty: ScalarType,
        pointer_point: CfgPointId,
        candidates: Vec<InvalidationCandidate>,
    },
    Release {
        target: ReleaseTarget,
    },
    Invalidate {
        address_point: CfgPointId,
        candidates: Vec<InvalidationCandidate>,
        operation: CoreOperationId,
        address_span: SourceSpan,
        inputs: InvalidationInputs,
    },
    Branch {
        condition: ScalarExpression,
    },
    FallibleMaterialization { binding: ReferenceBindingId },
    Join,
    ReturnOutput {
        output: usize,
        value_point: CfgPointId,
        checked: bool,
    },
    Return,
    ConditionalOutput {
        then_point: CfgPointId,
        else_point: CfgPointId,
    },
    /// An authenticated check-only statement, not a runtime call or load.
    #[doc(hidden)]
    CheckerRequire,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum RuntimeArrayReadOrigin {
    Unseen,
    Null,
    Local(ReferenceOriginId),
    Formal(ReferenceOriginId),
    Refused,
}

#[derive(Clone, Debug)]
pub(crate) struct RuntimeArrayReadSite {
    pub(crate) occurrence: usize,
    pub(crate) field: Option<(usize, ScalarStructFieldId)>,
    pub(crate) handle: Option<ByteSpan>,
    // One backing shared by every reachable non-null origin.
    pub(super) origin: RuntimeArrayReadOrigin,
}

#[derive(Clone, Debug)]
pub(crate) struct RuntimeArrayChildSite {
    pub(super) borrow: CfgPointId,
    pub(crate) occurrence: usize,
    pub(crate) handle: ByteSpan,
    pub(super) pointer: CfgPointId,
    pub(super) parent: ReferenceOriginId,
    pub(super) mutable_representation: bool,
    pub(super) lexical_install: Option<RuntimeArrayChildInstall>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct RuntimeArrayChildInstall {
    pub(crate) parent_borrow: CfgPointId,
    pub(crate) parent_bind: CfgPointId,
    pub(crate) parent_read: CfgPointId,
    pub(crate) child_borrow: CfgPointId,
    pub(crate) child_bind: CfgPointId,
}

#[derive(Clone, Debug)]
pub(crate) struct RuntimeArrayExclusiveSite {
    pub(crate) occurrence: usize,
    pub(crate) pointer: CfgPointId,
    pub(crate) handle: ByteSpan,
    pub(crate) origin: ReferenceOriginId,
    pub(super) reached: bool,
    pub(super) refused: bool,
    pub(crate) portable_install: Option<(CfgPointId, CfgPointId)>,
}

#[derive(Clone, Debug)]
pub(crate) struct RuntimeArrayFieldSite {
    pub(crate) owner: ReferenceBindingId,
    pub(crate) field: ScalarStructFieldId,
    pub(crate) leaf: usize,
    pub(crate) prefix: usize,
    pub(crate) selector: usize,
    pub(crate) borrow: Option<(ScalarReferenceMutability, ReferenceOriginId)>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct CheckedRetirementFlow {
    pub(crate) local_sites: BTreeSet<CfgPointId>,
    pub(crate) formal_sites: BTreeMap<CfgPointId, usize>,
    pub(crate) required_inputs: BTreeSet<usize>,
    pub(crate) call_requirements: HashMap<CfgPointId, BTreeSet<usize>>,
    pub(crate) shared_peers: HashMap<CfgPointId, BTreeSet<(usize, usize)>>,
    pub(crate) outgoing: BTreeMap<CfgPointId, Vec<(usize, Vec<InvalidationCandidate>)>>,
}

#[cfg_attr(not(test), derive(Clone))]
#[derive(Debug, Default, Serialize, Deserialize)]
pub struct ScalarReferenceCfg {
    #[serde(skip)]
    pub(crate) checked_retirement: Option<Box<CheckedRetirementFlow>>,
    pub facts: Vec<ReferenceOrigin>,
    pub points: Vec<ReferenceFlowPoint>,
    pub initial_points: Vec<ReferenceFlowPoint>,
    pub allocations: BTreeSet<ReferenceBindingId>,
    // Typed local array receivers may own storage delivered by the initializer.
    // Codegen's exact result provenance distinguishes those from aliases.
    #[serde(default)]
    pub(crate) array_receiver_release_candidates: BTreeSet<ReferenceBindingId>,
    #[serde(default)]
    pub(crate) nominal_qualified_owners: BTreeSet<ReferenceBindingId>,
    #[serde(skip)]
    pub(crate) kinded_region_plan: Option<Box<reference::region_obligations::RegionPlan>>,
    #[serde(default)]
    pub(crate) regional_receiving_pairs: Vec<(ByteSpan, usize, usize, Vec<ScalarStructFieldId>)>,
    #[serde(default)]
    pub(crate) regional_borrowed_pairs: Vec<(ByteSpan, ReferenceBindingId, usize, Vec<ScalarStructFieldId>)>,
    #[serde(default)]
    pub(crate) regional_return_pairs: Vec<(usize, usize, Vec<ScalarStructFieldId>)>,
    #[serde(default)]
    pub(crate) regional_borrowed_returns: Vec<(usize, usize, Vec<ScalarStructFieldId>)>,
    #[serde(default)]
    pub(crate) unwritten_raw_bindings: BTreeSet<ReferenceBindingId>,
    #[serde(default)]
    pub(crate) fallible_array_declarations: Vec<(ReferenceBindingId, ReferenceOriginId)>,
    #[serde(default)]
    // (branch, allocation, selected edge is true branch, materialized)
    pub(crate) fallible_array_guards: Vec<(CfgPointId, ReferenceBindingId, bool, bool)>,
    #[serde(skip)]
    pub specialized_policies: Vec<SpecializedCopyPolicy>,
    #[serde(skip)]
    guarded_scalar_allocation: Option<Box<[reference::GuardedScalarAllocation]>>,
    #[serde(skip)]
    pub(crate) observed_runtime_allocations: Option<Box<[(u32, u32)]>>,
    #[serde(skip)]
    pub(crate) primary_call_points: HashMap<reference::OccurrenceOrdinal, CfgPointId>,
    // Lexical call ownership is authoritative only with complete prepared providers.
    #[serde(skip)]
    pub(crate) indirect_checked_returns: BTreeSet<CfgPointId>,
    #[serde(skip)]
    pub(crate) runtime_array_read_sites: HashMap<CfgPointId, RuntimeArrayReadSite>,
    #[serde(skip)]
    pub(crate) runtime_array_child_sites: Vec<RuntimeArrayChildSite>,
    #[serde(skip)]
    pub(crate) runtime_array_exclusive_sites: HashMap<CfgPointId, RuntimeArrayExclusiveSite>,
    #[serde(skip)]
    pub(crate) runtime_array_field_sites: HashMap<CfgPointId, RuntimeArrayFieldSite>,
    #[serde(skip)]
    pub(crate) raw_indexed_array_roots: BTreeSet<ReferenceBindingId>,
}

impl PartialEq for ScalarReferenceCfg {
    fn eq(&self, other: &Self) -> bool {
        self.checked_retirement == other.checked_retirement
            && self.facts == other.facts
            && self.points == other.points
            && self.initial_points == other.initial_points
            && self.allocations == other.allocations
            && self.array_receiver_release_candidates == other.array_receiver_release_candidates
            && self.nominal_qualified_owners == other.nominal_qualified_owners
            && self.regional_receiving_pairs == other.regional_receiving_pairs
            && self.regional_borrowed_pairs == other.regional_borrowed_pairs
            && self.regional_return_pairs == other.regional_return_pairs
            && self.regional_borrowed_returns == other.regional_borrowed_returns
            && self.unwritten_raw_bindings == other.unwritten_raw_bindings
            && self.fallible_array_declarations == other.fallible_array_declarations
            && self.fallible_array_guards == other.fallible_array_guards
            && self.specialized_policies == other.specialized_policies
    }
}

impl Eq for ScalarReferenceCfg {}

impl ScalarReferenceCfg {
    pub(crate) fn guarded_scalar_allocations(&self) -> &[reference::GuardedScalarAllocation] {
        self.guarded_scalar_allocation.as_deref().unwrap_or_default()
    }

    #[cfg(test)]
    pub(crate) fn guarded_scalar_allocation(&self) -> Option<&reference::GuardedScalarAllocation> {
        match self.guarded_scalar_allocations() { [site] => Some(site), _ => None }
    }

    #[cfg(test)]
    pub(crate) fn unsealed_for_test(facts: Vec<ReferenceOrigin>, points: Vec<ReferenceFlowPoint>) -> Self {
        Self {
            facts,
            points,
            initial_points: Vec::new(),
            allocations: BTreeSet::new(),
            specialized_policies: Vec::new(),
            observed_runtime_allocations: None,
            guarded_scalar_allocation: None,
            primary_call_points: HashMap::new(),
            runtime_array_read_sites: HashMap::new(),
            runtime_array_child_sites: Vec::new(),
            runtime_array_exclusive_sites: HashMap::new(),
            runtime_array_field_sites: HashMap::new(),
            checked_retirement: None,
            raw_indexed_array_roots: Default::default(),
            ..Default::default()
        }
    }

    /// A direct formal loan origin, not an extent. The private call cohort
    /// must supply the extent before this pending read can be admitted.
    pub(super) fn pending_runtime_array_formal(
        &self, id: CfgPointId,
    ) -> Option<(usize, &ReferenceBindingId)> {
        let CfgPointKind::ReadPlace { pointer_point: Some(pointer), reads_origin: false, .. } =
            &self.points.get(id.0)?.kind else { return None };
        let RuntimeArrayReadOrigin::Formal(origin) = self.runtime_array_read_sites.get(&id)?.origin
        else { return None; };
        if !self.points.get(id.0)?.possible_origins.as_ref()?.contains(&origin) { return None; }
        let ReferenceOrigin::BorrowedFrom { parameter, loan } = self.facts.get(origin.0)? else { return None; };
        let CfgPointKind::Read { binding } = &self.points.get(pointer.0)?.kind else { return None; };
        (loan.mode == ScalarReferenceMutability::Shared && loan.parent.is_none()
            && loan.origin_place.projections.is_empty() && loan.origin_place.binding == *binding)
            .then_some((*parameter, binding))
    }

    pub(crate) fn runtime_array_read_origin(&self, id: CfgPointId) -> Option<&ReferenceBindingId> {
        let read = self.points.get(id.0)?;
        let CfgPointKind::ReadPlace { pointer_point: Some(_), reads_origin: false, .. } = &read.kind
        else { return None; };
        let RuntimeArrayReadOrigin::Local(origin) = self.runtime_array_read_sites.get(&id)?.origin
        else { return None; };
        if !read.possible_origins.as_ref()?.contains(&origin) { return None; }
        let ReferenceOrigin::Fresh { loan, .. } = self.facts.get(origin.0)? else { return None; };
        (loan.mode == ScalarReferenceMutability::Shared && loan.parent.is_none()
            && loan.origin_place.projections.is_empty() && self.allocations.contains(&loan.origin_place.binding))
            .then_some(&loan.origin_place.binding)
    }

    pub(crate) fn runtime_array_field_site(
        &self, point: CfgPointId, site: &RuntimeArrayFieldSite,
    ) -> bool {
        let Some(point) = self.points.get(point.0) else { return false; };
        let place = match (&point.kind, site.borrow) {
            (CfgPointKind::ReadPlace { pointer_point: None, candidates, reads_origin: false, .. }, None) => {
                let [place] = candidates.as_slice() else { return false; };
                place
            }
            (CfgPointKind::Assign { target, .. }, None) => target,
            (CfgPointKind::Borrow { place, loan }, Some((mode, origin))) => {
                let Some(ReferenceOrigin::Fresh { allocation, loan: issued }) = self.facts.get(origin.0)
                    else { return false; };
                if loan.mode != mode || loan.parent.is_some() || &loan.origin_place != place || issued != loan
                    || allocation.source != point.source_span.source || allocation.function_span != place.function_span
                    || allocation.declaration_span != site.owner.declaration_span
                    || allocation.creation_span != loan.creation_span || loan.creation_span != point.source_span.range
                    || !point.possible_origins.as_ref().is_some_and(|ids| ids.len() == 1 && ids.contains(&origin))
                { return false; }
                place
            }
            _ => return false,
        };
        if place.binding != site.owner || place.declaration_span != site.owner.declaration_span
            || !self.allocations.contains(&site.owner)
        { return false; }
        let ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(field), .. } = &place.place else { return false; };
        let ScalarPlace::Index { base, index, .. } = base.as_ref() else { return false; };
        field == &site.field && matches!(base.as_ref(), ScalarPlace::Name { .. })
            && matches!(place.projections.as_slice(),
                [ReferencePlaceProjection::Index(selected),
                    ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(actual))]
                if selected == index.as_ref() && actual == field)
    }

    pub(crate) fn runtime_array_exclusive_origin(
        &self, point: CfgPointId, site: &RuntimeArrayExclusiveSite,
    ) -> Option<&ReferenceBindingId> {
        if !site.reached || site.refused { return None; }
        let access = self.points.get(point.0)?;
        let pointer = self.points.get(site.pointer.0)?;
        let CfgPointKind::Read { binding } = &pointer.kind else { return None; };
        if binding.declaration_span != site.handle || pointer.scope != access.scope
            || !pointer.possible_origins.as_ref().is_some_and(|ids| ids.len() == 1 && ids.contains(&site.origin))
        { return None; }
        let ReferenceOrigin::Fresh { loan, .. } = self.facts.get(site.origin.0)? else { return None; };
        let owner = &loan.origin_place;
        if loan.mode != ScalarReferenceMutability::Mutable || loan.parent.is_some()
            || !owner.projections.is_empty() || !matches!(owner.place, ScalarPlace::Name { .. })
            || !self.allocations.contains(&owner.binding)
        { return None; }

        let (place, candidate, read) = match &access.kind {
            CfgPointKind::ReadPlace { place, pointer_point: Some(actual), candidates, reads_origin: false }
                if *actual == site.pointer
                    && access.possible_origins.as_ref().is_some_and(|ids| ids.len() == 1 && ids.contains(&site.origin)) =>
            {
                let [candidate] = candidates.as_slice() else { return None; };
                (place, candidate, true)
            }
            CfgPointKind::AssignThrough { place, pointer_point: actual, candidates, .. }
                if *actual == site.pointer =>
            {
                let [candidate] = candidates.as_slice() else { return None; };
                if candidate.origin != site.origin || candidate.loan != *loan { return None; }
                (place, &candidate.place, false)
            }
            _ => return None,
        };
        let ScalarPlace::Index { base, index, .. } = place else { return None; };
        let ScalarPlace::Dereference { pointer: authored_pointer, .. } = base.as_ref() else { return None; };
        if !matches!(authored_pointer.as_ref(), ScalarExpression::Name { span, .. } if *span == pointer.source_span.range)
            || candidate.place != *place || candidate.binding != owner.binding
            || candidate.source != owner.source || candidate.function_span != owner.function_span
            || candidate.declaration_span != owner.declaration_span || candidate.block_span != owner.block_span
        { return None; }
        // Reads retain the exact traversed loan in their projection.
        // Writes retain that loan on the AssignThrough candidate itself.
        match (read, candidate.projections.as_slice()) {
            (true, [ReferencePlaceProjection::Dereference(actual), ReferencePlaceProjection::Index(selected)])
                if actual.as_ref() == loan && selected == index.as_ref() => Some(&owner.binding),
            (false, [ReferencePlaceProjection::Index(selected)])
                if selected == index.as_ref() => Some(&owner.binding),
            _ => None,
        }
    }

    pub(crate) fn runtime_array_portable_child(
        &self, site: &RuntimeArrayChildSite,
    ) -> Option<(RuntimeArrayChildInstall, ReferenceOriginId, ReferenceOriginId, &ReferenceBindingId)> {
        let owner = self.runtime_array_child_origin(site)?;
        let install = site.lexical_install?;
        let child = *self.points.get(install.child_borrow.0)?.possible_origins.as_ref()?.first()?;
        Some((install, site.parent, child, owner))
    }

    pub(crate) fn runtime_array_child_origin(&self, site: &RuntimeArrayChildSite) -> Option<&ReferenceBindingId> {
        if site.mutable_representation { return None; }
        let point = self.points.get(site.borrow.0)?;
        let CfgPointKind::Read { binding } = &self.points.get(site.pointer.0)?.kind else { return None; };
        if binding.declaration_span != site.handle { return None; }
        let CfgPointKind::Borrow { place, loan } = &point.kind else { return None; };
        let origins = point.possible_origins.as_ref()?;
        let child = *origins.first().filter(|_| origins.len() == 1)?;
        let ReferenceOrigin::Fresh { loan: issued, allocation } = self.facts.get(child.0)? else { return None; };
        let ReferenceOrigin::Fresh { loan: parent, allocation: original } = self.facts.get(site.parent.0)? else { return None; };
        (loan == issued && allocation == original && loan.parent.as_deref() == Some(parent)
            && (loan.mode == ScalarReferenceMutability::Shared || parent.mode == ScalarReferenceMutability::Mutable)
            && parent.parent.is_none() && parent.origin_place.projections.is_empty()
            && matches!(parent.origin_place.place, ScalarPlace::Name { .. })
            && place.binding == parent.origin_place.binding && place == &loan.origin_place
            && self.allocations.contains(&place.binding))
            .then_some(&place.binding)
    }

    pub(crate) fn primary_call_point(
        &self,
        ordinal: reference::OccurrenceOrdinal,
    ) -> Option<CfgPointId> {
        let &id = self.primary_call_points.get(&ordinal)?;
        [&self.points, &self.initial_points]
            .into_iter()
            .all(|points| {
                points.get(id.0).is_some_and(|point| {
                    point.id == id && matches!(point.kind, CfgPointKind::Call { output: 0, .. })
                })
            })
            .then_some(id)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SpecializedCopyPolicy {
    pub call_point: CfgPointId,
    pub template_source: SourceIdentity,
    pub template_function_span: ByteSpan,
    pub template_point: CfgPointId,
    pub ty: ScalarType,
    pub policy: CopyPolicy,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReferenceAnalysisErrorReason {
    MissingResolvedBinding,
    MissingResolvedCallTarget,
    UnprovedLocalSharedCallableFamily,
    MissingCheckedExpressionResult { ordinal: usize },
    MissingCheckedPlaceType { ordinal: usize },
    MissingCheckedCallSignature { ordinal: usize },
    MissingCheckedReferenceOrigin,
    AlreadyReleasedAllocation,
    UnavailableFallibleAllocation,
    UnsupportedFallibleAllocationAccess,
    UnsupportedFallibleWholeAggregateRead,
    NonLexicalFallibleStructInitializer,
    MissingGuardedAllocationProof,
    UnprovedArrayLength,
    UnprovedWidenedArrayTransfer,
    UnprovedFallibleCallInitializer,
    UnprovedReturnedArraySelector,
    MissingRequiredDereferenceOrigin,
    UnwrittenRawPointerRead,
    RegionReleaseMissing,
    RegionReleaseRepeated,
    RegionMemberRequiresFreeAll,
    RegionOwnerOutsideFlow,
    FallibleArrayRequiresMaterialization,
    UnprovedCheckedArrayIndex,
    MissingDereferencedArrayExtent,
    MissingDereferencedArrayWriteExtent,
    UnprovedIndexedChildRelease,
    UnprovedIndexedRootRelease,
    MoveFromArrayElement,
    MovedPlace,
    AssignmentValueOwnershipNotImplemented,
    AssignmentDestinationsOverlap,
}

impl ReferenceAnalysisErrorReason {
    fn message(self) -> &'static str {
        match self {
            Self::MissingResolvedBinding => "missing resolved binding",
            Self::MissingResolvedCallTarget => "missing resolved call target",
            Self::UnprovedLocalSharedCallableFamily => "local shared callable family has no closed checked-read authority",
            Self::MissingCheckedExpressionResult { .. } => "missing checked expression result",
            Self::MissingCheckedPlaceType { .. } => "missing checked place type",
            Self::MissingCheckedCallSignature { .. } => "missing checked call signature",
            Self::MissingCheckedReferenceOrigin => "missing checked-reference origin",
            Self::AlreadyReleasedAllocation => "allocation has already been released",
            Self::UnavailableFallibleAllocation => "fallible allocation is not known to be available",
            Self::UnsupportedFallibleAllocationAccess => "fallible allocation access is not a supported whole Copy overwrite or direct guarded read",
            Self::UnsupportedFallibleWholeAggregateRead => "whole fallible struct read requires a proven Copy type",
            Self::NonLexicalFallibleStructInitializer => "fallible struct initializer requires a literal or a lexical binding of the field type",
            Self::UnprovedReturnedArraySelector => "returned array index requires an exact bounded selector",
            Self::UnprovedArrayLength => "core.array_len requires an exact local array extent",
            Self::UnprovedFallibleCallInitializer => "fallible call initializer requires a checked allocation-free scalar callable",
            Self::UnprovedWidenedArrayTransfer => "widened array backing must remain in its original local binding",
            Self::MissingGuardedAllocationProof => "fallible allocation requires an exact proven null guard for its local binding",
            Self::MissingRequiredDereferenceOrigin => "missing required dereference origin",
            Self::UnwrittenRawPointerRead => "raw pointer read before an assignment on this path",
            Self::RegionReleaseMissing => "allocator region must be retired once on this terminating path",
            Self::RegionReleaseRepeated => "allocator region already retired or transferred on this path",
            Self::RegionMemberRequiresFreeAll => "this allocation must be retired by its region owner",
            Self::RegionOwnerOutsideFlow => "allocator region owner is not established for this operation",
            Self::FallibleArrayRequiresMaterialization => "fallible allocation used without proving it succeeded",
            Self::UnprovedCheckedArrayIndex => "checked projected borrow requires a proved in-range index",
            Self::MissingDereferencedArrayExtent => "checked runtime array indexing requires the extent of the dereferenced backing",
            Self::MissingDereferencedArrayWriteExtent => "checked runtime array write requires the extent of the dereferenced backing",
            Self::UnprovedIndexedChildRelease => "indexed child release must identify one live backing with no remaining borrow",
            Self::UnprovedIndexedRootRelease => "indexed array release must identify the live containing allocation and all children",
            Self::MoveFromArrayElement => "array elements cannot be moved individually",
            Self::MovedPlace => "read or move of unavailable place",
            Self::AssignmentDestinationsOverlap => "assignment targets require a distinctness proof",
            Self::AssignmentValueOwnershipNotImplemented => "this assignment result still requires ownership-aware capture",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReferenceAnalysisError {
    MissingBinding {
        source_span: SourceSpan,
        name: String,
    },
    MissingOrigin {
        source_span: SourceSpan,
        binding_id: ReferenceBindingId,
        reason: ReferenceAnalysisErrorReason,
    },
    MissingContext {
        source_span: SourceSpan,
        reason: ReferenceAnalysisErrorReason,
    },
    ConflictingPlace {
        source_span: SourceSpan,
        origins: Vec<SourceSpan>,
    },
}

impl ReferenceAnalysisError {
    fn source_span(&self) -> &SourceSpan {
        match self {
            Self::MissingBinding { source_span, .. }
            | Self::MissingOrigin { source_span, .. }
            | Self::MissingContext { source_span, .. }
            | Self::ConflictingPlace { source_span, .. } => source_span,
        }
    }

    fn reason(&self) -> ReferenceAnalysisErrorReason {
        match self {
            Self::MissingBinding { .. } => ReferenceAnalysisErrorReason::MissingResolvedBinding,
            Self::MissingOrigin { reason, .. } | Self::MissingContext { reason, .. } => *reason,
            Self::ConflictingPlace { .. } => ReferenceAnalysisErrorReason::MovedPlace,
        }
    }

    fn diagnostic(&self) -> super::Diagnostic {
        let reason = self.reason();
        let message = match reason {
            ReferenceAnalysisErrorReason::MissingCheckedExpressionResult { ordinal }
            | ReferenceAnalysisErrorReason::MissingCheckedPlaceType { ordinal }
            | ReferenceAnalysisErrorReason::MissingCheckedCallSignature { ordinal } => {
                format!("{} (occurrence {ordinal})", reason.message())
            }
            _ => reason.message().to_owned(),
        };
        let mut labels = vec![super::DiagnosticLabel {
            kind: super::DiagnosticLabelKind::Primary,
            span: self.source_span().clone(),
            message: message.clone(),
        }];
        if let Self::ConflictingPlace { origins, .. } = self {
            for origin in origins {
                if !labels.iter().any(|label| label.span == *origin) {
                    labels.push(super::DiagnosticLabel {
                        kind: super::DiagnosticLabelKind::Secondary,
                        span: origin.clone(),
                        message: "origin of conflicting place or loan".to_owned(),
                    });
                }
            }
        }
        super::Diagnostic {
            code: "B0003".to_owned(),
            severity: super::DiagnosticSeverity::Error,
            message,
            labels,
            notes: Vec::new(),
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct ScalarStructId {
    pub source: SourceIdentity,
    pub index: usize,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
pub struct ScalarAllocationIdentity {
    pub binding: String,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ScalarAutomaticReturnResultState {
    Live,
    Transferred,
    Released,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarAutomaticReturnResult {
    pub aggregate_type: ScalarType,
    pub allocation_identity: ScalarAllocationIdentity,
    pub state: ScalarAutomaticReturnResultState,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct ScalarEnumId {
    pub source: SourceIdentity,
    pub index: usize,
}

impl Ord for ScalarEnumId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (
            &self.source.project,
            &self.source.package,
            &self.source.path,
            &self.source.revision,
            self.index,
        )
            .cmp(&(
                &other.source.project,
                &other.source.package,
                &other.source.path,
                &other.source.revision,
                other.index,
            ))
    }
}

impl PartialOrd for ScalarEnumId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ScalarStructId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (
            &self.source.project,
            &self.source.package,
            &self.source.path,
            &self.source.revision,
            self.index,
        )
            .cmp(&(
                &other.source.project,
                &other.source.package,
                &other.source.path,
                &other.source.revision,
                other.index,
            ))
    }
}

impl PartialOrd for ScalarStructId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
pub struct ScalarStructFieldId {
    pub structure: ScalarStructId,
    pub index: usize,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ScalarFieldReference {
    Unresolved { name: String, span: ByteSpan },
    Resolved(ScalarStructFieldId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarTargetLayout {
    pub pointer_size: u64,
    pub pointer_alignment: u64,
}

impl ScalarTargetLayout {
    pub const WASM32: Self = Self {
        pointer_size: 4,
        pointer_alignment: 4,
    };

    pub const NATIVE64: Self = Self {
        pointer_size: 8,
        pointer_alignment: 8,
    };
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarOutput {
    pub ty: ScalarType,
    pub span: ByteSpan,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarOutputSequence {
    pub outputs: Vec<ScalarOutput>,
    pub span: ByteSpan,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ScalarPlace {
    Name {
        name: String,
        span: ByteSpan,
    },
    Contextual {
        binding: ReferenceBindingId,
        ty: ScalarType,
        span: ByteSpan,
    },
    Field {
        base: Box<ScalarPlace>,
        field: ScalarFieldReference,
        span: ByteSpan,
    },
    Dereference {
        pointer: Box<ScalarExpression>,
        raw_explicit: bool,
        span: ByteSpan,
    },
    Index {
        base: Box<ScalarPlace>,
        index: Box<ScalarExpression>,
        span: ByteSpan,
        index_span: ByteSpan,
    },
}

// Shape only; callers must authenticate the prepared borrow and backing.
pub(crate) fn immediate_shared_array_place(place: &ScalarPlace) -> Option<(&ScalarPlace, ByteSpan)> {
    let ScalarPlace::Dereference { pointer, .. } = place else { return None; };
    match pointer.as_ref() {
        ScalarExpression::CheckedAddress { mutability: ScalarReferenceMutability::Shared,
            place: source @ ScalarPlace::Name { .. }, span } => Some((source, *span)),
        _ => None,
    }
}

#[derive(Clone, Debug, PartialEq)]
enum ScalarPlaceIdentity {
    Name(String),
    Contextual(ReferenceBindingId),
    Field(Box<ScalarPlaceIdentity>, ScalarFieldIdentity),
    Dereference(Box<ScalarExpressionIdentity>),
    Index(Box<ScalarPlaceIdentity>, Box<ScalarExpressionIdentity>),
}

#[derive(Clone, Debug, PartialEq)]
enum ScalarFieldIdentity {
    Unresolved(String),
    Resolved(ScalarStructFieldId),
}

#[derive(Clone, Debug, PartialEq)]
enum ScalarExpressionIdentity {
    CallableLiteral(ByteSpan, Vec<String>, ScalarBlockIdentity),
    Assignment(Option<BinaryOperator>, Vec<ScalarPlaceIdentity>, Vec<ScalarExpressionIdentity>),
    EnumConstructor(String, String, Vec<ScalarExpressionIdentity>),
    Match(Box<ScalarExpressionIdentity>, Vec<(String, Vec<String>, ScalarBlockIdentity)>),
    RuntimeMatch(runtime_enum_match::Occurrence),
    Name(String),
    Contextual(ReferenceBindingId),
    Member(String, String),
    ValueField(Box<ScalarExpressionIdentity>, String, Vec<ScalarExpressionIdentity>),
    Integer(BigInt),
    InvalidInteger,
    Float(f64),
    InvalidFloat,
    Boolean(bool),
    Char(char),
    Utf8(Vec<u8>),
    RawAddress(ScalarPlaceIdentity),
    CheckedAddress(ScalarReferenceMutability, ScalarPlaceIdentity),
    Dereference(ScalarPlaceIdentity),
    IndexedRead(ScalarPlaceIdentity),
    IndexedInvoke(Box<ScalarExpressionIdentity>, Vec<ScalarExpressionIdentity>),
    StructLiteral(Vec<(String, ScalarExpressionIdentity)>),
    AllocatorQualifiedStructLiteral(Vec<(String, Option<ScalarExpressionIdentity>, ScalarExpressionIdentity)>),
    ArrayLiteral(Vec<ScalarExpressionIdentity>),
    GeneratedArray(Box<ScalarExpressionIdentity>, Box<ScalarExpressionIdentity>),
    IndexedCall(ScalarPlaceIdentity, Vec<ScalarExpressionIdentity>),
    AnonymousCallable(ByteSpan),
    Binary(
        BinaryOperator,
        Box<ScalarExpressionIdentity>,
        Box<ScalarExpressionIdentity>,
    ),
    Unary(UnaryOperator, Box<ScalarExpressionIdentity>),
    Call(
        Option<String>,
        String,
        Vec<ScalarTypeIdentity>,
        Vec<ScalarExpressionIdentity>,
    ),
    If(
        Box<ScalarExpressionIdentity>,
        ScalarBlockIdentity,
        ScalarBlockIdentity,
    ),
    UnitIf(Box<ScalarExpressionIdentity>, ScalarBlockIdentity),
    Block(ScalarBlockIdentity),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum ScalarTypeIdentity {
    Unit,
    Bool,
    I8,
    I16,
    I32,
    I64,
    I128,
    U8,
    U16,
    U32,
    U64,
    U128,
    F32,
    F64,
    Char,
    ArtifactId,
    StorageRegion,
    RawPointer(Box<ScalarTypeIdentity>),
    CheckedReference(ScalarReferenceMutability, Box<ScalarTypeIdentity>),
    Callable(Vec<ScalarTypeIdentity>, Vec<ScalarTypeIdentity>),
    Named(String),
    Qualified(String, String),
    Struct(ScalarStructId),
    Enum(ScalarEnumId),
    Array(Box<ScalarTypeIdentity>, u64),
    RuntimeArray(Box<ScalarTypeIdentity>),
    Error,
}

#[derive(Clone, Debug, PartialEq)]
struct ScalarBlockIdentity {
    items: Vec<ScalarBlockItemIdentity>,
    final_output_values: Vec<(usize, ScalarTypeIdentity)>,
    unsafe_context: bool,
}

#[derive(Clone, Debug, PartialEq)]
enum ScalarBlockItemIdentity {
    LocalFunction(ByteSpan, String, ScalarTypeIdentity, Vec<String>, ScalarBlockIdentity),
    LocalBinding(
        String,
        ScalarTypeIdentity,
        ScalarExpressionIdentity,
        Vec<(String, ScalarTypeIdentity)>,
    ),
    Expression(ScalarExpressionIdentity),
    Assignment(Option<BinaryOperator>, Vec<ScalarPlaceIdentity>, Vec<ScalarExpressionIdentity>),
}

fn scalar_place_identity(place: &ScalarPlace) -> ScalarPlaceIdentity {
    match place {
        ScalarPlace::Name { name, .. } => ScalarPlaceIdentity::Name(name.clone()),
        ScalarPlace::Contextual { binding, .. } => ScalarPlaceIdentity::Contextual(binding.clone()),
        ScalarPlace::Field { base, field, .. } => ScalarPlaceIdentity::Field(
            Box::new(scalar_place_identity(base)),
            match field {
                ScalarFieldReference::Unresolved { name, .. } => {
                    ScalarFieldIdentity::Unresolved(name.clone())
                }
                ScalarFieldReference::Resolved(id) => ScalarFieldIdentity::Resolved(id.clone()),
            },
        ),
        ScalarPlace::Dereference { pointer, .. } => {
            ScalarPlaceIdentity::Dereference(Box::new(scalar_expression_identity(pointer)))
        }
        ScalarPlace::Index { base, index, .. } => ScalarPlaceIdentity::Index(
            Box::new(scalar_place_identity(base)),
            Box::new(scalar_expression_identity(index)),
        ),
    }
}

fn scalar_place_target_span(place: &ScalarPlace) -> ByteSpan {
    match place {
        ScalarPlace::Name { span, .. } | ScalarPlace::Contextual { span, .. } | ScalarPlace::Dereference { span, .. } => *span,
        ScalarPlace::Field { base, span, .. } | ScalarPlace::Index { base, span, .. } => {
            ByteSpan::new(scalar_place_target_span(base).start, span.end)
        }
    }
}

fn scalar_expression_identity(expression: &ScalarExpression) -> ScalarExpressionIdentity {
    match expression {
        ScalarExpression::CallableLiteral(literal) => ScalarExpressionIdentity::CallableLiteral(
            literal.span, literal.parameters.clone(), scalar_block_identity(&literal.body),
        ),
        ScalarExpression::Match { scrutinee, arms, .. } => ScalarExpressionIdentity::Match(
            Box::new(scalar_expression_identity(scrutinee)),
            arms.iter().map(|arm| (arm.variant.clone(), arm.bindings.iter().map(|(name, _)| name.clone()).collect(),
                scalar_block_identity(&arm.body))).collect(),
        ),
        ScalarExpression::EnumConstructor { enumeration, variant, arguments, .. } =>
            ScalarExpressionIdentity::EnumConstructor(enumeration.clone(), variant.clone(),
                arguments.iter().map(scalar_expression_identity).collect()),
        ScalarExpression::Assignment(assignment) => ScalarExpressionIdentity::Assignment(
            assignment.compound.as_ref().map(|operator| operator.operator.clone()),
            assignment.targets.iter().map(|target| scalar_place_identity(&target.place)).collect(),
            assignment.values.iter().map(scalar_expression_identity).collect(),
        ),
        ScalarExpression::RuntimeMatch(site) => ScalarExpressionIdentity::RuntimeMatch(site.clone()),
        ScalarExpression::Name { name, .. } => ScalarExpressionIdentity::Name(name.clone()),
        ScalarExpression::Contextual { binding, .. } => ScalarExpressionIdentity::Contextual(binding.clone()),
        ScalarExpression::Member { receiver, name, .. } => {
            ScalarExpressionIdentity::Member(receiver.clone(), name.clone())
        }
        ScalarExpression::ValueField { receiver, name, indices, .. } => ScalarExpressionIdentity::ValueField(
            Box::new(scalar_expression_identity(receiver)), name.clone(),
            indices.iter().map(scalar_expression_identity).collect(),
        ),
        ScalarExpression::Integer { value, .. } => ScalarExpressionIdentity::Integer(value.clone()),
        ScalarExpression::InvalidInteger { .. } => ScalarExpressionIdentity::InvalidInteger,
        ScalarExpression::Float { value, .. } => ScalarExpressionIdentity::Float(*value),
        ScalarExpression::InvalidFloat { .. } => ScalarExpressionIdentity::InvalidFloat,
        ScalarExpression::Boolean { value, .. } => ScalarExpressionIdentity::Boolean(*value),
        ScalarExpression::Char { value, .. } => ScalarExpressionIdentity::Char(*value),
        ScalarExpression::Utf8 { value, .. } => ScalarExpressionIdentity::Utf8(value.clone()),
        ScalarExpression::RawAddress { place, .. } => {
            ScalarExpressionIdentity::RawAddress(scalar_place_identity(place))
        }
        ScalarExpression::CheckedAddress {
            mutability, place, ..
        } => ScalarExpressionIdentity::CheckedAddress(*mutability, scalar_place_identity(place)),
        ScalarExpression::Dereference { place, .. } => {
            ScalarExpressionIdentity::Dereference(scalar_place_identity(place))
        }
        ScalarExpression::IndexedRead { place, .. } => {
            ScalarExpressionIdentity::IndexedRead(scalar_place_identity(place))
        }
        ScalarExpression::StructLiteral { fields, .. } if fields.iter().any(|field| field.allocator.is_some()) =>
            ScalarExpressionIdentity::AllocatorQualifiedStructLiteral(fields.iter().map(|field| (
                field.name.clone(),
                field.allocator.as_ref().map(scalar_expression_identity),
                scalar_expression_identity(&field.value),
            )).collect()),
        ScalarExpression::IndexedInvoke { selected, arguments, .. } => ScalarExpressionIdentity::IndexedInvoke(
            Box::new(scalar_expression_identity(selected)), arguments.iter().map(scalar_expression_identity).collect(),
        ),
        ScalarExpression::StructLiteral { fields, .. } => ScalarExpressionIdentity::StructLiteral(
            fields
                .iter()
                .map(|field| (field.name.clone(), scalar_expression_identity(&field.value)))
                .collect(),
        ),
        ScalarExpression::AnonymousCallable { span, .. } => ScalarExpressionIdentity::AnonymousCallable(*span),
        ScalarExpression::GeneratedArray { factory, count, .. } => ScalarExpressionIdentity::GeneratedArray(
            Box::new(scalar_expression_identity(factory)), Box::new(scalar_expression_identity(count)),
        ),
        ScalarExpression::ArrayLiteral { elements, .. } => ScalarExpressionIdentity::ArrayLiteral(
            elements.iter().map(scalar_expression_identity).collect(),
        ),
        ScalarExpression::IndexedCall { place, arguments, .. } =>
            ScalarExpressionIdentity::IndexedCall(scalar_place_identity(place),
                arguments.iter().map(scalar_expression_identity).collect()),
        ScalarExpression::Binary {
            operator,
            left,
            right,
            ..
        } => ScalarExpressionIdentity::Binary(
            operator.clone(),
            Box::new(scalar_expression_identity(left)),
            Box::new(scalar_expression_identity(right)),
        ),
        ScalarExpression::Unary {
            operator, operand, ..
        } => ScalarExpressionIdentity::Unary(
            operator.clone(),
            Box::new(scalar_expression_identity(operand)),
        ),
        ScalarExpression::Call {
            receiver,
            name,
            type_arguments,
            arguments,
            ..
        } => ScalarExpressionIdentity::Call(
            receiver.clone(),
            name.clone(),
            type_arguments
                .iter()
                .map(|argument| scalar_type_identity(&argument.ty))
                .collect(),
            arguments.iter().map(scalar_expression_identity).collect(),
        ),
        ScalarExpression::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => ScalarExpressionIdentity::If(
            Box::new(scalar_expression_identity(condition)),
            scalar_block_identity(then_branch),
            scalar_block_identity(else_branch),
        ),
        ScalarExpression::UnitIf {
            condition,
            then_branch,
            ..
        } => ScalarExpressionIdentity::UnitIf(
            Box::new(scalar_expression_identity(condition)),
            scalar_block_identity(then_branch),
        ),
        ScalarExpression::Block(block) => {
            ScalarExpressionIdentity::Block(scalar_block_identity(block))
        }
    }
}

fn scalar_type_identity(ty: &ScalarType) -> ScalarTypeIdentity {
    match ty {
        ScalarType::Unit => ScalarTypeIdentity::Unit,
        ScalarType::Bool => ScalarTypeIdentity::Bool,
        ScalarType::I8 => ScalarTypeIdentity::I8,
        ScalarType::I16 => ScalarTypeIdentity::I16,
        ScalarType::I32 => ScalarTypeIdentity::I32,
        ScalarType::I64 => ScalarTypeIdentity::I64,
        ScalarType::I128 => ScalarTypeIdentity::I128,
        ScalarType::U8 => ScalarTypeIdentity::U8,
        ScalarType::U16 => ScalarTypeIdentity::U16,
        ScalarType::U32 => ScalarTypeIdentity::U32,
        ScalarType::U64 => ScalarTypeIdentity::U64,
        ScalarType::U128 => ScalarTypeIdentity::U128,
        ScalarType::F32 => ScalarTypeIdentity::F32,
        ScalarType::F64 => ScalarTypeIdentity::F64,
        ScalarType::Char => ScalarTypeIdentity::Char,
        ScalarType::ArtifactId => ScalarTypeIdentity::ArtifactId,
        ScalarType::StorageRegion => ScalarTypeIdentity::StorageRegion,
        ScalarType::RawPointer(inner) => {
            ScalarTypeIdentity::RawPointer(Box::new(scalar_type_identity(inner)))
        }
        ScalarType::CheckedReference { mutability, inner } => {
            ScalarTypeIdentity::CheckedReference(*mutability, Box::new(scalar_type_identity(inner)))
        }
        ScalarType::Callable {
            outputs,
            parameters,
        } => ScalarTypeIdentity::Callable(
            outputs
                .outputs
                .iter()
                .map(|output| scalar_type_identity(&output.ty))
                .collect(),
            parameters.iter().map(scalar_type_identity).collect(),
        ),
        ScalarType::Named { name, .. } => ScalarTypeIdentity::Named(name.clone()),
        ScalarType::Qualified {
            receiver, member, ..
        } => ScalarTypeIdentity::Qualified(receiver.clone(), member.clone()),
        ScalarType::Struct(id) => ScalarTypeIdentity::Struct(id.clone()),
        ScalarType::Enum(id) => ScalarTypeIdentity::Enum(id.clone()),
        ScalarType::Array {
            element, length, ..
        } => ScalarTypeIdentity::Array(Box::new(scalar_type_identity(element)), *length),
        ScalarType::RuntimeArray { element, .. } => {
            ScalarTypeIdentity::RuntimeArray(Box::new(scalar_type_identity(element)))
        }
        ScalarType::Error => ScalarTypeIdentity::Error,
    }
}

fn scalar_block_identity(block: &ScalarBlock) -> ScalarBlockIdentity {
    ScalarBlockIdentity {
        items: block
            .items
            .iter()
            .map(|item| match item {
                ScalarBlockItem::LocalFunction(function) => ScalarBlockItemIdentity::LocalFunction(
                    function.span, function.name.clone(), scalar_type_identity(&function.signature),
                    function.parameters.clone(), scalar_block_identity(&function.body),
                ),
                ScalarBlockItem::LocalBinding(binding) => ScalarBlockItemIdentity::LocalBinding(
                    binding.name.clone(),
                    scalar_type_identity(&binding.declared_type),
                    scalar_expression_identity(&binding.value),
                    binding
                        .receivers
                        .iter()
                        .map(|receiver| (receiver.name.clone(), scalar_type_identity(&receiver.ty)))
                        .collect(),
                ),
                ScalarBlockItem::Expression(expression) => {
                    ScalarBlockItemIdentity::Expression(scalar_expression_identity(expression))
                }
                ScalarBlockItem::Assignment(assignment) => ScalarBlockItemIdentity::Assignment(
                    assignment.compound.as_ref().map(|operator| operator.operator.clone()),
                    assignment
                        .targets
                        .iter()
                        .map(|target| scalar_place_identity(&target.place))
                        .collect(),
                    assignment
                        .values
                        .iter()
                        .map(scalar_expression_identity)
                        .collect(),
                ),
            })
            .collect(),
        final_output_values: block
            .final_output_values
            .iter()
            .map(|value| (value.position, scalar_type_identity(&value.ty)))
            .collect(),
        unsafe_context: block.unsafe_context,
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarLayout {
    pub size: u64,
    pub alignment: u64,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarStructField {
    pub id: ScalarStructFieldId,
    pub name: String,
    pub name_span: ByteSpan,
    pub ty: ScalarType,
    pub declaration_index: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub packed_bits: Option<ScalarPackedBits>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarPackedBits {
    pub offset: u32,
    pub width: u32,
}

#[cfg_attr(not(test), derive(Clone))]
#[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarStruct {
    pub id: ScalarStructId,
    pub name: String,
    pub name_span: ByteSpan,
    pub fields: Vec<ScalarStructField>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bit_backing: Option<ScalarType>,
    pub copy_policy: CopyPolicy,
    pub copy_modifier_span: Option<ByteSpan>,
    pub span: ByteSpan,
}

fn resolved_struct_field<'a>(
    receiver_type: &ScalarType,
    field_name: &str,
    structs: &'a [ScalarStruct],
) -> Option<&'a ScalarStructField> {
    let ScalarType::Struct(id) = receiver_type else {
        return None;
    };
    structs
        .iter()
        .find(|structure| structure.id == *id)?
        .fields
        .iter()
        .find(|field| field.name == field_name)
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarEnumVariant {
    pub name: String,
    pub name_span: ByteSpan,
    pub tag: u32,
    pub payload: Vec<ScalarType>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarEnum {
    pub id: ScalarEnumId,
    pub name: String,
    pub name_span: ByteSpan,
    pub variants: Vec<ScalarEnumVariant>,
    pub copy_policy: CopyPolicy,
    pub copy_modifier_span: Option<ByteSpan>,
    pub span: ByteSpan,
}

impl ScalarEnum {
    pub fn variants(&self) -> &[ScalarEnumVariant] {
        &self.variants
    }

    // Retain the original Dev2 tagged-union representation; only the
    // legacy i32 helper needs this predicate, not the layout itself.
    pub(super) fn has_tag_only_layout(&self) -> bool {
        self.variants.iter().all(|variant| variant.payload.is_empty())
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarOutputReceiver {
    pub name: String,
    pub name_span: ByteSpan,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contextual_storage: Option<ReferenceBindingId>,
    pub ty: ScalarType,
    pub allocation_length: Option<ScalarExpression>,
    #[serde(default)]
    pub allocator: Option<ScalarExpression>,
    pub span: ByteSpan,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ScalarBindingOutputOrigin {
    SingleExpression,
    IndependentExpressions,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarStructLiteral {
    pub fields: Vec<ScalarStructLiteralField>,
    pub span: ByteSpan,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarStructLiteralField {
    pub name: String,
    pub name_span: ByteSpan,
    #[serde(default)]
    pub allocator: Option<ScalarExpression>,
    pub value: ScalarExpression,
    pub span: ByteSpan,
}

pub(crate) fn is_inline_ordinary_scalar(ty: &ScalarType) -> bool {
    reference::aggregate::ordinary_value(ty)
}

pub(crate) fn has_inline_aggregate_field(fields: &[ScalarStructLiteralField]) -> bool {
    fields.iter().any(|field| matches!(&field.value,
        ScalarExpression::StructLiteral { .. } | ScalarExpression::ArrayLiteral { .. }))
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarTypeArgument {
    pub ty: ScalarType,
    pub span: ByteSpan,
}

fn is_error_type(ty: &ScalarType) -> bool {
    matches!(ty, ScalarType::Error)
}

/// An allocator is an ordinary struct with exact callable fields, not a
/// compiler-owned type. The selected callable is loaded from that instance.
pub(crate) fn allocator_protocol_field<'a>(
    record: &'a ScalarStruct,
    name: &str,
) -> Option<&'a ScalarStructField> {
    let byte_pointer = ScalarType::RawPointer(Box::new(ScalarType::U8));
    let (params, result): (&[ScalarType], _) = match name {
        "alloc" => (&[ScalarType::U64, ScalarType::U64], &byte_pointer),
        "free" => (std::slice::from_ref(&byte_pointer), &ScalarType::Unit),
        "free_all" => (&[], &ScalarType::Unit),
        _ => return None,
    };
    record.fields.iter().find(|field| {
        let ScalarType::Callable { parameters, outputs } = &field.ty else { return false; };
        let [output] = outputs.outputs.as_slice() else { return false; };
        field.name == name && parameters.len() == params.len()
            && parameters.iter().zip(params).all(|(a, b)| scalar_type_equal(a, b))
            && scalar_type_equal(&output.ty, result)
    })
}

/// Protocol chosen by checked field identity. A free-all-only record never
/// turns into the standard allocator just because there is no individual free.
pub(crate) enum AllocatorReleaseMode<'a> {
    Individual(&'a ScalarStructField),
    Region(&'a ScalarStructField),
}

pub(crate) struct AllocatorProtocol<'a> {
    pub(crate) allocate: &'a ScalarStructField,
    pub(crate) release: AllocatorReleaseMode<'a>,
}

pub(crate) fn allocator_protocol(record: &ScalarStruct) -> Option<AllocatorProtocol<'_>> {
    let allocate = allocator_protocol_field(record, "alloc")?;
    let release = if let Some(free) = allocator_protocol_field(record, "free") {
        AllocatorReleaseMode::Individual(free)
    } else {
        AllocatorReleaseMode::Region(allocator_protocol_field(record, "free_all")?)
    };
    Some(AllocatorProtocol { allocate, release })
}

pub(crate) fn scalar_type_equal(left: &ScalarType, right: &ScalarType) -> bool {
    scalar_type_equal_with_array_widening(left, right, true)
}

// Widening applies to array values at an array context. It does not silently
// widen the input or output type of a stored callable value: those are its ABI.
fn scalar_type_equal_with_array_widening(
    left: &ScalarType,
    right: &ScalarType,
    allow_array_widening: bool,
) -> bool {
    if is_error_type(left) || is_error_type(right) {
        return false;
    }
    match (left, right) {
        (ScalarType::RawPointer(left), ScalarType::RawPointer(right)) => {
            scalar_type_equal_with_array_widening(left, right, allow_array_widening)
        }
        (
            ScalarType::CheckedReference {
                mutability: left_mutability,
                inner: left_inner,
            },
            ScalarType::CheckedReference {
                mutability: right_mutability,
                inner: right_inner,
            },
        ) => left_mutability == right_mutability && scalar_type_equal_with_array_widening(left_inner, right_inner, allow_array_widening),
        (
            ScalarType::Array {
                element: left_element,
                length: left_length,
                ..
            },
            ScalarType::Array {
                element: right_element,
                length: right_length,
                ..
            },
        ) => left_length == right_length && scalar_type_equal_with_array_widening(left_element, right_element, allow_array_widening),
        (
            ScalarType::RuntimeArray { element: left, .. },
            ScalarType::RuntimeArray { element: right, .. },
        ) => scalar_type_equal_with_array_widening(left, right, allow_array_widening),
        (
            ScalarType::RuntimeArray { element: left, .. },
            ScalarType::Array { element: right, .. },
        )
        | (
            ScalarType::Array { element: left, .. },
            ScalarType::RuntimeArray { element: right, .. },
        ) => allow_array_widening
            && scalar_type_equal_with_array_widening(left, right, allow_array_widening),
        (ScalarType::Named { name: left, .. }, ScalarType::Named { name: right, .. }) => {
            left == right
        }
        (
            ScalarType::Callable {
                outputs: left_outputs,
                parameters: left_parameters,
            },
            ScalarType::Callable {
                outputs: right_outputs,
                parameters: right_parameters,
            },
        ) => {
            left_outputs.outputs.len() == right_outputs.outputs.len()
                && left_outputs
                    .outputs
                    .iter()
                    .zip(&right_outputs.outputs)
                    .all(|(left, right)| scalar_type_equal_with_array_widening(&left.ty, &right.ty, false))
                && left_parameters.len() == right_parameters.len()
                && left_parameters
                    .iter()
                    .zip(right_parameters)
                    .all(|(left, right)| scalar_type_equal_with_array_widening(left, right, false))
        }
        (ScalarType::RawPointer(_), _) | (_, ScalarType::RawPointer(_)) => false,
        (ScalarType::CheckedReference { .. }, _) | (_, ScalarType::CheckedReference { .. }) => {
            false
        }
        (ScalarType::Callable { .. }, _) | (_, ScalarType::Callable { .. }) => false,
        _ => left == right,
    }
}

pub(crate) fn substitute_type(ty: &ScalarType, substitutions: &BTreeMap<String, ScalarType>) -> ScalarType {
    match ty {
        ScalarType::Named { name, .. } => substitutions
            .get(name)
            .cloned()
            .unwrap_or_else(|| ty.clone()),
        ScalarType::RawPointer(inner) => {
            ScalarType::RawPointer(Box::new(substitute_type(inner, substitutions)))
        }
        ScalarType::CheckedReference { mutability, inner } => ScalarType::CheckedReference {
            mutability: *mutability,
            inner: Box::new(substitute_type(inner, substitutions)),
        },
        ScalarType::Array {
            element,
            length,
            length_span,
            span,
        } => ScalarType::Array {
            element: Box::new(substitute_type(element, substitutions)),
            length: *length,
            length_span: *length_span,
            span: *span,
        },
        ScalarType::RuntimeArray { element, span } => ScalarType::RuntimeArray {
            element: Box::new(substitute_type(element, substitutions)),
            span: *span,
        },
        ScalarType::Callable {
            outputs,
            parameters,
        } => ScalarType::Callable {
            outputs: ScalarOutputSequence {
                outputs: outputs
                    .outputs
                    .iter()
                    .map(|output| ScalarOutput {
                        ty: substitute_type(&output.ty, substitutions),
                        span: output.span,
                    })
                    .collect(),
                span: outputs.span,
            },
            parameters: parameters
                .iter()
                .map(|parameter| substitute_type(parameter, substitutions))
                .collect(),
        },
        _ => ty.clone(),
    }
}

fn substitute_generic_callable(
    signature: &ScalarType,
    parameters: &[ScalarGenericParameter],
    type_arguments: &[ScalarTypeArgument],
) -> Option<ScalarType> {
    if parameters.is_empty() {
        return Some(signature.clone());
    }
    if parameters.len() != type_arguments.len() {
        return None;
    }
    let substitutions = parameters
        .iter()
        .zip(type_arguments)
        .map(|(parameter, argument)| (parameter.name.clone(), argument.ty.clone()))
        .collect();
    Some(substitute_type(signature, &substitutions))
}

fn infer_overload_substitutions(
    pattern: &ScalarType,
    actual: &ScalarType,
    parameters: &[ScalarGenericParameter],
    substitutions: &mut BTreeMap<String, ScalarType>,
) -> bool {
    if let ScalarType::Named { name, .. } = pattern {
        if parameters.iter().any(|parameter| parameter.name == *name) {
            if let Some(previous) = substitutions.get(name) {
                return scalar_type_equal(previous, actual);
            }
            substitutions.insert(name.clone(), actual.clone());
            return true;
        }
    }
    match (pattern, actual) {
        (ScalarType::RawPointer(pattern), ScalarType::RawPointer(actual)) => {
            infer_overload_substitutions(pattern, actual, parameters, substitutions)
        }
        (
            ScalarType::CheckedReference {
                mutability: pattern_mutability,
                inner: pattern_inner,
            },
            ScalarType::CheckedReference {
                mutability: actual_mutability,
                inner: actual_inner,
            },
        ) if pattern_mutability == actual_mutability => {
            infer_overload_substitutions(pattern_inner, actual_inner, parameters, substitutions)
        }
        (
            ScalarType::Array {
                element: pattern_element,
                length: pattern_length,
                ..
            },
            ScalarType::Array {
                element: actual_element,
                length: actual_length,
                ..
            },
        ) if pattern_length == actual_length => {
            infer_overload_substitutions(pattern_element, actual_element, parameters, substitutions)
        }
        (
            ScalarType::RuntimeArray { element: pattern, .. },
            ScalarType::RuntimeArray { element: actual, .. },
        ) => infer_overload_substitutions(pattern, actual, parameters, substitutions),
        (
            ScalarType::Callable {
                outputs: pattern_outputs,
                parameters: pattern_parameters,
            },
            ScalarType::Callable {
                outputs: actual_outputs,
                parameters: actual_parameters,
            },
        ) => {
            pattern_outputs.outputs.len() == actual_outputs.outputs.len()
                && pattern_parameters.len() == actual_parameters.len()
                && pattern_outputs
                    .outputs
                    .iter()
                    .zip(&actual_outputs.outputs)
                    .all(|(pattern, actual)| {
                        infer_overload_substitutions(
                            &pattern.ty,
                            &actual.ty,
                            parameters,
                            substitutions,
                        )
                    })
                && pattern_parameters
                    .iter()
                    .zip(actual_parameters)
                    .all(|(pattern, actual)| {
                        infer_overload_substitutions(pattern, actual, parameters, substitutions)
                    })
        }
        _ => scalar_type_equal(pattern, actual),
    }
}

#[derive(Clone, Debug)]
enum ScalarOverloadArgument {
    IntegerLiteral,
    Typed(ScalarType),
}

fn infer_overload_argument(
    pattern: &ScalarType,
    argument: &ScalarOverloadArgument,
    parameters: &[ScalarGenericParameter],
    substitutions: &mut BTreeMap<String, ScalarType>,
) -> bool {
    match argument {
        ScalarOverloadArgument::Typed(actual) => {
            infer_overload_substitutions(pattern, actual, parameters, substitutions)
        }
        ScalarOverloadArgument::IntegerLiteral => {
            matches!(pattern, ScalarType::Named { name, .. } if parameters.iter().any(|parameter| parameter.name == *name))
                || is_integer_type(pattern)
        }
    }
}

/// How the receiving context bounds a checked overload's output segment.
#[derive(Clone, Copy, PartialEq, Eq)]
enum OverloadReceivers {
    /// The last operand must fill the otherwise unfilled receivers.
    RequiredPrefix,
    /// A tail call must produce precisely the declared output sequence.
    Exact,
    /// Earlier operands use only the positions occupied by this candidate.
    AvailableSegment,
}

fn resolve_overload_candidate(
    overload: &ScalarOverloadHeader,
    arguments: &[ScalarOverloadArgument],
    expected: Option<&ScalarType>,
) -> Result<(ScalarType, ScalarOverloadSelection), &'static str> {
    let receiver = expected.map(Some);
    resolve_overload_candidate_for_receivers(
        overload, arguments, receiver.as_slice(), OverloadReceivers::RequiredPrefix,
    )
}

fn resolve_overload_candidate_for_receivers(
    overload: &ScalarOverloadHeader,
    arguments: &[ScalarOverloadArgument],
    receivers: &[Option<&ScalarType>],
    receiver_shape: OverloadReceivers,
) -> Result<(ScalarType, ScalarOverloadSelection), &'static str> {
    #[cfg(test)]
    overload::observations::record_candidate();
    let mut matches = Vec::new();
    let mut inconsistent = false;
    let mut output_mismatch = false;
    let mut unresolved_integer_literal = false;
    for (arm_index, arm) in overload.arms.iter().enumerate() {
        let ScalarType::Callable {
            outputs,
            parameters,
        } = &arm.signature
        else {
            continue;
        };
        if parameters.len() != arguments.len() {
            continue;
        }
        let mut substitutions = BTreeMap::new();
        let inputs_match = parameters.iter().zip(arguments).all(|(pattern, argument)| {
            infer_overload_argument(
                pattern,
                argument,
                &arm.generic_parameters,
                &mut substitutions,
            )
        });
        if !inputs_match {
            if !arm.generic_parameters.is_empty() {
                inconsistent = true;
            }
            continue;
        }
        if (receiver_shape == OverloadReceivers::RequiredPrefix && receivers.len() > outputs.outputs.len())
            || (receiver_shape == OverloadReceivers::Exact && receivers.len() != outputs.outputs.len())
            || !outputs.outputs.iter().zip(receivers).all(|(output, expected)| {
                expected.is_none_or(|expected| infer_overload_substitutions(
                    &output.ty,
                    expected,
                    &arm.generic_parameters,
                    &mut substitutions,
                ))
            })
        {
            output_mismatch = true;
            continue;
        }
        if arm
            .generic_parameters
            .iter()
            .any(|parameter| !substitutions.contains_key(&parameter.name))
        {
            unresolved_integer_literal |= arguments
                .iter()
                .any(|argument| matches!(argument, ScalarOverloadArgument::IntegerLiteral));
            continue;
        }
        let callable = substitute_type(&arm.signature, &substitutions);
        let ScalarType::Callable { outputs, parameters } = &callable else {
            unreachable!("overload arms are callable")
        };
        if !outputs.outputs.iter().zip(receivers).all(|(output, expected)| {
            expected.is_none_or(|expected| scalar_type_equal(&output.ty, expected))
        }) {
            output_mismatch = true;
            continue;
        }
        if !parameters
            .iter()
            .zip(arguments)
            .all(|(parameter, argument)| {
                !matches!(argument, ScalarOverloadArgument::IntegerLiteral)
                    || is_integer_type(parameter)
            })
        {
            continue;
        }
        matches.push((
            callable,
            ScalarOverloadSelection {
                arm_index,
                substitutions,
            },
        ));
    }
    match matches.len() {
        1 => Ok(matches.pop().expect("one overload candidate")),
        0 if output_mismatch => Err("overload output does not match the expected receiver"),
        0 if inconsistent => Err("overload generic substitution is inconsistent"),
        0 if unresolved_integer_literal => {
            Err("integer literal requires a unique overload parameter or output context")
        }
        0 => Err("no overload candidate matches this call"),
        _ => Err("overload call is ambiguous"),
    }
}

fn overload_argument_type(
    expression: &ScalarExpression,
    scope: &BTreeMap<String, ScalarType>,
) -> Option<ScalarOverloadArgument> {
    match expression {
        ScalarExpression::Contextual { ty, .. } => Some(ScalarOverloadArgument::Typed(ty.clone())),
        ScalarExpression::Name { name, .. } => {
            scope.get(name).cloned().map(ScalarOverloadArgument::Typed)
        }
        ScalarExpression::Integer { .. } | ScalarExpression::InvalidInteger { .. } => {
            Some(ScalarOverloadArgument::IntegerLiteral)
        }
        ScalarExpression::Boolean { .. } => Some(ScalarOverloadArgument::Typed(ScalarType::Bool)),
        ScalarExpression::Char { .. } => Some(ScalarOverloadArgument::Typed(ScalarType::Char)),
        _ => None,
    }
}

fn overload_argument_from_actual(
    expression: &ScalarExpression,
    actual: &ScalarType,
) -> ScalarOverloadArgument {
    if matches!(
        expression,
        ScalarExpression::Integer { .. } | ScalarExpression::InvalidInteger { .. }
    ) {
        ScalarOverloadArgument::IntegerLiteral
    } else {
        ScalarOverloadArgument::Typed(actual.clone())
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum BinaryOperator {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
    ShiftLeft,
    ShiftRight,
    IntegerMode(IntegerArithmeticKind, IntegerArithmeticMode),
}


#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum IntegerArithmeticKind { Add, Subtract, Multiply, Divide, Remainder }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum IntegerArithmeticMode { Wrapping, Saturating }

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum UnaryOperator {
    LogicalNot,
    BitwiseNot,
    Negate,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScalarMatchArm {
    pub variant: String,
    pub variant_span: ByteSpan,
    pub bindings: Vec<(String, ByteSpan)>,
    pub tag: Option<u32>,
    pub payload_types: Vec<ScalarType>,
    pub body: ScalarBlock,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScalarEnumConstructor {
    pub enumeration: ScalarEnumId,
    pub tag: u32,
    pub payload: Vec<ScalarType>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum ScalarExpression {
    Assignment(Box<ScalarAssignment>),
    Match {
        scrutinee: Box<ScalarExpression>,
        arms: Vec<ScalarMatchArm>,
        scrutinee_type: Option<Box<ScalarType>>,
        #[serde(skip)]
        proof_receipt: Option<runtime_enum_match::Occurrence>,
        span: ByteSpan,
    },
    EnumConstructor {
        enumeration: String,
        variant: String,
        arguments: Vec<ScalarExpression>,
        resolved: Option<Box<ScalarEnumConstructor>>,
        span: ByteSpan,
    },
    #[serde(skip)]
    RuntimeMatch(runtime_enum_match::Occurrence),
    Name {
        name: String,
        span: ByteSpan,
    },
    Contextual {
        binding: ReferenceBindingId,
        ty: ScalarType,
        span: ByteSpan,
    },
    Member {
        receiver: String,
        name: String,
        enum_tag: Option<u32>,
        receiver_span: ByteSpan,
        name_span: ByteSpan,
        span: ByteSpan,
    },
    ValueField {
        receiver: Box<ScalarExpression>,
        indices: Vec<ScalarExpression>,
        name: String,
        name_span: ByteSpan,
        span: ByteSpan,
    },
    Integer {
        value: BigInt,
        span: ByteSpan,
    },
    InvalidInteger {
        span: ByteSpan,
        error_span: Option<ByteSpan>,
    },
    Float {
        value: f64,
        spelling: String,
        span: ByteSpan,
    },
    InvalidFloat {
        span: ByteSpan,
    },
    Boolean {
        value: bool,
        span: ByteSpan,
    },
    Char {
        value: char,
        spelling: String,
        span: ByteSpan,
    },
    Utf8 {
        value: Vec<u8>,
        span: ByteSpan,
    },
    RawAddress {
        place: ScalarPlace,
        span: ByteSpan,
    },
    CheckedAddress {
        mutability: ScalarReferenceMutability,
        place: ScalarPlace,
        span: ByteSpan,
    },
    Dereference {
        place: ScalarPlace,
        span: ByteSpan,
    },
    IndexedRead {
        place: ScalarPlace,
        span: ByteSpan,
    },
    IndexedInvoke {
        selected: Box<ScalarExpression>,
        arguments: Vec<ScalarExpression>,
        span: ByteSpan,
    },
    StructLiteral {
        fields: Vec<ScalarStructLiteralField>,
        span: ByteSpan,
    },
    ArrayLiteral {
        elements: Vec<ScalarExpression>,
        span: ByteSpan,
    },
    GeneratedArray {
        factory: Box<ScalarExpression>,
        count: Box<ScalarExpression>,
        span: ByteSpan,
    },
    IndexedCall {
        place: ScalarPlace,
        arguments: Vec<ScalarExpression>,
        span: ByteSpan,
    },
    AnonymousCallable {
        parameters: Vec<(String, ByteSpan)>,
        body: Box<ScalarBlock>,
        span: ByteSpan,
    },
    Binary {
        operator: BinaryOperator,
        left: Box<ScalarExpression>,
        right: Box<ScalarExpression>,
        span: ByteSpan,
    },
    Unary {
        operator: UnaryOperator,
        operand: Box<ScalarExpression>,
        span: ByteSpan,
    },
    Call {
        receiver: Option<String>,
        name: String,
        receiver_span: Option<ByteSpan>,
        name_span: ByteSpan,
        type_arguments: Vec<ScalarTypeArgument>,
        arguments: Vec<ScalarExpression>,
        overload_selection: Option<ScalarOverloadSelection>,
        span: ByteSpan,
    },
    If {
        condition: Box<ScalarExpression>,
        then_branch: ScalarBlock,
        else_branch: ScalarBlock,
        span: ByteSpan,
    },
    UnitIf {
        condition: Box<ScalarExpression>,
        then_branch: ScalarBlock,
        span: ByteSpan,
    },
    Block(ScalarBlock),
    CallableLiteral(Box<ScalarCallableLiteral>),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarOverloadSelection {
    pub arm_index: usize,
    pub substitutions: BTreeMap<String, ScalarType>,
}

impl Eq for ScalarExpression {}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ScalarExternModule {
    Valid(String),
    Invalid {
        span: ByteSpan,
        error_span: ByteSpan,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Deserialize)]
pub struct ScalarBlock {
    pub items: Vec<ScalarBlockItem>,
    pub terminated_items: Vec<bool>,
    pub final_output_values: Vec<ScalarOutputMetadata>,
    pub span: ByteSpan,
    pub unsafe_context: bool,
}

#[derive(Clone, Debug, Eq, PartialEq, Deserialize)]
pub struct ScalarOutputMetadata {
    pub position: usize,
    pub ty: ScalarType,
    pub span: ByteSpan,
}

#[derive(Serialize)]
struct ScalarOutputWireRef<'a> {
    position: usize,
    ty: &'a ScalarType,
    span: ByteSpan,
    value: &'a ScalarExpression,
}

impl Serialize for ScalarBlock {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        use serde::ser::SerializeStruct;

        struct ExpressionProjection<'a>(&'a ScalarBlock);
        impl Serialize for ExpressionProjection<'_> {
            fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
            where
                S: serde::Serializer,
            {
                serializer.collect_seq(self.0.expressions())
            }
        }

        struct OutputProjection<'a>(&'a ScalarBlock);
        impl Serialize for OutputProjection<'_> {
            fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
            where
                S: serde::Serializer,
            {
                use serde::ser::{Error, SerializeSeq};
                let metadata = &self.0.final_output_values;
                let start = self.0.items.len().checked_sub(metadata.len()).ok_or_else(|| {
                    S::Error::custom("ScalarBlock final output count exceeds item count")
                })?;
                let mut outputs = serializer.serialize_seq(Some(metadata.len()))?;
                for (item, metadata) in self.0.items[start..].iter().zip(metadata) {
                    let ScalarBlockItem::Expression(value) = item else {
                        return Err(S::Error::custom("ScalarBlock final output is not an expression item"));
                    };
                    outputs.serialize_element(&ScalarOutputWireRef {
                        position: metadata.position,
                        ty: &metadata.ty,
                        span: metadata.span,
                        value,
                    })?;
                }
                outputs.end()
            }
        }

        let mut block = serializer.serialize_struct("ScalarBlock", 6)?;
        block.serialize_field("items", &self.items)?;
        block.serialize_field("terminated_items", &self.terminated_items)?;
        block.serialize_field("expressions", &ExpressionProjection(self))?;
        block.serialize_field("final_output_values", &OutputProjection(self))?;
        block.serialize_field("span", &self.span)?;
        block.serialize_field("unsafe_context", &self.unsafe_context)?;
        block.end()
    }
}

struct ScalarTailConditional<'a> {
    expression: &'a ScalarExpression,
    condition: &'a ScalarExpression,
    then_branch: &'a ScalarBlock,
    else_branch: &'a ScalarBlock,
    span: ByteSpan,
}

enum ScalarBlockItemRole<'a> {
    Ordinary,
    FinalOutput {
        output: usize,
        metadata: &'a ScalarOutputMetadata,
    },
}

impl ScalarBlock {
    #[cfg(test)]
    fn expression_items(&self) -> impl Iterator<Item = &ScalarExpression> {
        self.expressions()
    }

    /// The expressions in source order, borrowed from the canonical block items.
    pub fn expressions(&self) -> impl Iterator<Item = &ScalarExpression> {
        self.items.iter().filter_map(|item| match item {
            ScalarBlockItem::Expression(expression) => Some(expression),
            _ => None,
        })
    }



    pub(crate) fn final_expressions(
        &self,
    ) -> impl Iterator<Item = (&ScalarExpression, &ScalarOutputMetadata)> {
        let first_output = self.items.len() - self.final_output_values.len();
        self.items[first_output..]
            .iter()
            .zip(&self.final_output_values)
            .map(|(item, metadata)| {
                let ScalarBlockItem::Expression(expression) = item else {
                    unreachable!("canonical final output is an expression item")
                };
                (expression, metadata)
            })
    }

    pub(crate) fn tail_match(&self) -> Option<&ScalarExpression> {
        if self.final_output_values.len() != 1 { return None; }
        let (expression, _) = self.final_expressions().next()?;
        matches!(expression, ScalarExpression::Match { .. }).then_some(expression)
    }

    pub(crate) fn tail_assignment(&self) -> Option<&ScalarExpression> {
        if self.final_output_values.len() != 1 { return None; }
        let (expression, _) = self.final_expressions().next()?;
        matches!(expression, ScalarExpression::Assignment(_)).then_some(expression)
    }

    pub(crate) fn final_expression(&self, index: usize) -> Option<(&ScalarExpression, &ScalarOutputMetadata)> {
        let metadata = self.final_output_values.get(index)?;
        let first_output = self.items.len() - self.final_output_values.len();
        let ScalarBlockItem::Expression(expression) = &self.items[first_output + index] else {
            unreachable!("canonical final output is an expression item");
        };
        Some((expression, metadata))
    }

    fn tail_conditional(&self) -> Option<ScalarTailConditional<'_>> {
        if self.final_output_values.len() != 1 {
            return None;
        }
        let (expression, _) = self.final_expressions().next().expect("final output");
        let ScalarExpression::If {
            condition,
            then_branch,
            else_branch,
            span,
        } = expression
        else {
            return None;
        };
        Some(ScalarTailConditional {
            expression,
            condition,
            then_branch,
            else_branch,
            span: *span,
        })
    }

    fn items_with_output_roles(
        &self,
    ) -> impl Iterator<Item = (&ScalarBlockItem, ScalarBlockItemRole<'_>)> {
        let first_output = self.items.len() - self.final_output_values.len();
        self.items.iter().enumerate().map(move |(index, item)| {
            let role = if index < first_output {
                ScalarBlockItemRole::Ordinary
            } else {
                let output = index - first_output;
                ScalarBlockItemRole::FinalOutput {
                    output,
                    metadata: &self.final_output_values[output],
                }
            };
            (item, role)
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ScalarBlockItem {
    LocalBinding(ScalarBinding),
    Expression(ScalarExpression),
    Assignment(ScalarAssignment),
    LocalFunction(Box<ScalarFunction>),
}

#[derive(Clone, Debug, Eq, PartialEq, Deserialize)]
pub struct ScalarAssignment {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub compound: Option<ScalarAssignmentCompound>,
    pub receiver: Option<String>,
    pub target: String,
    pub receiver_span: Option<ByteSpan>,
    pub target_span: ByteSpan,
    pub targets: Vec<ScalarAssignmentTarget>,
    pub values: Vec<ScalarExpression>,
    pub span: ByteSpan,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarAssignmentCompound {
    pub operator: BinaryOperator,
    pub span: ByteSpan,
}

impl Serialize for ScalarAssignment {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::{Error, SerializeStruct};

        let value = self.values.first().ok_or_else(|| {
            S::Error::custom("ScalarAssignment has no right-hand expression")
        })?;
        let mut wire = serializer.serialize_struct("ScalarAssignment", 8 + usize::from(self.compound.is_some()))?;
        if let Some(compound) = &self.compound { wire.serialize_field("compound", compound)?; }
        wire.serialize_field("receiver", &self.receiver)?;
        wire.serialize_field("target", &self.target)?;
        wire.serialize_field("receiver_span", &self.receiver_span)?;
        wire.serialize_field("target_span", &self.target_span)?;
        wire.serialize_field("targets", &self.targets)?;
        wire.serialize_field("value", value)?;
        wire.serialize_field("values", &self.values)?;
        wire.serialize_field("span", &self.span)?;
        wire.end()
    }
}

struct ScalarAssignmentRhs<'a> {
    values: &'a [ScalarExpression],
    target_count: usize,
}

impl ScalarAssignment {
    fn rhs(&self) -> ScalarAssignmentRhs<'_> {
        ScalarAssignmentRhs {
            values: &self.values,
            target_count: self.targets.len(),
        }
    }
}

impl<'a> ScalarAssignmentRhs<'a> {
    fn evaluations(&self) -> impl Iterator<Item = (usize, &'a ScalarExpression)> {
        self.values.iter().enumerate()
    }

    fn projected_outputs(&self) -> std::ops::Range<usize> {
        if matches!(self.values, [ScalarExpression::Call { .. } | ScalarExpression::Assignment(_)]) {
            1..self.target_count
        } else {
            0..0
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarAssignmentTarget {
    pub receiver: Option<String>,
    pub target: String,
    pub receiver_span: Option<ByteSpan>,
    pub target_span: ByteSpan,
    pub span: ByteSpan,
    pub place: ScalarPlace,
}

#[derive(Clone, Debug, Eq, PartialEq, Deserialize)]
#[serde(try_from = "ScalarBindingWire")]
pub struct ScalarBinding {
    pub name: String,
    pub name_span: ByteSpan,
    pub declared_type: ScalarType,
    pub value: ScalarExpression,
    pub receivers: Vec<ScalarOutputReceiver>,
    pub output_sequence: ScalarOutputSequence,
    pub output_values: Vec<ScalarOutputMetadata>,
    secondary_initializers: Vec<ScalarExpression>,
    pub output_origin: ScalarBindingOutputOrigin,
    pub is_allocation: bool,
    pub fallible_allocation_span: Option<ByteSpan>,
    pub fallible_assignment: Option<ByteSpan>,
    pub span: ByteSpan,
}

#[derive(Deserialize)]
struct ScalarBindingWire {
    name: String,
    name_span: ByteSpan,
    declared_type: ScalarType,
    value: ScalarExpression,
    receivers: Vec<ScalarOutputReceiver>,
    output_sequence: ScalarOutputSequence,
    output_values: Vec<ScalarBindingOutputWire>,
    output_origin: ScalarBindingOutputOrigin,
    is_allocation: bool,
    #[serde(default)]
    fallible_assignment: Option<ByteSpan>,
    #[serde(default)]
    fallible_allocation_span: Option<ByteSpan>,
    span: ByteSpan,
}

#[derive(Deserialize)]
struct ScalarBindingOutputWire {
    position: usize,
    ty: ScalarType,
    span: ByteSpan,
    value: ScalarExpression,
}

impl TryFrom<ScalarBindingWire> for ScalarBinding {
    type Error = &'static str;

    fn try_from(wire: ScalarBindingWire) -> Result<Self, Self::Error> {
        if wire.output_values.len() != wire.receivers.len() {
            return Err("ScalarBinding output metadata doesn't match its receivers");
        }
        let independent = !wire.is_allocation
            && wire.output_origin == ScalarBindingOutputOrigin::IndependentExpressions;
        let mut secondary_initializers = Vec::new();
        let output_values = wire.output_values.into_iter().enumerate().map(|(index, output)| {
            if independent && index != 0 {
                secondary_initializers.push(output.value);
            }
            ScalarOutputMetadata {
                position: output.position,
                ty: output.ty,
                span: output.span,
            }
        }).collect();
        Ok(Self {
            name: wire.name,
            name_span: wire.name_span,
            declared_type: wire.declared_type,
            value: wire.value,
            receivers: wire.receivers,
            output_sequence: wire.output_sequence,
            output_values,
            secondary_initializers,
            output_origin: wire.output_origin,
            is_allocation: wire.is_allocation,
            fallible_assignment: wire.fallible_assignment,
            fallible_allocation_span: wire.fallible_allocation_span,
            span: wire.span,
        })
    }
}

impl Serialize for ScalarBinding {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::{Error, SerializeSeq, SerializeStruct};

        struct Outputs<'a>(&'a ScalarBinding);
        impl Serialize for Outputs<'_> {
            fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                let binding = self.0;
                let mut values = serializer.serialize_seq(Some(binding.output_values.len()))?;
                let projects_primary = binding.is_allocation
                    || binding.output_origin == ScalarBindingOutputOrigin::SingleExpression;
                for (index, metadata) in binding.output_values.iter().enumerate() {
                    let value = if index == 0 || projects_primary {
                        &binding.value
                    } else {
                        binding.secondary_initializers.get(index - 1).ok_or_else(|| {
                            S::Error::custom("ScalarBinding has no independent expression for its output")
                        })?
                    };
                    values.serialize_element(&ScalarOutputWireRef {
                        position: metadata.position, ty: &metadata.ty, span: metadata.span, value,
                    })?;
                }
                values.end()
            }
        }

        if self.output_values.len() != self.receivers.len() {
            return Err(S::Error::custom("ScalarBinding output metadata doesn't match its receivers"));
        }
        let mut wire = serializer.serialize_struct(
            "ScalarBinding", 10 + usize::from(self.fallible_assignment.is_some()) + usize::from(self.fallible_allocation_span.is_some()),
        )?;
        wire.serialize_field("name", &self.name)?;
        wire.serialize_field("name_span", &self.name_span)?;
        wire.serialize_field("declared_type", &self.declared_type)?;
        wire.serialize_field("value", &self.value)?;
        wire.serialize_field("receivers", &self.receivers)?;
        wire.serialize_field("output_sequence", &self.output_sequence)?;
        wire.serialize_field("output_values", &Outputs(self))?;
        wire.serialize_field("output_origin", &self.output_origin)?;
        wire.serialize_field("is_allocation", &self.is_allocation)?;
        if let Some(allocation_span) = self.fallible_allocation_span { wire.serialize_field("fallible_allocation_span", &allocation_span)?; }
        if let Some(fallible_assignment) = self.fallible_assignment {
            wire.serialize_field("fallible_assignment", &fallible_assignment)?;
        }
        wire.serialize_field("span", &self.span)?;
        wire.end()
    }
}

pub(crate) fn generated_runtime_scalar_binding(binding: &ScalarBinding) -> bool {
    !binding.is_allocation && binding.fallible_assignment.is_none() && binding.receivers.len() == 1
        && matches!(binding.declared_type, ScalarType::RuntimeArray { .. })
        // Prepared typechecking and the occurrence table authenticate the
        // extent. Its surface expression need not be an identifier or call.
        && matches!(&binding.value, ScalarExpression::GeneratedArray { factory, .. }
            if matches!(factory.as_ref(), ScalarExpression::Name { .. }))
}

pub(crate) enum ScalarBindingOutput<'a> {
    Evaluate(&'a ScalarExpression),
    ProjectPrimary { output: usize },
}

impl ScalarBinding {
    pub(crate) fn is_raw_uninitialized(&self) -> bool {
        self.is_allocation && matches!(&self.declared_type, ScalarType::RawPointer(_))
            && self.receivers.iter().all(|receiver| receiver.allocation_length.is_none())
    }

    pub(crate) fn contextual_storage(&self) -> Option<&ReferenceBindingId> {
        self.receivers.first()?.contextual_storage.as_ref()
    }

    pub(crate) fn secondary_initializers_mut(&mut self) -> impl Iterator<Item = &mut ScalarExpression> {
        self.secondary_initializers.iter_mut()
    }

    pub(crate) fn output_source(&self, position: usize) -> ScalarBindingOutput<'_> {
        if position == 0 || self.is_allocation {
            return ScalarBindingOutput::Evaluate(&self.value);
        }
        match self.output_origin {
            ScalarBindingOutputOrigin::IndependentExpressions => {
                ScalarBindingOutput::Evaluate(&self.secondary_initializers[position - 1])
            }
            ScalarBindingOutputOrigin::SingleExpression => {
                ScalarBindingOutput::ProjectPrimary { output: position }
            }
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarNamespace {
    pub binding: String,
    pub package: String,
    pub path: String,
    pub binding_span: ByteSpan,
    pub package_span: ByteSpan,
    pub path_span: ByteSpan,
    pub span: ByteSpan,
}

/// An authored callable occurrence whose signature is supplied by its receiver
/// or formal. It is not a manufactured declaration or a resolved closure.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarCallableLiteral {
    pub parameters: Vec<String>,
    pub parameter_spans: Vec<ByteSpan>,
    pub body: ScalarBlock,
    pub span: ByteSpan,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarFunction {
    pub name: String,
    pub name_span: ByteSpan,
    pub signature: ScalarType,
    pub parameters: Vec<String>,
    pub parameter_spans: Vec<ByteSpan>,
    pub body: ScalarBlock,
    #[serde(skip)]
    pub(crate) runtime_enum_match: Option<Box<runtime_enum_match::Plan>>,
    pub span: ByteSpan,
    pub generic_parameters: Vec<ScalarGenericParameter>,
    pub overload_arms: Vec<ScalarFunction>,
    pub reference_cfg: ScalarReferenceCfg,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarGenericParameter {
    pub name: String,
    pub span: ByteSpan,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarExternFunction {
    pub name: String,
    pub signature: ScalarType,
    pub unsafe_marker: bool,
    pub name_span: ByteSpan,
    pub signature_span: ByteSpan,
    pub span: ByteSpan,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarExtern {
    pub binding: String,
    pub actual_module: ScalarExternModule,
    pub kind: String,
    pub functions: Vec<ScalarExternFunction>,
    pub binding_span: ByteSpan,
    pub module_span: ByteSpan,
    pub span: ByteSpan,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ScalarItem {
    Namespace(ScalarNamespace),
    Extern(ScalarExtern),
    Binding(ScalarBinding),
    Function(ScalarFunction),
    Executable(ScalarBlockItem),
}

#[cfg_attr(not(test), derive(Clone))]
#[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarProgram {
    pub source: SourceIdentity,
    pub items: Vec<ScalarItem>,
    pub structs: Vec<ScalarStruct>,
    pub enums: Vec<ScalarEnum>,
    pub target_layout: ScalarTargetLayout,
    pub layouts: ScalarTargetLayouts,
    #[serde(skip)]
    pub resolved_assignment_outputs: ScalarAssignmentTyping,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarNamespaceBinding {
    pub binding: String,
    pub target: SourceIdentity,
    pub span: ByteSpan,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarInitializationNode {
    pub item_index: usize,
    pub span: ByteSpan,
}

// Produced by type checking direct initializer assignments only. The source
// span is the declaration identity used by callable and storage analysis.
pub(crate) type InferredModuleStorage = BTreeMap<String, (ByteSpan, ScalarType)>;

#[cfg_attr(not(test), derive(Clone))]
#[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarModule {
    pub source: SourceIdentity,
    pub items: Vec<ScalarItem>,
    pub namespace_bindings: Vec<ScalarNamespaceBinding>,
    pub members: BTreeMap<String, ScalarType>,
    pub initialization_nodes: Vec<ScalarInitializationNode>,
    pub structs: Vec<ScalarStruct>,
    pub enums: Vec<ScalarEnum>,
    pub target_layout: ScalarTargetLayout,
    pub layouts: ScalarTargetLayouts,
    #[serde(skip)]
    pub resolved_assignment_outputs: ScalarAssignmentTyping,
    #[serde(skip)]
    pub(crate) inferred_storage: InferredModuleStorage,
}

impl ScalarModule {
    pub fn new(
        source: SourceIdentity,
        items: Vec<ScalarItem>,
        namespace_bindings: Vec<ScalarNamespaceBinding>,
    ) -> Self {
        #[cfg(test)]
        layout::observations::record_module_construction();
        let mut members = BTreeMap::new();
        let mut initialization_nodes = Vec::new();
        for (item_index, item) in items.iter().enumerate() {
            let (name, ty, span) = match item {
                ScalarItem::Namespace(_) | ScalarItem::Extern(_) => continue,
                ScalarItem::Binding(binding) => {
                    (&binding.name, &binding.declared_type, binding.span)
                }
                ScalarItem::Function(function) => {
                    (&function.name, &function.signature, function.span)
                }
                ScalarItem::Executable(_) => continue,
            };
            if !is_module_private_name(name) {
                members.entry(name.clone()).or_insert_with(|| ty.clone());
            }
            initialization_nodes.push(ScalarInitializationNode { item_index, span });
        }
        Self {
            source,
            items,
            namespace_bindings,
            members,
            initialization_nodes,
            structs: Vec::new(),
            enums: Vec::new(),
            target_layout: ScalarTargetLayout::WASM32,
            layouts: ScalarTargetLayouts::new(ScalarTargetLayout::WASM32),
            resolved_assignment_outputs: ScalarAssignmentTyping::default(),
            inferred_storage: InferredModuleStorage::new(),
        }
    }

    pub fn from_program(
        program: ScalarProgram,
        namespace_bindings: Vec<ScalarNamespaceBinding>,
    ) -> Self {
        let mut module = Self::new(program.source, program.items, namespace_bindings);
        module.structs = program.structs;
        module.enums = program.enums;
        module.target_layout = program.target_layout;
        module.layouts = program.layouts;
        module.resolved_assignment_outputs = program.resolved_assignment_outputs;
        module
    }
}

impl ScalarProject {
    pub fn new(modules: Vec<ScalarModule>, initialization_order: Vec<SourceIdentity>) -> Self {
        let mut unique_initialization_order = Vec::new();
        for source in initialization_order {
            if !unique_initialization_order.contains(&source) {
                unique_initialization_order.push(source);
            }
        }
        Self {
            modules,
            initialization_order: unique_initialization_order,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarProject {
    pub modules: Vec<ScalarModule>,
    pub initialization_order: Vec<SourceIdentity>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarProjectValidation {
    pub project: ScalarProject,
    pub diagnostics: Vec<super::Diagnostic>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarValidation {
    pub program: ScalarProgram,
    pub diagnostics: Vec<super::Diagnostic>,
}

pub struct ScalarSourceDeclarations {
    source: SourceIdentity,
    items: Vec<ScalarItem>,
    structs: Vec<ScalarStruct>,
    enums: Vec<ScalarEnum>,
    diagnostics: Vec<super::Diagnostic>,
    #[allow(dead_code)]
    contextual_places: contextual::ContextualPlaces,
    build_proofs: Vec<CstNode>,
    // Guarded plans, not executable declarations or lowering authority.
    #[allow(dead_code)]
    runtime_enum_matches: Vec<runtime_enum_match::Plan>,
}

impl ScalarSourceDeclarations {
    pub fn source(&self) -> &SourceIdentity {
        &self.source
    }

    pub fn diagnostics(&self) -> &[super::Diagnostic] {
        &self.diagnostics
    }

    pub fn namespaces(&self) -> impl Iterator<Item = &ScalarNamespace> {
        self.items.iter().filter_map(|item| match item {
            ScalarItem::Namespace(namespace) => Some(namespace),
            _ => None,
        })
    }
}

pub struct ScalarPreparationInputs {
    pub target_layout: ScalarTargetLayout,
}

pub fn derive_scalar_program(parse: &ParseResult) -> ScalarValidation {
    derive_scalar_program_with_layout(parse, ScalarTargetLayout::WASM32)
}

pub fn derive_scalar_program_with_layout(
    parse: &ParseResult,
    target_layout: ScalarTargetLayout,
) -> ScalarValidation {
    derive_scalar_program_from_cst_with_layout(parse.canonical_cst(), target_layout)
}

pub fn derive_scalar_program_from_cst(canonical: &CanonicalCstRoot) -> ScalarValidation {
    derive_scalar_program_from_cst_with_layout(canonical, ScalarTargetLayout::WASM32)
}

pub fn derive_scalar_declarations_from_cst(
    canonical: &CanonicalCstRoot,
) -> ScalarSourceDeclarations {
    derive_scalar_declarations(
        canonical,
        false,
        false,
        false,
        None,
        #[cfg(any(test, feature = "internal-checker"))]
        None,
        #[cfg(feature = "internal-checker")]
        false,
    )
}

/// Retains proof declarations solely for the canonical Build static typing pass.
#[doc(hidden)]
pub fn derive_scalar_build_declarations_from_cst(canonical: &CanonicalCstRoot) -> ScalarSourceDeclarations {
    derive_scalar_declarations(canonical, false, false, true, None,
        #[cfg(any(test, feature = "internal-checker"))] None,
        #[cfg(feature = "internal-checker")] false)
}

#[cfg(feature = "internal-checker")]
#[doc(hidden)]
pub fn derive_scalar_check_declarations_from_cst(canonical: &CanonicalCstRoot) -> ScalarSourceDeclarations {
    // Keep typed contextual formals pending for the original Check-owned
    // call graph even when the source has no proof declaration. Standalone
    // Build preparation retains its separate policy.
    derive_scalar_declarations(canonical, true, false, false, None, None, true)
}

fn derive_scalar_declarations(
    canonical: &CanonicalCstRoot,
    dormant_context: bool,
    contextual_proof_runtime: bool,
    retain_build_proofs: bool,
    deferred_contextual_boundary: Option<&mut Option<Diagnostic>>,
    #[cfg(any(test, feature = "internal-checker"))] mut proofs: Option<&mut Vec<CstNode>>,
    #[cfg(feature = "internal-checker")] check_typed_runtime_matches: bool,
) -> ScalarSourceDeclarations {
    let mut items = Vec::new();
    let mut build_proofs = Vec::new();
    let source_root = canonical
        .root
        .children()
        .find(|node| node.kind() == SyntaxKind::Root)
        .expect("source root");
    let has_named_proofs = source_root.children().any(|node| node.kind() == SyntaxKind::ProofDecl);
    let pruned = has_named_proofs.then(|| runtime_module_roots(&source_root));
    let runtime_roots = pruned.as_deref().unwrap_or_else(|| std::slice::from_ref(&source_root));
    #[cfg(any(test, feature = "internal-checker"))]
    let include_proof_diagnostics = proofs.is_some() && !contextual_proof_runtime;
    #[cfg(not(any(test, feature = "internal-checker")))]
    let include_proof_diagnostics = false;
    let diagnostic_roots = if has_named_proofs && !include_proof_diagnostics {
        runtime_roots
    } else {
        std::slice::from_ref(&canonical.root)
    };
    let mut struct_prefix = Vec::new();
    let mut struct_descendants = Vec::new();
    let mut enum_prefix = Vec::new();
    let mut enum_descendants = Vec::new();
    let mut contextual = false;
    #[cfg(feature = "internal-checker")]
    let mut pending_runtime_matches: Vec<CstNode> = Vec::new();
    let (mut diagnostics, invalid_projection) = collect_scalar_diagnostics(canonical, diagnostic_roots, |node| {
        match node.kind() {
            SyntaxKind::StructDecl | SyntaxKind::BitFieldDecl | SyntaxKind::EnumDecl => {
                let Some(parent) = node.parent() else { return };
                let is_root = parent == source_root;
                if !is_root && !parent.ancestors().any(|ancestor| ancestor == source_root) {
                    return;
                }
                let slot = match (node.kind(), is_root) {
                    (SyntaxKind::EnumDecl, true) => &mut enum_prefix,
                    (SyntaxKind::EnumDecl, false) => &mut enum_descendants,
                    (_, true) => &mut struct_prefix,
                    (_, false) => &mut struct_descendants,
                };
                slot.push(node);
            }
            SyntaxKind::ContextualPlace => contextual = true,
            #[cfg(feature = "internal-checker")]
            SyntaxKind::MatchExpr if check_typed_runtime_matches => pending_runtime_matches.push(node),
            _ => {}
        }
    });
    #[cfg(any(test, feature = "internal-checker"))]
    let include_proof_projections = retain_build_proofs || proofs.is_some();
    #[cfg(not(any(test, feature = "internal-checker")))]
    let include_proof_projections = retain_build_proofs;
    let proof_diagnostic_start = diagnostics.len();
    if has_named_proofs && include_proof_projections && !include_proof_diagnostics {
        diagnostics.extend(source_root.children()
            .filter(|node| node.kind() == SyntaxKind::ProofDecl)
            .flat_map(|node| node.descendants())
            .filter_map(|node| invalid_projection_diagnostic(&canonical.source, &node)));
    }
    let invalid_proof_projection = diagnostics.len() != proof_diagnostic_start;
    let structs = struct_prefix.into_iter().chain(struct_descendants).enumerate()
        .map(|(index, node)| {
            let id = ScalarStructId { source: canonical.source.clone(), index };
            if node.kind() == SyntaxKind::BitFieldDecl {
                derive_bit_field(node, id, &mut diagnostics)
            } else {
                derive_struct(node, id)
            }
        })
        .collect();
    let enums: Vec<_> = enum_prefix.into_iter().chain(enum_descendants).enumerate()
        .map(|(index, node)| derive_enum(node, ScalarEnumId { source: canonical.source.clone(), index }))
        .collect();
    let runtime_enum_matches = Vec::new();
    if invalid_projection || invalid_proof_projection {
        return ScalarSourceDeclarations {
            source: canonical.source.clone(),
            items,
            structs: Vec::new(),
            enums: Vec::new(),
            diagnostics,
            contextual_places: contextual::ContextualPlaces::default(),
            build_proofs,
            runtime_enum_matches,
        };
    }
    let mut contextual_places = if contextual {
        contextual::prepare(canonical, diagnostic_roots, &mut diagnostics,
            dormant_context && (!has_named_proofs || contextual_proof_runtime), contextual_proof_runtime)
    } else {
        contextual::ContextualPlaces::default()
    };
    if contextual && has_named_proofs && include_proof_diagnostics {
        let boundary = contextual::reported_error(
            SourceSpan::new(canonical.source.clone(), wosy_syntax::byte_span(&source_root)),
            "contextual storage with named proofs is not supported by this checker boundary",
        );
        if let Some(deferred) = deferred_contextual_boundary {
            *deferred = Some(boundary);
        } else {
            diagnostics.push(boundary);
        }
    }
    #[cfg(feature = "internal-checker")]
    if diagnostics.is_empty() {
        let mut work = 0;
        for node in pending_runtime_matches {
            // Native match is always typed normally. A receipt strengthens only
            // an exact scalar symbolic transfer, not the grammar or Build.
            let Ok(mut plan) = runtime_enum_match::prepare(&canonical.source, &enums, &node, &mut work) else {
                continue;
            };
            if plan.is_initializer() && plan.prepare_check_transfer(&mut work).is_some() {
                contextual_places.runtime_matches.insert(plan.span, runtime_enum_match::Occurrence(std::sync::Arc::new(plan)));
            }
        }
    }
    let function_from_source = |node: &CstNode, places: &contextual::ContextualPlaces| derive_function(node, places);
    let derive_items = !contextual || diagnostics.is_empty();
    let mut generic_function = false;
    for node in source_root.children().filter(|_| derive_items) {
        match node.kind() {
            SyntaxKind::ProofDecl => {
                if retain_build_proofs { build_proofs.push(node.clone()); }
                #[cfg(any(test, feature = "internal-checker"))]
                if let Some(proofs) = proofs.as_deref_mut() {
                    proofs.push(node);
                }
                generic_function = false;
                continue;
            }
            SyntaxKind::NamespaceDecl => items.push(ScalarItem::Namespace(derive_namespace(&node))),
            SyntaxKind::ExternDecl => items.push(ScalarItem::Extern(derive_extern(&node))),
            SyntaxKind::BindingDecl => items.push(ScalarItem::Binding(derive_binding(&node, &contextual_places))),
            SyntaxKind::FunctionDecl if !generic_function => {
                items.push(ScalarItem::Function(function_from_source(&node, &contextual_places)))
            }
            SyntaxKind::OverloadDecl => items.push(ScalarItem::Function(derive_overload(&node, &contextual_places))),
            SyntaxKind::GenericFunctionDecl => {
                items.push(ScalarItem::Function(derive_generic_function(&node, &contextual_places)));
                generic_function = true;
            }
            SyntaxKind::Item => {
                let item_children = node.children().collect::<Vec<_>>();
                let has_generic_function = item_children
                    .iter()
                    .any(|item| item.kind() == SyntaxKind::GenericFunctionDecl);
                for item in item_children {
                    match item.kind() {
                        SyntaxKind::NamespaceDecl => {
                            items.push(ScalarItem::Namespace(derive_namespace(&item)))
                        }
                        SyntaxKind::ExternDecl => {
                            items.push(ScalarItem::Extern(derive_extern(&item)))
                        }
                        SyntaxKind::BindingDecl => {
                            items.push(ScalarItem::Binding(derive_binding(&item, &contextual_places)))
                        }
                        SyntaxKind::FunctionDecl if !has_generic_function => {
                            items.push(ScalarItem::Function(function_from_source(&item, &contextual_places)))
                        }
                        SyntaxKind::OverloadDecl => {
                            items.push(ScalarItem::Function(derive_overload(&item, &contextual_places)))
                        }
                        SyntaxKind::GenericFunctionDecl => {
                            items.push(ScalarItem::Function(derive_generic_function(&item, &contextual_places)))
                        }
                        SyntaxKind::TopLevelItem => {
                            items.push(ScalarItem::Executable(derive_executable_item(&item, &contextual_places)))
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        if node.kind() != SyntaxKind::GenericFunctionDecl {
            generic_function = false;
        }
    }
    ScalarSourceDeclarations {
        source: canonical.source.clone(),
        items,
        structs,
        enums,
        diagnostics,
        contextual_places,
        build_proofs,
        runtime_enum_matches: Vec::new(),
    }
}

#[cfg(test)]
fn typecheck_scalar_program(
    declarations: ScalarSourceDeclarations,
    target_layout: ScalarTargetLayout,
) -> ScalarValidation {
    typecheck_scalar_program_with_occurrences(declarations, target_layout).0
}

fn typecheck_scalar_program_with_occurrences(
    declarations: ScalarSourceDeclarations,
    target_layout: ScalarTargetLayout,
) -> (ScalarValidation, PreparationOccurrenceTyping) {
    let ScalarSourceDeclarations {
        source,
        items,
        structs,
        enums,
        mut diagnostics,
        ..
    } = declarations;
    let mut program = ScalarProgram {
        source,
        items,
        structs,
        enums,
        target_layout,
        layouts: ScalarTargetLayouts::new(target_layout),
        resolved_assignment_outputs: ScalarAssignmentTyping::default(),
    };
    resolve_program_types(&mut program, &mut diagnostics);
    let overloads = ScalarOverloadEnvironment::single(&program.source, &program.items);
    let typing = overloads.typing(0);
    let owners = ScalarAssignmentOwners::new(&program.items);
    resolve_program_places(&mut program, &typing, &owners);
    let mut inference = ScalarInferenceBuilder::for_validation(&owners);
    let mut validation_diagnostics = validate(&program, &typing, &mut inference);
    let mut diagnostics = diagnostics;
    diagnostics.append(&mut validation_diagnostics);
    let occurrence_typing = if diagnostics.is_empty() {
        record_overload_selections(&mut program, &overloads);
        let (callable_outputs, occurrences) = inference.finish();
        program.resolved_assignment_outputs = callable_outputs;
        occurrences
    } else {
        drop(inference);
        PreparationOccurrenceTyping::default()
    };
    drop(overloads);
    drop(owners);
    (
        ScalarValidation {
            program,
            diagnostics,
        },
        occurrence_typing,
    )
}

pub fn derive_scalar_program_from_cst_with_layout(
    canonical: &CanonicalCstRoot,
    target_layout: ScalarTargetLayout,
) -> ScalarValidation {
    let declarations = derive_scalar_declarations_from_cst(canonical);
    match static_calls::PreparedProgram::new(declarations, target_layout) {
        Ok(prepared) => prepared.finish(),
        Err(validation) => validation,
    }
}

mod contextual;
pub(crate) mod anonymous_callable;
mod declarations;
mod proof_typing;
mod proof_match;
mod analysis_directive;
pub(crate) mod runtime_enum_match;
mod analysis_budget;
use declarations::ScalarDeclarationEnvironment;
mod inference;
use inference::{PreparationOccurrenceTyping, ScalarAssignmentOwners, ScalarInferenceBuilder};
pub use inference::{ResolvedAssignmentOutputId, ScalarAssignmentTyping};
mod overload;
use overload::{
    record_overload_selections, record_project_overload_selections, ScalarOverloadEnvironment,
    ScalarOverloadHeader, ScalarTypingView,
};
pub(crate) mod layout;
pub(crate) mod wasm_root_exports;
pub use layout::ScalarTargetLayouts;
use layout::{resolve_program_struct_layouts, resolve_project_struct_layouts};
mod resolution;
pub(crate) use resolution::substitute_passive_array_allocation_types;
use resolution::{
    enum_member_in_module, module_nominal_types, resolve_module_item_places, resolve_module_types_in_project,
    resolve_program_places, resolve_program_types,
};
mod typecheck;
use typecheck::{
    block_item_type_in_module, block_type_in_module, block_type_in_module_expected,
    check_final_output_prefix, declare_module_name, expect_module_type, expression_span,
    expression_type_in_module_expected, is_integer_type, is_module_private_name, module_diagnostic,
    operator, unused_binding_spans, validate, validate_extern, validate_identifier_style,
    validate_module_generic_type, validate_module_type, validate_output_receivers_in_module,
    validate_tail_conditional_return, validate_unit_if_positions_in_module, TailConditionalTyping,
};
use typecheck::{split_module_typing, ScalarModuleTyping, ScalarProgramTyping};
pub fn derive_scalar_diagnostics_from_cst(canonical: &CanonicalCstRoot) -> Vec<super::Diagnostic> {
    let pruned = canonical.root.children()
        .find(|node| node.kind() == SyntaxKind::Root)
        .filter(|module| module.children().any(|node| node.kind() == SyntaxKind::ProofDecl))
        .map(|module| runtime_module_roots(&module));
    let roots = pruned.as_deref().unwrap_or_else(|| std::slice::from_ref(&canonical.root));
    let mut runtime = Vec::new();
    let (mut diagnostics, _) = collect_scalar_diagnostics(canonical, roots, |node| {
        if matches!(node.kind(), SyntaxKind::MatchExpr) {
            runtime.push(runtime_enum_match::diagnostic(&canonical.source, wosy_syntax::byte_span(&node),
                "runtime enum match is not yet eligible for lowering"));
        }
    });
    diagnostics.append(&mut runtime);
    diagnostics
}

fn runtime_module_roots(module: &CstNode) -> Vec<CstNode> {
    module.children().filter(|node| node.kind() != SyntaxKind::ProofDecl).collect()
}

fn collect_scalar_diagnostics(
    canonical: &CanonicalCstRoot,
    roots: &[CstNode],
    mut record_declaration: impl FnMut(CstNode),
) -> (Vec<Diagnostic>, bool) {
    let [mut strings, mut chars, mut integers, mut floats, mut lengths, mut projections] =
        [const { Vec::new() }; 6];
    for element in roots.iter().flat_map(CstNode::descendants_with_tokens) {
        match element {
            NodeOrToken::Token(token) => {
                let (diagnostics, code, message, span) = match token.kind() {
                    SyntaxKind::String => {
                        let Err((start, length)) = decode_string(token.text()) else {
                            continue;
                        };
                        (
                            &mut strings,
                            "B0003",
                            "invalid string literal",
                            string_error_span(&token, start, length),
                        )
                    }
                    SyntaxKind::Char => {
                        let Err((start, length)) = decode_char(token.text()) else {
                            continue;
                        };
                        (
                            &mut chars,
                            "B0003",
                            "invalid character literal",
                            string_error_span(&token, start, length),
                        )
                    }
                    SyntaxKind::Integer if parse_integer(token.text()).is_none() => (
                        &mut integers,
                        "B0010",
                        "invalid integer literal",
                        token_span(&token),
                    ),
                    SyntaxKind::Float if parse_float(token.text()).is_none() => (
                        &mut floats,
                        "B0010",
                        "invalid finite floating-point literal",
                        token_span(&token),
                    ),
                    _ => continue,
                };
                diagnostics.push(super::Diagnostic {
                    code: code.to_owned(),
                    severity: super::DiagnosticSeverity::Error,
                    message: message.to_owned(),
                    labels: vec![super::DiagnosticLabel {
                        kind: super::DiagnosticLabelKind::Primary,
                        span: SourceSpan::new(canonical.source.clone(), span),
                        message: message.to_owned(),
                    }],
                    notes: Vec::new(),
                });
            }
            NodeOrToken::Node(node) if node.kind() == SyntaxKind::FixedArrayLength => {
                lengths.extend(fixed_array_length_diagnostic(&canonical.source, &node));
            }
            NodeOrToken::Node(node) if node.kind() == SyntaxKind::InvalidTemporaryPlace => {
                let message = "a field of a temporary is not an assignable or borrowable place";
                projections.push(Diagnostic {
                    code: "B0003".to_owned(),
                    severity: DiagnosticSeverity::Error,
                    message: message.to_owned(),
                    labels: vec![DiagnosticLabel {
                        kind: DiagnosticLabelKind::Primary,
                        span: SourceSpan::new(canonical.source.clone(), wosy_syntax::byte_span(&node)),
                        message: message.to_owned(),
                    }],
                    notes: Vec::new(),
                });
            }
            NodeOrToken::Node(node)
                if matches!(node.kind(), SyntaxKind::StructDecl | SyntaxKind::BitFieldDecl | SyntaxKind::EnumDecl | SyntaxKind::ContextualPlace | SyntaxKind::MatchExpr) =>
                record_declaration(node),
            NodeOrToken::Node(node) => projections.extend(invalid_projection_diagnostic(&canonical.source, &node)),
        }
    }
    strings.append(&mut chars);
    strings.append(&mut integers);
    strings.append(&mut floats);
    strings.append(&mut lengths);
    let invalid_projection = !projections.is_empty();
    strings.append(&mut projections);
    (strings, invalid_projection)
}

fn infer_module_storage_headers(
    project: &mut ScalarProject,
    declarations: &ScalarDeclarationEnvironment,
    overloads: &ScalarOverloadEnvironment,
    owners: &[ScalarAssignmentOwners],
) -> Vec<InferredModuleStorage> {
    let mut result: Vec<_> = (0..project.modules.len()).map(|_| InferredModuleStorage::new()).collect();
    if !project.modules.iter().any(|m| m.items.iter().any(|item|
        matches!(item, ScalarItem::Executable(ScalarBlockItem::Assignment(_)))))
    {
        return result;
    }
    let ordinals: HashMap<_, _> = project.modules.iter()
        .enumerate().map(|(ordinal, module)| (module.source.clone(), ordinal)).collect();
    let ordered: Vec<_> = project.initialization_order.iter()
        .filter_map(|source| ordinals.get(source).copied()).collect();
    for ordinal in ordered {
        if !project.modules[ordinal].items.iter().any(|item|
            matches!(item, ScalarItem::Executable(ScalarBlockItem::Assignment(_))))
        {
            continue;
        }
        let mut scope = declaration_scope_for_inferred_storage(&project.modules[ordinal].items);
        let (modules, mut items) = split_module_typing(&mut project.modules);
        let module = &modules[ordinal];
        let overload = overloads.typing(ordinal);
        let names = module_nominal_types(module);
        for item in items[ordinal].iter_mut() {
            let ScalarItem::Executable(ScalarBlockItem::Assignment(assignment)) = item else { continue; };
            let incoming: Vec<_> = assignment.targets.iter().filter_map(|target| {
                match &target.place {
                    ScalarPlace::Name { name, span } if target.receiver.is_none() && !scope.contains_key(name) =>
                        Some((name.clone(), *span)),
                    _ => None,
                }
            }).collect();
            if incoming.is_empty() { continue; }
            resolve_module_item_places(item, module, &modules, &names, &scope,
                declarations, ordinal, &overload, &owners[ordinal]);
            let ScalarItem::Executable(ScalarBlockItem::Assignment(assignment)) = item else { unreachable!() };
            let visible: BTreeSet<_> = scope.keys().cloned().collect();
            let folded: BTreeMap<_, _> = scope.keys()
                .map(|name| (name.to_ascii_lowercase(), (name.clone(), ByteSpan::new(0, 0))))
                .collect();
            let mut inference = ScalarInferenceBuilder::new(&owners[ordinal]);
            let _ = typecheck::assignment_type_in_module(assignment, &mut scope,
                &visible, &folded, module, &modules, &mut Vec::new(), false,
                &overload, &mut inference, false);
            for (name, span) in incoming {
                if let Some(ty) = scope.get(&name).filter(|ty| !matches!(ty, ScalarType::Error)) {
                    result[ordinal].insert(name, (span, ty.clone()));
                }
            }
        }
        // Expose only already typed dependency modules to the next initializer.
        project.modules[ordinal].inferred_storage = result[ordinal].clone();
    }
    result
}

fn declaration_scope_for_inferred_storage(items: &[ScalarItem]) -> BTreeMap<String, ScalarType> {
    let mut scope = BTreeMap::new();
    for item in items {
        match item {
            ScalarItem::Binding(binding) => {
                for receiver in &binding.receivers {
                    scope.insert(receiver.name.clone(), receiver.ty.clone());
                }
            }
            ScalarItem::Function(function) => { scope.insert(function.name.clone(), function.signature.clone()); }
            ScalarItem::Namespace(namespace) => { scope.insert(namespace.binding.clone(), ScalarType::Unit); }
            ScalarItem::Extern(group) => { scope.insert(group.binding.clone(), ScalarType::Unit); }
            ScalarItem::Executable(_) => {}
        }
    }
    scope
}

fn invalid_projection_diagnostic(source: &SourceIdentity, node: &CstNode) -> Option<Diagnostic> {
    let message = match node.kind() {
        SyntaxKind::InvalidTemporaryPlace => "a field of a temporary is not an assignable or borrowable place",
        _ => return None,
    };
    Some(Diagnostic {
        code: "B0003".to_owned(),
        severity: DiagnosticSeverity::Error,
        message: message.to_owned(),
        labels: vec![DiagnosticLabel {
            kind: DiagnosticLabelKind::Primary,
            span: SourceSpan::new(source.clone(), wosy_syntax::byte_span(node)),
            message: message.to_owned(),
        }],
        notes: Vec::new(),
    })
}

#[cfg(test)]
fn typecheck_scalar_project(project: ScalarProject) -> ScalarProjectValidation {
    typecheck_scalar_project_with_occurrences(project).0
}

fn typecheck_scalar_project_with_occurrences(
    project: ScalarProject,
) -> (ScalarProjectValidation, Vec<PreparationOccurrenceTyping>) {
    typecheck_scalar_project_in_mode(
        project,
        #[cfg(any(test, feature = "internal-checker"))]
        false,
    )
}

fn typecheck_scalar_project_with_occurrences_for(
    project: ScalarProject, isolated_anonymous_arm: Option<ByteSpan>,
) -> (ScalarProjectValidation, Vec<PreparationOccurrenceTyping>) {
    typecheck_scalar_project_impl(project, PreparedContextualFormals::default(), &HashMap::new(), isolated_anonymous_arm,
        #[cfg(any(test, feature = "internal-checker"))] false,
    )
}

fn typecheck_scalar_project_in_mode(
    project: ScalarProject,
    #[cfg(any(test, feature = "internal-checker"))] checker_directives: bool,
) -> (ScalarProjectValidation, Vec<PreparationOccurrenceTyping>) {
    typecheck_scalar_project_with_formals(project, PreparedContextualFormals::default(),
        #[cfg(any(test, feature = "internal-checker"))]
        checker_directives,
    )
}

fn typecheck_scalar_project_with_formals(
    project: ScalarProject, contextual_formals: PreparedContextualFormals,
    #[cfg(any(test, feature = "internal-checker"))] checker_directives: bool,
) -> (ScalarProjectValidation, Vec<PreparationOccurrenceTyping>) {
    typecheck_scalar_project_with_build_proofs(project, contextual_formals, &HashMap::new(),
        #[cfg(any(test, feature = "internal-checker"))] checker_directives)
}

fn typecheck_scalar_project_with_build_proofs(
    project: ScalarProject, contextual_formals: PreparedContextualFormals,
    build_proofs: &HashMap<SourceIdentity, Vec<CstNode>>,
    #[cfg(any(test, feature = "internal-checker"))] checker_directives: bool,
) -> (ScalarProjectValidation, Vec<PreparationOccurrenceTyping>) {
    typecheck_scalar_project_impl(project, contextual_formals, build_proofs, None,
        #[cfg(any(test, feature = "internal-checker"))] checker_directives)
}

fn typecheck_scalar_project_impl(
    project: ScalarProject, contextual_formals: PreparedContextualFormals,
    build_proofs: &HashMap<SourceIdentity, Vec<CstNode>>, isolated_anonymous_arm: Option<ByteSpan>,
    #[cfg(any(test, feature = "internal-checker"))] checker_directives: bool,
) -> (ScalarProjectValidation, Vec<PreparationOccurrenceTyping>) {
    let mut project = project;
    let mut diagnostics = Vec::new();
    for module in &mut project.modules {
        module.resolved_assignment_outputs = ScalarAssignmentTyping::default();
        module.inferred_storage.clear();
        module.layouts = ScalarTargetLayouts::new(module.target_layout);
    }
    let mut resolution_declarations = declarations::resolve_project_types(&mut project.modules);
    resolution_declarations.set_contextual_formal_types(contextual_formals.types);
    resolve_project_struct_layouts(&mut project, &mut diagnostics);
    let (struct_policies, enum_policies) = compute_copy_policies(
        &project
            .modules
            .iter()
            .flat_map(|module| &module.structs)
            .collect::<Vec<_>>(),
        &project
            .modules
            .iter()
            .flat_map(|module| &module.enums)
            .collect::<Vec<_>>(),
        true,
        &mut diagnostics,
    );
    for (structure, policy) in project
        .modules
        .iter_mut()
        .flat_map(|module| &mut module.structs)
        .zip(struct_policies)
    {
        structure.copy_policy = policy;
    }
    for (enumeration, policy) in project
        .modules
        .iter_mut()
        .flat_map(|module| &mut module.enums)
        .zip(enum_policies)
    {
        enumeration.copy_policy = policy;
    }
    let overloads = ScalarOverloadEnvironment::project(&project.modules);
    let owners = project
        .modules
        .iter()
        .map(|module| ScalarAssignmentOwners::new(&module.items))
        .collect::<Vec<_>>();
    // Infer module storage after the module's namespace dependencies have
    // obtained stable types, without changing the project/module ordinals.
    let root_typings = infer_module_storage_headers(&mut project, &resolution_declarations, &overloads, &owners);
    for (module, storage) in project.modules.iter_mut().zip(root_typings) {
        module.inferred_storage = storage;
    }
    let (modules, mut module_items) = split_module_typing(&mut project.modules);
    let mut proof_runtime_scopes = (!build_proofs.is_empty()).then(Vec::new);
    let proof_declarations = proof_runtime_scopes.as_ref().map(|_| &resolution_declarations);
    let mut inferences = Vec::with_capacity(modules.len());
    for (ordinal, module) in modules.iter().enumerate() {
        let items: &mut [ScalarItem] = module_items[ordinal];
        let overloads = overloads.typing(ordinal);
        let mut inference = ScalarInferenceBuilder::for_validation(&owners[ordinal]);
        #[cfg(any(test, feature = "internal-checker"))]
        inference.enable_checker_directives(checker_directives);
        validate_unit_if_positions_in_module(items, module.source, &mut diagnostics);
        for structure in module.structs {
            if structure.name == "_" {
                validate_identifier_style(&module.source, &structure.name, structure.span, &mut diagnostics);
            }
            for field in &structure.fields {
                if field.name == "_" {
                    validate_identifier_style(&module.source, &field.name, field.name_span, &mut diagnostics);
                }
                validate_module_type(&module.source, &field.ty, field.name_span, &mut diagnostics);
            }
        }
        let mut declarations = BTreeMap::new();
        let mut declaration_names = BTreeSet::new();
        let mut folded_declarations = BTreeMap::new();
        let mut nominal_names = BTreeSet::new();
        for declaration in module.enums {
            validate_identifier_style(module.source, &declaration.name, declaration.name_span, &mut diagnostics);
            if !declare_module_name(module, &declaration.name, declaration.span, &mut nominal_names,
                &mut folded_declarations, &mut diagnostics) {
                continue;
            }
            let mut names = BTreeSet::new();
            let mut folded = BTreeMap::new();
            for variant in &declaration.variants {
                validate_identifier_style(module.source, &variant.name, variant.name_span, &mut diagnostics);
                if !declare_module_name(module, &variant.name, variant.name_span, &mut names,
                    &mut folded, &mut diagnostics) {
                    continue;
                }
                for ty in &variant.payload {
                    validate_module_type(module.source, ty, variant.name_span, &mut diagnostics);
                }
            }
        }
        for item in items.iter() {
            let (name, span, ty) = match item {
                ScalarItem::Namespace(namespace) => {
                    validate_identifier_style(
                        &module.source,
                        &namespace.binding,
                        namespace.binding_span,
                        &mut diagnostics,
                    );
                    (&namespace.binding, namespace.span, None)
                }
                ScalarItem::Extern(extern_decl) => {
                    validate_identifier_style(
                        &module.source,
                        &extern_decl.binding,
                        extern_decl.binding_span,
                        &mut diagnostics,
                    );
                    (&extern_decl.binding, extern_decl.span, None)
                }
                ScalarItem::Binding(binding) => {
                    for receiver in &binding.receivers {
                        validate_identifier_style(
                            &module.source,
                            &receiver.name,
                            receiver.name_span,
                            &mut diagnostics,
                        );
                    }
                    (&binding.name, binding.span, Some(&binding.declared_type))
                }
                ScalarItem::Function(function) if ordinal == 0 && function.name.is_empty()
                    && isolated_anonymous_arm == Some(function.span) => {
                    // The isolated arm has no declaration name or named scope
                    // entry. Its signature and body use the ordinary checker.
                    validate_module_type(&module.source, &function.signature, function.span, &mut diagnostics);
                    continue;
                }
                ScalarItem::Function(function) => {
                    validate_identifier_style(
                        &module.source,
                        &function.name,
                        function.name_span,
                        &mut diagnostics,
                    );
                    (&function.name, function.span, Some(&function.signature))
                }
                ScalarItem::Executable(_) => continue,
            };
            if declare_module_name(
                module,
                name,
                span,
                &mut declaration_names,
                &mut folded_declarations,
                &mut diagnostics,
            ) {
                if let Some(ty) = ty {
                    declarations.insert(name.clone(), ty.clone());
                    if let ScalarItem::Binding(binding) = item {
                        for receiver in &binding.receivers {
                            declarations.insert(receiver.name.clone(), receiver.ty.clone());
                        }
                    }
                    if let ScalarItem::Function(function) = item {
                        if !is_module_private_name(&function.name)
                            && !function.overload_arms.is_empty()
                        {
                            for arm in &function.overload_arms {
                                if arm.generic_parameters.is_empty() {
                                    validate_module_type(
                                        &module.source,
                                        &arm.signature,
                                        arm.span,
                                        &mut diagnostics,
                                    );
                                } else {
                                    validate_module_generic_type(
                                        module,
                                        &arm.signature,
                                        arm.span,
                                        &arm.generic_parameters,
                                        &mut diagnostics,
                                    );
                                }
                            }
                        } else if function.generic_parameters.is_empty() {
                            validate_module_type(&module.source, ty, span, &mut diagnostics);
                        } else {
                            validate_module_generic_type(
                                module,
                                ty,
                                span,
                                &function.generic_parameters,
                                &mut diagnostics,
                            );
                        }
                    } else {
                        validate_module_type(&module.source, ty, span, &mut diagnostics);
                    }
                }
            }
        }
        for item in items.iter() {
            if let ScalarItem::Extern(extern_decl) = item {
                validate_extern(&module.source, extern_decl, &mut diagnostics);
            }
        }
        // Each module has one source-ordered initializer. Names inferred by
        // a statement remain visible to later items in that initializer.
        let mut startup_types = declarations.clone();
        let mut startup_names = declaration_names.clone();
        let mut startup_folded = folded_declarations.clone();
        for (name, (span, ty)) in module.inferred_storage {
            declaration_names.insert(name.clone());
            folded_declarations.insert(name.to_ascii_lowercase(), (name.clone(), *span));
            declarations.insert(name.clone(), ty.clone());
        }
        let nominal_types = module_nominal_types(module);
        let mut proof_inferred_scope = proof_runtime_scopes.as_ref().map(|_| BTreeMap::new());
        for item in items.iter_mut() {
            // An earlier initializer can infer a structure or enum. Resolve
            // this item's places with those canonical types, not the static
            // header alone.
            let place_types = if matches!(item, ScalarItem::Function(_)) {
                &declarations
            } else {
                &startup_types
            };
            resolve_module_item_places(
                item, module, &modules, &nominal_types, place_types,
                &resolution_declarations, ordinal, &overloads, &owners[ordinal],
            );
            inference.set_validation_root(item);
            match item {
                ScalarItem::Namespace(_) | ScalarItem::Extern(_) => {}
                ScalarItem::Binding(binding) => {
                    if binding.is_allocation {
                        TailConditionalTyping::Module { module, modules: &modules }
                            .validate_array_construction(binding, &mut diagnostics);
                        TailConditionalTyping::Module { module, modules: &modules }
                            .validate_named_array_allocator(binding, &startup_types, &mut diagnostics, &mut inference);
                        for receiver in &binding.receivers {
                            let Some(length) = &receiver.allocation_length else {
                                continue;
                            };
                            let actual = expression_type_in_module_expected(
                                length,
                                Some(&ScalarType::U64),
                                &startup_types,
                                &BTreeSet::new(),
                                &BTreeMap::new(),
                                module,
                                &modules,
                                &mut diagnostics,
                                false,
                                &overloads,
                                &mut inference,
                            );
                            expect_module_type(
                                module,
                                &ScalarType::U64,
                                &actual,
                                receiver.span,
                                &mut diagnostics,
                            );
                        }
                        continue;
                    }
                    let actual = TailConditionalTyping::Module { module, modules: &modules }
                        .binding_primary_type(binding, &startup_types, &BTreeSet::new(), &BTreeMap::new(),
                            &mut diagnostics, false, &overloads, &mut inference);
                    validate_output_receivers_in_module(
                        &binding.value,
                        &binding.receivers,
                        binding.span,
                        &startup_types,
                        module,
                        &modules,
                        &mut diagnostics,
                        &inference,
                        &overloads,
                    );
                    expect_module_type(
                        module,
                        &binding.declared_type,
                        &actual,
                        binding.span,
                        &mut diagnostics,
                    );
                    TailConditionalTyping::Module {
                        module,
                        modules: &modules,
                    }
                    .validate_secondary_binding_initializers(
                        binding,
                        &startup_types,
                        &BTreeSet::new(),
                        &BTreeMap::new(),
                        &mut diagnostics,
                        false,
                        &overloads,
                        &mut inference,
                    );
                }
                ScalarItem::Function(function) => {
                    let typing = TailConditionalTyping::Module {
                        module,
                        modules: &modules,
                    };
                    let is_overload = !function.overload_arms.is_empty();
                    let bodies = if is_overload {
                        function.overload_arms.as_slice()
                    } else {
                        std::slice::from_ref(function)
                    };
                    for function in bodies {
                        inference.set_private_mutable_projection_body(function);
                        let ScalarType::Callable {
                            outputs,
                            parameters,
                        } = &function.signature
                        else {
                            continue;
                        };
                        if function.parameters.len() != parameters.len() {
                            diagnostics.push(module_diagnostic(
                                module,
                                "B0004",
                                "function parameter arity does not match its type",
                                function.span,
                            ));
                        }
                        let mut scope = declarations.clone();
                        let mut visible_names = declaration_names.clone();
                        let mut folded_names = folded_declarations.clone();
                        typing.declare_parameters(
                            function,
                            parameters,
                            &mut scope,
                            &mut visible_names,
                            &mut folded_names,
                            &mut diagnostics,
                        );
                        if let Some(plan) = &function.runtime_enum_match {
                            if !plan.authenticates(module.source, function) {
                                diagnostics.push(module_diagnostic(module, "B0003",
                                    "runtime match does not authenticate its typed callable", function.span));
                            }
                            continue;
                        }
                        if outputs.outputs.len() > 1
                            && !function.body.final_output_values.is_empty()
                        {
                            let tail = function.body.tail_conditional();
                            let unsafe_context = (tail.is_some() || function.body.tail_match().is_some() || function.body.tail_assignment().is_some())
                                && function.body.unsafe_context;
                            check_final_output_prefix(
                                &function.body,
                                &mut scope,
                                &mut visible_names,
                                &mut folded_names,
                                typing,
                                &mut diagnostics,
                                unsafe_context,
                                &overloads,
                                &mut inference,
                            );
                            if let Some(tail) = tail {
                                validate_tail_conditional_return(
                                    tail,
                                    &outputs.outputs,
                                    &scope,
                                    &visible_names,
                                    &folded_names,
                                    typing,
                                    &mut diagnostics,
                                    unsafe_context,
                                    &overloads,
                                    &mut inference,
                                );
                            } else if let Some(expression) = function.body.tail_assignment() {
                                typecheck::tail_assignment_types(expression, &outputs.outputs, &scope,
                                    &visible_names, &folded_names, typing, &mut diagnostics,
                                    function.body.unsafe_context, &overloads, &mut inference);
                            } else if let Some(expression) = function.body.tail_match() {
                                typecheck::tail_match_types(expression, &outputs.outputs, &scope,
                                    &visible_names, &folded_names, typing, &mut diagnostics,
                                    unsafe_context, &overloads, &mut inference);
                            } else if function.body.final_output_values.len() == 1
                                && matches!(
                                    function
                                        .body
                                        .final_expressions()
                                        .next()
                                        .expect("final output")
                                        .0,
                                    ScalarExpression::Call { .. }
                                )
                            {
                                let (expression, value) = function
                                    .body
                                    .final_expressions()
                                    .next()
                                    .expect("final output");
                                typing.validate_sole_final_call(
                                    expression,
                                    value.span,
                                    outputs,
                                    &scope,
                                    &visible_names,
                                    &folded_names,
                                    &mut diagnostics,
                                    &overloads,
                                    &mut inference,
                                );
                            } else {
                                if (is_overload || function.body.final_output_values.len() > 1)
                                    && function.body.final_output_values.len()
                                        != outputs.outputs.len()
                                {
                                    diagnostics.push(module_diagnostic(
                                    module,
                                    "B0004",
                                    "function output arity does not match its final output list",
                                    function.body.span,
                                ));
                                }
                                for ((expression, value), output) in
                                    function.body.final_expressions().zip(&outputs.outputs)
                                {
                                    let actual = expression_type_in_module_expected(
                                        expression,
                                        Some(&output.ty),
                                        &scope,
                                        &visible_names,
                                        &folded_names,
                                        module,
                                        &modules,
                                        &mut diagnostics,
                                        false,
                                        &overloads,
                                        &mut inference,
                                    );
                                    expect_module_type(
                                        module,
                                        &output.ty,
                                        &actual,
                                        value.span,
                                        &mut diagnostics,
                                    );
                                }
                            }
                        } else if let Some(output) = outputs.outputs.first() {
                            let actual = block_type_in_module_expected(
                                &function.body,
                                Some(&output.ty),
                                &scope,
                                &visible_names,
                                &folded_names,
                                module,
                                &modules,
                                &mut diagnostics,
                                false,
                                &overloads,
                                &mut inference,
                            );
                            expect_module_type(
                                module,
                                &output.ty,
                                &actual,
                                function.body.span,
                                &mut diagnostics,
                            );
                        } else {
                            let actual = block_type_in_module(
                                &function.body,
                                &scope,
                                &visible_names,
                                &folded_names,
                                module,
                                &modules,
                                &mut diagnostics,
                                false,
                                &overloads,
                                &mut inference,
                            );
                            expect_module_type(
                                module,
                                &ScalarType::Unit,
                                &actual,
                                function.body.span,
                                &mut diagnostics,
                            );
                        }
                    }
                }
                ScalarItem::Executable(executable) => {
                    let _ = block_item_type_in_module(
                        executable,
                        &mut startup_types,
                        &mut startup_names,
                        &mut startup_folded,
                        module,
                        &modules,
                        &mut diagnostics,
                        false,
                        &overloads,
                        &mut inference,
                    );
                    // Ordinary inference records actual output types in this
                    // initialization scope; carry only inferred declaration
                    // destinations, never raw assignment spelling as authority.
                    if let (Some(inferred), ScalarBlockItem::Assignment(assignment)) =
                        (&mut proof_inferred_scope, executable)
                    {
                        for target in &assignment.targets {
                            if let ScalarPlace::Name { name, .. } = &target.place {
                                if !declarations.contains_key(name) {
                                    if let Some(actual) = startup_types.get(name) {
                                        inferred.entry(name.clone()).or_insert_with(|| actual.clone());
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        for span in unused_binding_spans(items) {
            diagnostics.push(module_diagnostic(
                module,
                "B0009",
                "local binding or parameter has no required static use",
                span,
            ));
        }
        inferences.push(inference);
        if let (Some(scopes), Some(inferred)) = (&mut proof_runtime_scopes, proof_inferred_scope) {
            declarations.extend(inferred);
            scopes.push(declarations);
        }
    }
    if let (Some(scopes), Some(declarations)) = (proof_runtime_scopes, proof_declarations) {
        if diagnostics.is_empty() {
            proof_typing::validate_build_proofs(build_proofs, &modules, &scopes, &declarations, &overloads, &mut diagnostics);
        }
    }
    drop(module_items);
    drop(modules);
    let occurrence_typing = if diagnostics.is_empty() {
        record_project_overload_selections(&mut project, &overloads);
        let mut erase_contextual = !build_proofs.is_empty();
        let mut occurrence_typing = project
            .modules
            .iter_mut()
            .zip(inferences)
            .map(|(module, inference)| {
                let (callable_outputs, mut occurrences) = inference.finish();
                module.resolved_assignment_outputs = callable_outputs;
                erase_contextual |= !occurrences.runtime_erased_directives.is_empty();
                analysis_directive::erase_runtime(&mut module.items, &mut occurrences);
                occurrences
            })
            .collect::<Vec<_>>();
        if erase_contextual && occurrence_typing.iter().any(|module| module.runtime_contextual_locals) {
            analysis_directive::erase_unused_contextual_state(
                &mut project.modules, &mut occurrence_typing, &owners, &contextual_formals.names,
            );
        }
        occurrence_typing
    } else {
        drop(inferences);
        Vec::new()
    };
    drop(overloads);
    drop(owners);
    (
        ScalarProjectValidation {
            project,
            diagnostics,
        },
        occurrence_typing,
    )
}

#[cfg(any(test, feature = "internal-checker"))]
pub(crate) fn prepare_internal_contextual_runtime(
    canonical: &CanonicalCstRoot, inputs: ScalarPreparationInputs,
) -> Result<PreparedScalarProject, String> {
    contextual::prepare_contextual_transport(canonical, inputs, false, false)
        .map(|(prepared, _)| prepared)
        .map_err(|reason| format!("unsupported contextual runtime transport: {reason:?}"))
}

pub fn prepare_scalar_project(
    declarations: Vec<(ScalarSourceDeclarations, Vec<ScalarNamespaceBinding>)>,
    initialization_order: Vec<SourceIdentity>,
    inputs: ScalarPreparationInputs,
) -> Result<PreparedScalarProject, ScalarProjectPreparationRejection> {
    prepare_scalar_project_with_access_policy(declarations, initialization_order, inputs, None)
}

pub fn prepare_scalar_release_project(
    declarations: Vec<(ScalarSourceDeclarations, Vec<ScalarNamespaceBinding>)>,
    initialization_order: Vec<SourceIdentity>,
    inputs: ScalarPreparationInputs,
) -> Result<PreparedScalarProject, ScalarProjectPreparationRejection> {
    let release = wosy_stdlib_source::CheckedAccessComponent::linked();
    prepare_scalar_project_with_access_policy(declarations, initialization_order, inputs, Some(release))
}

/// Prepare ordinary user sources once. A source supplied by the build host
/// may satisfy the checked-access capability; it is not a user import.
pub fn prepare_scalar_project_with_access(
    declarations: Vec<(ScalarSourceDeclarations, Vec<ScalarNamespaceBinding>)>,
    initialization_order: Vec<SourceIdentity>,
    inputs: ScalarPreparationInputs,
    checked_access: Option<wosy_stdlib_source::CheckedAccessComponent>,
) -> Result<PreparedScalarProject, ScalarProjectPreparationRejection> {
    prepare_scalar_project_with_access_policy(declarations, initialization_order, inputs, checked_access)
}

fn prepare_scalar_project_with_access_policy(
    mut declarations: Vec<(ScalarSourceDeclarations, Vec<ScalarNamespaceBinding>)>,
    initialization_order: Vec<SourceIdentity>,
    inputs: ScalarPreparationInputs,
    release: Option<wosy_stdlib_source::CheckedAccessComponent>,
) -> Result<PreparedScalarProject, ScalarProjectPreparationRejection> {
    let build_proofs = declarations.iter_mut().filter_map(|(module, _)| {
        (!module.build_proofs.is_empty()).then(|| (module.source.clone(), std::mem::take(&mut module.build_proofs)))
    }).collect::<HashMap<_, _>>();
    let layout = inputs.target_layout;
    let project = project_from_declarations(declarations, initialization_order, inputs)?;
    let typed = if build_proofs.is_empty() {
        typecheck_scalar_project_with_occurrences(project)
    } else {
        typecheck_scalar_project_with_build_proofs(
            project, PreparedContextualFormals::default(), &build_proofs,
            #[cfg(any(test, feature = "internal-checker"))] false,
        )
    };
    PreparedScalarProject::from_canonical_typing_with_release(typed, release.map(|release| (release, layout)))
}

fn project_from_declarations(
    declarations: Vec<(ScalarSourceDeclarations, Vec<ScalarNamespaceBinding>)>,
    initialization_order: Vec<SourceIdentity>,
    inputs: ScalarPreparationInputs,
) -> Result<ScalarProject, ScalarProjectPreparationRejection> {
    project_from_declarations_with_context_types(declarations, initialization_order, inputs, false)
        .map(|(project, _)| project)
}

#[derive(Default)]
struct PreparedContextualFormals {
    types: HashMap<ReferenceBindingId, ScalarType>,
    // A formal identity belongs to one callable. Conflicting spellings
    // leave only the formal's checked type as observer authority.
    names: HashMap<ReferenceBindingId, Option<String>>,
}

fn project_from_declarations_with_context_types(
    declarations: Vec<(ScalarSourceDeclarations, Vec<ScalarNamespaceBinding>)>,
    initialization_order: Vec<SourceIdentity>, inputs: ScalarPreparationInputs, allow_pending: bool,
) -> Result<(ScalarProject, PreparedContextualFormals), ScalarProjectPreparationRejection> {
    let mut modules = Vec::with_capacity(declarations.len());
    let mut diagnostics = Vec::new();
    let mut pending_formals = Vec::new();
    // The global entry preserves invariant type and its first diagnostic
    // label. Pending formals separately need a provider in their own
    // project/package, independent of which declaration was global first.
    let mut package_providers = (allow_pending && declarations.iter().any(|(source, _)| source.contextual_places.has_pending_formals))
        .then(HashMap::<String, HashMap<String, HashSet<String>>>::new);
    let mut contextual_types = HashMap::<String, (ScalarType, SourceSpan, bool)>::new();
    let mut inherited = Vec::new();
    let mut formal_names = HashMap::<ReferenceBindingId, Option<String>>::new();
    for (declarations, namespace_bindings) in declarations {
        let ScalarSourceDeclarations {
            source,
            items,
            structs,
            enums,
            diagnostics: extraction_diagnostics,
            contextual_places,
            ..
        } = declarations;
        for (formal, name) in contextual_places.dormant_formal_names {
            use std::collections::hash_map::Entry;
            match formal_names.entry(formal) {
                Entry::Vacant(entry) => { entry.insert(Some(name)); }
                Entry::Occupied(mut entry) => {
                    if entry.get().as_ref() != Some(&name) { entry.insert(None); }
                }
            }
        }
        for index in contextual_places.first_declarations {
            let storage = &contextual_places.declarations[index];
            if let Some(providers) = &mut package_providers {
                providers.entry(source.project.clone()).or_default()
                    .entry(source.package.clone()).or_default().insert(storage.name.clone());
            }
            match contextual_types.get_mut(&storage.name) {
                Some((ty, first_span, conflicted)) if *ty != storage.ty => {
                    *conflicted = true;
                    let mut diagnostic = contextual::reported_error(
                        storage.declaration.clone(),
                        "contextual name must have one static type",
                    );
                    diagnostic.labels.push(DiagnosticLabel {
                        kind: DiagnosticLabelKind::Secondary,
                        span: first_span.clone(),
                        message: "first declaration of this contextual name".to_owned(),
                    });
                    diagnostics.push(diagnostic);
                }
                Some(_) => {}
                None => {
                    contextual_types.insert(
                        storage.name.clone(),
                        (storage.ty.clone(), storage.declaration.clone(), false),
                    );
                }
            }
        }
        for name in contextual_places.conflicted_types {
            if let Some((_, _, conflicted)) = contextual_types.get_mut(&name) {
                *conflicted = true;
            }
        }
        let offset = diagnostics.len();
        if contextual_places.has_pending_formals {
            pending_formals.extend(contextual_places.inherited.into_iter().map(|occurrence| {
                (contextual::contextual_formal(&source, occurrence.function), occurrence.span, occurrence.name)
            }));
        } else {
            inherited.extend(contextual_places.inherited.into_iter().map(|occurrence| {
                (offset + occurrence.diagnostic, occurrence.span, occurrence.name)
            }));
        }
        let mut module = ScalarModule::new(source, items, namespace_bindings);
        module.structs = structs;
        module.enums = enums;
        module.target_layout = inputs.target_layout;
        module.layouts = ScalarTargetLayouts::new(inputs.target_layout);
        modules.push(module);
        diagnostics.extend(extraction_diagnostics);
    }
    // Final catalog authority is independent of the declaration's
    // module order and never implies that its storage is active at a call.
    for (index, occurrence_span, name) in inherited {
        let Some((_, declaration, false)) = contextual_types.get(&name) else { continue; };
        let Some(diagnostic) = diagnostics.get_mut(index) else { continue; };
        if diagnostic.labels.first().is_none_or(|label| label.span.range != occurrence_span) {
            continue;
        }
        diagnostic.labels.push(DiagnosticLabel {
            kind: DiagnosticLabelKind::Secondary,
            span: declaration.clone(),
            message: "project contextual type declared here; call binding is not resolved".to_owned(),
        });
    }
    let mut resolved = PreparedContextualFormals { names: formal_names, ..PreparedContextualFormals::default() };
    for (formal, span, name) in pending_formals {
        let ty = if allow_pending {
            contextual_types.get(&name).and_then(|(ty, _, conflict)| {
                let local = package_providers.as_ref()
                    .and_then(|projects| projects.get(&formal.source.project))
                    .and_then(|packages| packages.get(&formal.source.package))
                    .is_some_and(|names| names.contains(&name));
                (!*conflict && is_integer_type(ty) && local).then_some(ty)
            })
        } else { None };
        if let Some(ty) = ty {
            resolved.types.insert(formal, ty.clone());
        } else {
            diagnostics.push(contextual::reported_error(SourceSpan::new(formal.source, span),
                "no unambiguous checked project type for inherited contextual binding"));
        }
    }
    let project = ScalarProject::new(modules, initialization_order);
    if !diagnostics.is_empty() {
        return Err(ScalarProjectPreparationRejection::extraction_or_typing(
            ScalarProjectValidation {
                project,
                diagnostics,
            },
        ));
    }
    Ok((project, resolved))
}

pub fn validate_scalar_project(project: ScalarProject) -> ScalarProjectValidation {
    match PreparedScalarProject::new(project) {
        Ok(prepared) => prepared.finish(),
        Err(rejected) => rejected.finish(),
    }
}

fn derive_namespace(node: &CstNode) -> ScalarNamespace {
    let identifiers: Vec<CstToken> = node
        .children_with_tokens()
        .filter_map(|element| match element {
            NodeOrToken::Token(token) if token.kind() == SyntaxKind::Identifier => Some(token),
            _ => None,
        })
        .collect();
    let path = direct_token(node, SyntaxKind::String).expect("namespace path");
    ScalarNamespace {
        binding: identifiers[0].text().to_owned(),
        package: identifiers[1].text().to_owned(),
        path: path.text().to_owned(),
        binding_span: token_span(&identifiers[0]),
        package_span: token_span(&identifiers[1]),
        path_span: token_span(&path),
        span: wosy_syntax::byte_span(node),
    }
}

fn derive_extern(node: &CstNode) -> ScalarExtern {
    let identifiers: Vec<CstToken> = node
        .children_with_tokens()
        .filter_map(|element| match element {
            NodeOrToken::Token(token) if token.kind() == SyntaxKind::Identifier => Some(token),
            _ => None,
        })
        .collect();
    let module = direct_token(node, SyntaxKind::String).expect("extern module");
    let functions = node
        .children()
        .filter(|child| child.kind() == SyntaxKind::ExternFunction)
        .map(|callable| {
            let signature = callable
                .children()
                .find(|child| child.kind() == SyntaxKind::CallableType)
                .expect("extern signature");
            let name = callable
                .children_with_tokens()
                .filter_map(|element| match element {
                    NodeOrToken::Token(token) if token.kind() == SyntaxKind::Identifier => {
                        Some(token)
                    }
                    _ => None,
                })
                .next()
                .expect("extern symbol");
            ScalarExternFunction {
                name: name.text().to_owned(),
                signature: derive_type(&signature),
                unsafe_marker: callable
                    .children_with_tokens()
                    .any(|element| element.kind() == SyntaxKind::Unsafe),
                name_span: token_span(&name),
                signature_span: wosy_syntax::byte_span(&signature),
                span: wosy_syntax::byte_span(&callable),
            }
        })
        .collect();
    ScalarExtern {
        binding: identifiers[0].text().to_owned(),
        kind: identifiers[1].text().to_owned(),
        actual_module: match decode_string(module.text()) {
            Ok(value) => ScalarExternModule::Valid(value),
            Err((start, length)) => ScalarExternModule::Invalid {
                span: token_span(&module),
                error_span: string_error_span(&module, start, length),
            },
        },
        functions,
        binding_span: token_span(&identifiers[0]),
        module_span: token_span(&module),
        span: wosy_syntax::byte_span(node),
    }
}

fn derive_binding(node: &CstNode, places: &contextual::ContextualPlaces) -> ScalarBinding {
    let receiver_list = direct_nodes(node)
        .into_iter()
        .find(|child| child.kind() == SyntaxKind::ReceiverList)
        .expect("receiver list");
    let receivers = receiver_list
        .children()
        .filter(|child| child.kind() == SyntaxKind::Receiver)
        .map(|receiver| {
            let contextual = receiver.children().find(|child| child.kind() == SyntaxKind::ContextualPlace);
            let name = direct_token(contextual.as_ref().unwrap_or(&receiver), SyntaxKind::Identifier).expect("receiver name");
            let storage = contextual.as_ref().map(|node| {
                places.storage(wosy_syntax::byte_span(node), contextual::ContextualRole::Declare)
                    .expect("prepared contextual declaration")
            });
            let allocation_length = receiver
                .children()
                .find(|child| child.kind() == SyntaxKind::Expression)
                .map(|child| derive_expression_with_places(&child, places));
            let ty = allocation_length.as_ref().map_or_else(
                || {
                    let ty_node = direct_nodes(&receiver)
                        .into_iter()
                        .find(|child| matches!(child.kind(), SyntaxKind::TypeSpec | SyntaxKind::RawPointerType))
                        .expect("receiver type");
                    derive_type(&ty_node)
                },
                |_| {
                    let element = receiver.children()
                        .find(|child| child.kind() == SyntaxKind::TypeSpec)
                        .expect("typed runtime array element");
                    ScalarType::RuntimeArray {
                        element: Box::new(derive_type(&element)),
                        span: wosy_syntax::byte_span(&receiver),
                    }
                },
            );
            ScalarOutputReceiver {
                name: name.text().to_owned(),
                name_span: token_span(&name),
                contextual_storage: storage.map(|slot| slot.binding.clone()),
                ty,
                allocation_length,
                allocator: receiver.children()
                    .find(|node| node.kind() == SyntaxKind::AllocatorQualifier)
                    .and_then(|node| direct_token(&node, SyntaxKind::Identifier))
                    .map(|name| ScalarExpression::Name {
                        name: name.text().to_owned(), span: token_span(&name),
                    }),
                span: wosy_syntax::byte_span(&receiver),
            }
        })
        .collect::<Vec<_>>();
    let declared_type = receivers[0].ty.clone();
    let output_list = direct_nodes(node)
        .into_iter()
        .find(|child| child.kind() == SyntaxKind::OutputList);
    let outputs = output_list.as_ref().map_or_else(Vec::new, |output_list| {
        output_list
            .children()
            .filter(|child| child.kind() == SyntaxKind::Expression)
            .map(|child| derive_expression_with_places(&child, places))
            .collect::<Vec<_>>()
    });
    let is_allocation = outputs.is_empty();
    let output_origin = match outputs.len() {
        1 => ScalarBindingOutputOrigin::SingleExpression,
        _ => ScalarBindingOutputOrigin::IndependentExpressions,
    };
    let mut outputs = outputs.into_iter();
    let value = outputs.next().unwrap_or_else(|| ScalarExpression::Integer {
        value: BigInt::from(0),
        span: wosy_syntax::byte_span(node),
    });
    let secondary_initializers = outputs.collect::<Vec<_>>();
    let name = receivers[0].name.clone();
    let output_values = receivers
        .iter()
        .enumerate()
        .map(|(position, receiver)| ScalarOutputMetadata {
            position,
            ty: receiver.ty.clone(),
            span: if is_allocation {
                receiver.span
            } else if position == 0 || output_origin == ScalarBindingOutputOrigin::SingleExpression {
                span_of(&value)
            } else {
                span_of(&secondary_initializers[position - 1])
            },
        })
        .collect::<Vec<_>>();
    let output_sequence = ScalarOutputSequence {
        outputs: receivers
            .iter()
            .enumerate()
            .map(|(position, receiver)| ScalarOutput {
                ty: receiver.ty.clone(),
                span: output_values[position].span,
            })
            .collect(),
        span: output_list
            .as_ref()
            .map_or_else(|| wosy_syntax::byte_span(node), wosy_syntax::byte_span),
    };
    let fallible_assignment = direct_token(node, SyntaxKind::FallibleAssignmentOperator)
        .as_ref().map(token_span);
    let fallible_allocation_span = direct_token(node, SyntaxKind::FallibleAllocationOperator)
        .as_ref().map(token_span).or_else(|| match receivers.as_slice() {
            [receiver] if receiver.allocator.is_some() => fallible_assignment,
            _ => None,
        });
    ScalarBinding {
        name,
        name_span: receivers[0].name_span,
        declared_type,
        value,
        receivers,
        output_sequence,
        output_values,
        secondary_initializers,
        output_origin,
        is_allocation,
        fallible_assignment,
        fallible_allocation_span,
        span: wosy_syntax::byte_span(node),
    }
}

fn derive_struct(node: CstNode, id: ScalarStructId) -> ScalarStruct {
    let name = direct_token(&node, SyntaxKind::Identifier).expect("struct name");
    let copy_modifier_span =
        direct_token(&node, SyntaxKind::CopyModifier).map(|token| token_span(&token));
    let fields = node
        .children()
        .filter(|child| child.kind() == SyntaxKind::StructField)
        .enumerate()
        .map(|(index, field)| {
            let ty = derive_type(&direct_nodes(&field).into_iter().next().expect("field type"));
            let field_name = direct_token(&field, SyntaxKind::Identifier).expect("field name");
            ScalarStructField {
                id: ScalarStructFieldId {
                    structure: id.clone(),
                    index,
                },
                name: field_name.text().to_owned(),
                name_span: token_span(&field_name),
                ty,
                declaration_index: index,
                packed_bits: None,
            }
        })
        .collect::<Vec<_>>();
    ScalarStruct {
        id,
        name: name.text().to_owned(),
        name_span: token_span(&name),
        fields,
        bit_backing: None,
        copy_policy: CopyPolicy::Move,
        copy_modifier_span,
        span: wosy_syntax::byte_span(&node),
    }
}

fn derive_bit_field(node: CstNode, id: ScalarStructId, diagnostics: &mut Vec<Diagnostic>) -> ScalarStruct {
    let name = direct_token(&node, SyntaxKind::Identifier).expect("bit-field name");
    let backing_node = node.children().find(|child| child.kind() == SyntaxKind::TypeSpec)
        .expect("bit-field backing type syntax");
    let backing = derive_type(&backing_node);
    let report = |diagnostics: &mut Vec<Diagnostic>, span, message: &'static str| {
        diagnostics.push(Diagnostic {
            code: "B0003".into(), severity: DiagnosticSeverity::Error, message: message.into(),
            labels: vec![DiagnosticLabel {
                kind: DiagnosticLabelKind::Primary, span: SourceSpan::new(id.source.clone(), span),
                message: message.into(),
            }],
            notes: Vec::new(),
        });
    };
    let backing_width = match backing {
        ScalarType::U8 | ScalarType::U16 | ScalarType::U32 | ScalarType::U64 | ScalarType::U128 =>
            typecheck::integer_width(&backing).expect("unsigned backing width"),
        _ => {
            report(diagnostics, wosy_syntax::byte_span(&backing_node), "bit-field backing must be an unsigned integer type");
            0
        }
    };
    let mut offset = 0u32;
    let mut fields = Vec::new();
    for slot in node.children().filter(|child| matches!(child.kind(),
        SyntaxKind::BitFieldMember | SyntaxKind::BitFieldPadding))
    {
        let width_node = slot.children().find(|child| child.kind() == SyntaxKind::BitFieldWidth)
            .expect("bit-field width syntax");
        let digits = direct_token(&width_node, SyntaxKind::Integer).expect("bit-field integer");
        let width = parse_integer(digits.text()).and_then(|width| u32::try_from(width).ok()).unwrap_or(u32::MAX);
        if width == 0 || width > backing_width {
            report(diagnostics, token_span(&digits), "bit-field width must be positive and fit its backing storage");
        }
        if slot.kind() == SyntaxKind::BitFieldMember {
            let member_type = slot.children().find(|child| child.kind() == SyntaxKind::TypeSpec)
                .expect("bit-field member type syntax");
            let member_type = derive_type(&member_type);
            let maximum = match member_type {
                ScalarType::Bool => 1,
                _ => typecheck::integer_width(&member_type).unwrap_or(0),
            };
            if maximum == 0 || width > maximum {
                report(diagnostics, token_span(&digits), "bit-field width does not fit its integer or bool type");
            }
            let field_name = direct_token(&slot, SyntaxKind::Identifier).expect("bit-field name");
            let index = fields.len();
            fields.push(ScalarStructField {
                id: ScalarStructFieldId { structure: id.clone(), index },
                name: field_name.text().into(), name_span: token_span(&field_name),
                ty: member_type, declaration_index: index,
                packed_bits: Some(ScalarPackedBits { offset, width }),
            });
        }
        offset = offset.saturating_add(width);
    }
    if let Some(width) = typecheck::integer_width(&backing) {
        if offset != width {
            report(diagnostics, wosy_syntax::byte_span(&node), "bit-field members and padding must fill the backing type");
        }
    }
    ScalarStruct {
        id, name: name.text().into(), name_span: token_span(&name),
        fields, bit_backing: Some(backing), copy_policy: CopyPolicy::Move,
        copy_modifier_span: None, span: wosy_syntax::byte_span(&node),
    }
}

fn derive_enum(node: CstNode, id: ScalarEnumId) -> ScalarEnum {
    let name = direct_token(&node, SyntaxKind::Identifier).expect("enum name");
    let copy_modifier_span =
        direct_token(&node, SyntaxKind::CopyModifier).map(|token| token_span(&token));
    let variants = node
        .children()
        .filter(|child| child.kind() == SyntaxKind::EnumVariant)
        .enumerate()
        .map(|(tag, variant)| {
            let name = direct_token(&variant, SyntaxKind::Identifier).expect("enum variant");
            ScalarEnumVariant {
                name: name.text().to_owned(),
                name_span: token_span(&name),
                tag: u32::try_from(tag).expect("enum variant tag fits u32"),
                payload: variant.children().find(|node| node.kind() == SyntaxKind::EnumPayload)
                    .into_iter().flat_map(|payload| payload.children())
                    .filter(|node| node.kind() == SyntaxKind::TypeSpec)
                    .map(|node| derive_type(&node)).collect(),
            }
        })
        .collect();
    ScalarEnum {
        id,
        name: name.text().to_owned(),
        name_span: token_span(&name),
        variants,
        copy_policy: CopyPolicy::Move,
        copy_modifier_span,
        span: wosy_syntax::byte_span(&node),
    }
}

fn checked_align_offset(offset: u64, alignment: u64) -> Option<u64> {
    offset
        .checked_add(alignment - 1)
        .and_then(|value| value.checked_div(alignment))
        .and_then(|value| value.checked_mul(alignment))
}

fn checked_layout_offset(offset: u64, layout: &ScalarLayout) -> Option<(u64, u64)> {
    let field_offset = checked_align_offset(offset, layout.alignment)?;
    let next_offset = field_offset.checked_add(layout.size)?;
    Some((field_offset, next_offset))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum LayoutError {
    ArraySizeOverflow(ByteSpan),
    AggregateSizeOverflow(ByteSpan),
    InvalidType,
}

pub(crate) fn runtime_array_descriptor_layout(target: ScalarTargetLayout) -> ScalarLayout {
    let alignment = target.pointer_alignment.max(8);
    let extent_offset = (target.pointer_size + 7) & !7;
    let size = (extent_offset + 8 + 3 * target.pointer_size + alignment - 1) & !(alignment - 1);
    ScalarLayout { size, alignment }
}

pub(crate) fn callable_descriptor_layout(target: ScalarTargetLayout) -> ScalarLayout {
    ScalarLayout {
        size: 2 * target.pointer_size,
        alignment: target.pointer_alignment,
    }
}

pub(crate) fn primitive_layout_for_query(
    ty: &ScalarType,
    target_layout: ScalarTargetLayout,
) -> Option<ScalarLayout> {
    layout_for_type(ty, target_layout).ok()
}

fn layout_for_type(
    ty: &ScalarType,
    target_layout: ScalarTargetLayout,
) -> Result<ScalarLayout, LayoutError> {
    Ok(match ty {
        ScalarType::Bool | ScalarType::I8 | ScalarType::U8 => ScalarLayout {
            size: 1,
            alignment: 1,
        },
        ScalarType::I16 | ScalarType::U16 => ScalarLayout {
            size: 2,
            alignment: 2,
        },
        ScalarType::I32 | ScalarType::U32 | ScalarType::Char => ScalarLayout {
            size: 4,
            alignment: 4,
        },
        ScalarType::I64 | ScalarType::U64 => ScalarLayout {
            size: 8,
            alignment: 8,
        },
        ScalarType::I128 | ScalarType::U128 => ScalarLayout {
            size: 16,
            alignment: 16,
        },
        ScalarType::F32 => ScalarLayout {
            size: 4,
            alignment: 4,
        },
        ScalarType::F64 => ScalarLayout {
            size: 8,
            alignment: 8,
        },
        ScalarType::RawPointer(_)
        | ScalarType::CheckedReference { .. }
        | ScalarType::ArtifactId | ScalarType::StorageRegion => ScalarLayout {
            size: target_layout.pointer_size,
            alignment: target_layout.pointer_alignment,
        },
        ScalarType::Callable { .. } => callable_descriptor_layout(target_layout),
        ScalarType::RuntimeArray { .. } => runtime_array_descriptor_layout(target_layout),
        ScalarType::Array {
            element,
            length,
            length_span,
            ..
        } => {
            let element = layout_for_type(element, target_layout)?;
            ScalarLayout {
                size: element
                    .size
                    .checked_mul(*length)
                    .ok_or(LayoutError::ArraySizeOverflow(*length_span))?,
                alignment: element.alignment,
            }
        }
        ScalarType::Error => return Err(LayoutError::InvalidType),
        _ => ScalarLayout {
            size: 0,
            alignment: 1,
        },
    })
}

fn layout_error_source(
    source: &SourceIdentity,
    error: LayoutError,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    let (message, span, label) = match error {
        LayoutError::ArraySizeOverflow(span) => (
            "fixed array layout exceeds u64",
            span,
            "fixed array length overflows its layout",
        ),
        LayoutError::AggregateSizeOverflow(span) => (
            "struct layout exceeds u64",
            span,
            "field overflows its enclosing struct layout",
        ),
        LayoutError::InvalidType => return,
    };
    diagnostics.push(super::Diagnostic {
        code: "B0003".to_owned(),
        severity: super::DiagnosticSeverity::Error,
        message: message.to_owned(),
        labels: vec![super::DiagnosticLabel {
            kind: super::DiagnosticLabelKind::Primary,
            span: SourceSpan::new(source.clone(), span),
            message: label.to_owned(),
        }],
        notes: Vec::new(),
    });
}

/// Ignored formals still need a distinct local storage identity for the
/// reference and LLVM lowering passes. It is never a source-level name.
fn ignored_callable_parameter(name: &str) -> bool {
    name.starts_with("$ignored.")
}

fn derive_callable_parameters(children: &[CstNode]) -> (Vec<String>, Vec<ByteSpan>) {
    children.iter()
        .find(|child| child.kind() == SyntaxKind::Parameters)
        .into_iter()
        .flat_map(|parameters| parameters.children_with_tokens())
        .filter_map(|element| element.into_token())
        .filter_map(|token| {
            let span = token_span(&token);
            let name = match token.kind() {
                SyntaxKind::Identifier => token.text().to_owned(),
                SyntaxKind::IgnoredCallableParameter => format!("$ignored.{}", span.start),
                _ => return None,
            };
            Some((name, span))
        })
        .unzip()
}

fn derive_callable_literal(node: &CstNode) -> ScalarCallableLiteral {
    let children = direct_nodes(node);
    let (parameters, parameter_spans) = derive_callable_parameters(&children);
    let body = children.iter().find(|child| child.kind() == SyntaxKind::Block)
        .map(derive_block).expect("literal callable body");
    ScalarCallableLiteral { parameters, parameter_spans, body, span: wosy_syntax::byte_span(node) }
}

fn derive_function(node: &CstNode, places: &contextual::ContextualPlaces) -> ScalarFunction {
    derive_function_with_runtime_match(node, places, None)
}

fn derive_function_with_runtime_match(node: &CstNode, places: &contextual::ContextualPlaces,
    runtime_enum_match: Option<runtime_enum_match::Plan>,
) -> ScalarFunction {
    let children = direct_nodes(node);
    let signature = derive_type(
        children
            .iter()
            .find(|child| child.kind() == SyntaxKind::CallableType)
            .expect("function signature"),
    );
    let name = direct_token(node, SyntaxKind::Identifier).expect("function name");
    let (parameters, parameter_spans) = derive_callable_parameters(&children);
    let mut body = children
        .iter()
        .find(|child| child.kind() == SyntaxKind::Block)
        .map(|node| derive_block_with_context(node, false, places))
        .or_else(|| runtime_enum_match.as_ref().map(|plan| ScalarBlock {
            span: plan.span, items: Vec::new(), terminated_items: Vec::new(),
            final_output_values: Vec::new(), unsafe_context: false,
        }))
        .expect("function block");
    if let ScalarType::Callable { outputs, .. } = &signature {
        for (value, output) in body.final_output_values.iter_mut().zip(&outputs.outputs) {
            value.ty = output.ty.clone();
        }
    }
    ScalarFunction {
        name: name.text().to_owned(),
        name_span: token_span(&name),
        signature,
        parameters,
        parameter_spans,
        body,
        runtime_enum_match: runtime_enum_match.map(Box::new),
        span: wosy_syntax::byte_span(node),
        generic_parameters: Vec::new(),
        overload_arms: Vec::new(),
        reference_cfg: ScalarReferenceCfg {
            primary_call_points: HashMap::new(),
            indirect_checked_returns: BTreeSet::new(),
            runtime_array_read_sites: HashMap::new(),
            runtime_array_child_sites: Vec::new(),
            runtime_array_exclusive_sites: HashMap::new(),
            runtime_array_field_sites: HashMap::new(),
            checked_retirement: None,
            raw_indexed_array_roots: Default::default(),
            observed_runtime_allocations: None,
            guarded_scalar_allocation: None,
            facts: Vec::new(),
            points: Vec::new(),
            initial_points: Vec::new(),
            allocations: BTreeSet::new(),
            array_receiver_release_candidates: BTreeSet::new(),
            nominal_qualified_owners: BTreeSet::new(),
            kinded_region_plan: None,
            regional_receiving_pairs: Vec::new(),
            regional_borrowed_pairs: Vec::new(),
            regional_return_pairs: Vec::new(),
            regional_borrowed_returns: Vec::new(),
            unwritten_raw_bindings: BTreeSet::new(),
            fallible_array_declarations: Vec::new(),
            fallible_array_guards: Vec::new(),
            specialized_policies: Vec::new(),
        },
    }
}

fn derive_generic_parameters(node: &CstNode) -> Vec<ScalarGenericParameter> {
    direct_token(node, SyntaxKind::Identifier)
        .map(|token| {
            vec![ScalarGenericParameter {
                name: token.text().to_owned(),
                span: token_span(&token),
            }]
        })
        .unwrap_or_default()
}

fn derive_generic_function(node: &CstNode, places: &contextual::ContextualPlaces) -> ScalarFunction {
    let generic = direct_nodes(node)
        .into_iter()
        .find(|child| child.kind() == SyntaxKind::GenericDecl)
        .expect("generic declaration");
    let function = direct_nodes(node)
        .into_iter()
        .find(|child| child.kind() == SyntaxKind::FunctionDecl)
        .expect("generic function declaration");
    let mut function = derive_function(&function, places);
    function.generic_parameters = derive_generic_parameters(&generic);
    function.span = wosy_syntax::byte_span(node);
    function
}

fn derive_overload(node: &CstNode, places: &contextual::ContextualPlaces) -> ScalarFunction {
    let name = direct_token(node, SyntaxKind::Identifier).expect("overload name");
    let arms: Vec<ScalarFunction> = node
        .children()
        .filter(|child| child.kind() == SyntaxKind::OverloadArm)
        .map(|arm| {
            let children = direct_nodes(&arm);
            let signature = derive_type(
                children
                    .iter()
                    .find(|child| child.kind() == SyntaxKind::CallableType)
                    .expect("overload arm signature"),
            );
            let (parameters, parameter_spans) = derive_callable_parameters(&children);
            let mut body = derive_block_with_context(
                children
                    .iter()
                    .find(|child| child.kind() == SyntaxKind::Block)
                    .expect("overload arm block"),
                false, places,
            );
            if let ScalarType::Callable { outputs, .. } = &signature {
                for (value, output) in body.final_output_values.iter_mut().zip(&outputs.outputs) {
                    value.ty = output.ty.clone();
                }
            }
            ScalarFunction {
                name: name.text().to_owned(),
                name_span: token_span(&name),
                signature,
                parameters,
                parameter_spans,
                body,
                span: wosy_syntax::byte_span(&arm),
                runtime_enum_match: None,
                generic_parameters: children
                    .iter()
                    .find(|child| child.kind() == SyntaxKind::GenericDecl)
                    .map_or_else(Vec::new, derive_generic_parameters),
                overload_arms: Vec::new(),
                reference_cfg: ScalarReferenceCfg {
                    primary_call_points: HashMap::new(),
                    indirect_checked_returns: BTreeSet::new(),
                    runtime_array_read_sites: HashMap::new(),
                    runtime_array_child_sites: Vec::new(),
                    runtime_array_exclusive_sites: HashMap::new(),
                    runtime_array_field_sites: HashMap::new(),
                    checked_retirement: None,
                    raw_indexed_array_roots: Default::default(),
                    observed_runtime_allocations: None,
                    guarded_scalar_allocation: None,
                    facts: Vec::new(),
                    points: Vec::new(),
                    initial_points: Vec::new(),
                    allocations: BTreeSet::new(),
                    array_receiver_release_candidates: BTreeSet::new(),
                    nominal_qualified_owners: BTreeSet::new(),
                    kinded_region_plan: None,
                    regional_receiving_pairs: Vec::new(),
                    regional_borrowed_pairs: Vec::new(),
                    regional_return_pairs: Vec::new(),
                    regional_borrowed_returns: Vec::new(),
                    unwritten_raw_bindings: BTreeSet::new(),
                    fallible_array_declarations: Vec::new(),
                    fallible_array_guards: Vec::new(),
                    specialized_policies: Vec::new(),
                },
            }
        })
        .collect();
    let signature = arms.first().expect("overload arm").signature.clone();
    ScalarFunction {
        name: name.text().to_owned(),
        name_span: token_span(&name),
        signature,
        parameters: Vec::new(),
        parameter_spans: Vec::new(),
        body: ScalarBlock {
            items: Vec::new(),
            terminated_items: Vec::new(),
            final_output_values: Vec::new(),
            span: wosy_syntax::byte_span(node),
            unsafe_context: false,
        },
        span: wosy_syntax::byte_span(node),
        runtime_enum_match: None,
        generic_parameters: Vec::new(),
        overload_arms: arms,
        reference_cfg: ScalarReferenceCfg {
            primary_call_points: HashMap::new(),
            indirect_checked_returns: BTreeSet::new(),
            runtime_array_read_sites: HashMap::new(),
            runtime_array_child_sites: Vec::new(),
            runtime_array_exclusive_sites: HashMap::new(),
            runtime_array_field_sites: HashMap::new(),
            checked_retirement: None,
            raw_indexed_array_roots: Default::default(),
            observed_runtime_allocations: None,
            guarded_scalar_allocation: None,
            facts: Vec::new(),
            points: Vec::new(),
            initial_points: Vec::new(),
            allocations: BTreeSet::new(),
            array_receiver_release_candidates: BTreeSet::new(),
            nominal_qualified_owners: BTreeSet::new(),
            kinded_region_plan: None,
            regional_receiving_pairs: Vec::new(),
            regional_borrowed_pairs: Vec::new(),
            regional_return_pairs: Vec::new(),
            regional_borrowed_returns: Vec::new(),
            unwritten_raw_bindings: BTreeSet::new(),
            fallible_array_declarations: Vec::new(),
            fallible_array_guards: Vec::new(),
            specialized_policies: Vec::new(),
        },
    }
}

pub(crate) mod control;
mod occurrence_obligations;
mod reference;
pub(crate) use reference::PreparedCaptureCell;
pub(crate) use reference::{ModuleArrayExtentSource, ModuleArrayReturnSite};
mod static_calls;
#[cfg(any(test, feature = "internal-checker"))]
mod checker_directive;
#[cfg(any(test, feature = "internal-checker"))]
mod checker_flow;
#[cfg(any(test, feature = "internal-checker"))]
mod checker_project;
#[cfg(any(test, feature = "internal-checker"))]
mod symbolic_integer;
#[cfg(feature = "internal-checker")]
pub use checker_directive::{CheckedOutputTargets, ScalarCheckerTextFile};
#[cfg(feature = "internal-checker")]
pub use checker_project::{check_loaded_scalar_module_proof_call, check_loaded_scalar_ordered_proof_contexts, check_loaded_scalar_ordered_local_proof_contexts, prepare_loaded_scalar_ordered_local_proof_contexts, PreparedScalarOrderedCheck, ScalarCheckQueryStore, ScalarCheckQueryWork, PreparedStartupAuthoredCheck, StartupAuthoredContinuation, StartupAuthoredCompletion, MainFlowProofReceipt, ContextualProofDiagnostic, MainFlowProofDiagnostic, MainFlowProofInvocation, ScalarCheckerProofLiteral, SymbolicProofDiagnostic, ScalarCheckerIeeeEntry, ScalarCheckerIeeeValue, ScalarOrderedEntryEvidence, check_loaded_scalar_module_proof_selections, check_loaded_scalar_module_proofs, check_scalar_module_proof, check_scalar_module_proofs, ScalarProofDeclarations, ScalarProofCallOutcome, check_scalar_package, check_scalar_package_with_dormant_sources, check_scalar_package_ordered_with_dormant_sources, ScalarOrderedCheckerOutcome, ScalarOrderedCheckerFailure, ScalarProofModuleInput, ScalarModuleProofOutcome, ScalarCheckerFailure, ScalarCheckerIntegerWitness, ScalarCheckerOperation, ScalarCheckerOutcome, ScalarCheckerScope};
#[cfg(feature = "internal-checker")]
pub(crate) use checker_project::derive_scalar_proof_declarations_from_cst;
#[cfg(feature = "internal-checker")]
pub(crate) use checker_project::{derive_configured_scalar_proof_declarations_from_cst, derive_configured_root_scalar_proof_declarations_from_cst};
pub(crate) use reference::aggregate::{private_runtime_whole_row_signature, private_runtime_copy_return_signature as reference_copy_return_signature, exclusive_runtime_relay_signature, private_runtime_copy_child_store_signature, private_runtime_copy_read_signature, private_runtime_copy_write_signature, private_runtime_read_signature, private_runtime_write_signature, mixed_owned_struct_result, mixed_owner_result_lanes, AggregateReservations, ArrayWriterSide, ClosedAggregates, ClosedBody, ClosedCall, ClosedFreshRecommit, ClosedInitializer, ClosedInitializerInput, ClosedInput, ClosedLiteralArray, ClosedLocalArrayRelease, ClosedReturn, FixedViewBacking, FreshArrayExtent, ReceiptGate, RecommittedArrayExtent, ReplacementArrayExtent, ReturnedArrayAddress};
pub(crate) use static_calls::{BoundLexicalCallable, PreparedProgram};
pub use static_calls::{
    analyze_scalar_build, PreparedScalarProject, ScalarBuildValidation,
    ScalarProjectPreparationRejection,
};
pub(crate) fn fallible_total_unary_bound(ty: &ScalarType, op: &UnaryOperator) -> Option<u64> {
    match (ty, op) {
        (ScalarType::Bool, UnaryOperator::LogicalNot) => Some(1),
        (ScalarType::I32, UnaryOperator::BitwiseNot) => Some(u64::from(u32::MAX)),
        (ScalarType::U64, UnaryOperator::BitwiseNot) => Some(u64::MAX),
        _ => None,
    }
}

pub(crate) fn fallible_composite_expression(expression: &ScalarExpression) -> bool {
    matches!(expression, ScalarExpression::Binary { .. } | ScalarExpression::If { .. }
        | ScalarExpression::Unary { operator: UnaryOperator::LogicalNot | UnaryOperator::BitwiseNot, .. })
}

pub(crate) fn widened_local_literal(binding: &ScalarBinding) -> Option<(&ScalarType, &[ScalarExpression], ByteSpan)> {
    let ScalarType::RuntimeArray { element, .. } = &binding.declared_type else { return None };
    let ScalarExpression::ArrayLiteral { elements, span } = &binding.value else { return None };
    (!binding.is_allocation && binding.fallible_assignment.is_none() && binding.receivers.len() == 1
        && reference::aggregate::ordinary_value(element))
        .then_some((element, elements, *span))
}

pub(crate) fn guarded_runtime_literal(binding: &ScalarBinding) -> Option<(&ScalarType, &[ScalarExpression], ByteSpan)> {
    let ScalarType::RuntimeArray { element, .. } = &binding.declared_type else { return None; };
    let ScalarExpression::ArrayLiteral { elements, span } = &binding.value else { return None; };
    (!binding.is_allocation && binding.fallible_assignment.is_some() && binding.receivers.len() == 1
        && matches!(element.as_ref(), ScalarType::U64 | ScalarType::I32) && !elements.is_empty())
        .then_some((element, elements, *span))
}

fn fixed_copy_owning_signature(parameters: &[ScalarType], outputs: &ScalarOutputSequence) -> bool {
    reference::aggregate::neutral_array_signature(parameters, outputs)
}

pub(crate) fn fixed_copy_to_runtime<'a>(target: &ScalarType, actual: &'a ScalarType) -> Option<(&'a ScalarType, u64)> {
    let ScalarType::RuntimeArray { element: target, .. } = target else { return None };
    let ScalarType::Array { element, length, .. } = actual else { return None };
    (element == target && reference::aggregate::ordinary_value(element)).then_some((element.as_ref(), *length))
}

pub(crate) fn widened_fixed_copy<'a>(binding: &ScalarBinding, actual: &'a ScalarType) -> Option<(&'a ScalarType, u64)> {
    if binding.is_allocation || binding.fallible_assignment.is_some()
        || binding.receivers.len() != 1 || binding.output_origin != ScalarBindingOutputOrigin::SingleExpression
        || !matches!(binding.value, ScalarExpression::Name { .. })
    { return None; }
    fixed_copy_to_runtime(&binding.declared_type, actual)
}

fn derive_type(node: &CstNode) -> ScalarType {
    let actual = if matches!(node.kind(), SyntaxKind::TypeSpec | SyntaxKind::Punctuation) {
        node.descendants()
            .find(|child| {
                matches!(
                    child.kind(),
                    SyntaxKind::CallableType
                        | SyntaxKind::RawPointerType
                        | SyntaxKind::CheckedPointerType
                        | SyntaxKind::ParenthesizedType
                        | SyntaxKind::QualifiedType
                )
            })
            .unwrap_or_else(|| node.clone())
    } else {
        node.clone()
    };
    let mut ty = match actual.kind() {
        SyntaxKind::CheckedPointerType => {
            let inner = actual
                .children()
                .find(|child| {
                    matches!(
                        child.kind(),
                        SyntaxKind::ParenthesizedType
                            | SyntaxKind::QualifiedType
                            | SyntaxKind::Punctuation
                    )
                })
                .map(|child| derive_type(&child))
                .unwrap_or_else(|| {
                    let token = direct_token(&actual, SyntaxKind::TypeName)
                        .expect("checked reference type");
                    type_from_name(token.text(), token_span(&token))
                });
            ScalarType::CheckedReference {
                mutability: if actual.children_with_tokens().any(
                    |element| matches!(element, NodeOrToken::Token(token) if token.text() == "!"),
                ) {
                    ScalarReferenceMutability::Mutable
                } else {
                    ScalarReferenceMutability::Shared
                },
                inner: Box::new(inner),
            }
        }
        SyntaxKind::ParenthesizedType => {
            derive_type(&actual.children().next().expect("parenthesized type inner"))
        }
        SyntaxKind::RawPointerType => {
            let inner = actual
                .children()
                .find(|child| {
                    matches!(
                        child.kind(),
                        SyntaxKind::Punctuation
                            | SyntaxKind::QualifiedType
                            | SyntaxKind::RawPointerType
                    )
                })
                .map(|child| derive_type(&child))
                .unwrap_or_else(|| {
                    let token =
                        direct_token(&actual, SyntaxKind::TypeName).expect("raw pointer type");
                    type_from_name(token.text(), token_span(&token))
                });
            ScalarType::RawPointer(Box::new(inner))
        }
        SyntaxKind::QualifiedType => match qualified_type(&actual) {
            ScalarType::Qualified { receiver, member, .. }
                if receiver == "core" && member == "Region" => ScalarType::StorageRegion,
            ty => ty,
        },
        SyntaxKind::CallableType => {
            let output = actual
                .descendants()
                .find(|child| child.kind() == SyntaxKind::CallableOutput)
                .expect("callable output");
            // A suffix with arguments is a node. The lossless CST represents
            // a zero-argument suffix as a token; it still wraps the preceding
            // callable as one result, even if that callable has many outputs.
            let mut suffixes = actual.children_with_tokens()
                .filter(|element| element.kind() == SyntaxKind::CallableTypeSuffix)
                .map(|element| match element {
                    NodeOrToken::Node(node) => (wosy_syntax::byte_span(&node), Some(node)),
                    NodeOrToken::Token(token) => (token_span(&token), None),
                })
                .peekable();
            let actual_span = wosy_syntax::byte_span(&actual);
            let mut signature_span = suffixes.peek().map_or(actual_span, |(span, _)| {
                ByteSpan::new(actual_span.start, span.start)
            });
            let outputs = ScalarOutputSequence {
                outputs: output
                    .children()
                    .map(|child| ScalarOutput {
                        ty: derive_callable_array_type(&child),
                        span: wosy_syntax::byte_span(&child),
                    })
                    .collect(),
                span: signature_span,
            };
            let parameter_types = |group: &CstNode| {
                group.children()
                    .filter(|child| child.kind() == SyntaxKind::Punctuation)
                    .filter(|child| child.text() != "(")
                    .filter(|child| child.text() != ")")
                    .map(|child| derive_callable_array_type(&child))
                    .collect()
            };
            let mut signature = ScalarType::Callable { outputs, parameters: parameter_types(&actual) };
            // Each additional group makes the preceding signature its single output.
            // Parenthesized output spelling continues to derive the same type.
            for (suffix_span, node) in suffixes {
                let previous_span = signature_span;
                signature_span = ByteSpan::new(actual_span.start, suffix_span.end);
                signature = ScalarType::Callable {
                    parameters: node.as_ref().map_or_else(Vec::new, parameter_types),
                    outputs: ScalarOutputSequence {
                        outputs: vec![ScalarOutput { ty: signature, span: previous_span }],
                        span: signature_span,
                    },
                };
            }
            signature
        }
        _ => {
            let token = actual
                .descendants_with_tokens()
                .filter_map(|element| match element {
                    NodeOrToken::Token(token) if token.kind() == SyntaxKind::TypeName => {
                        Some(token)
                    }
                    _ => None,
                })
                .next()
                .expect("type token");
            type_from_name(token.text(), token_span(&token))
        }
    };
    // Empty erased suffixes are legitimate CST tokens. Walk the direct
    // suffixes, in authored order, without searching text inside a callable
    // signature; an argument/return array is not an array of that callable.
    for suffix in node.children_with_tokens() {
        match suffix.kind() {
            SyntaxKind::FixedArraySuffix => {
                let suffix = suffix.into_node().expect("structured fixed array suffix");
                let length = suffix.children()
                    .find(|child| child.kind() == SyntaxKind::FixedArrayLength)
                    .expect("fixed array length");
                let token = direct_token(&length, SyntaxKind::Integer).expect("fixed array length token");
                let length_span = wosy_syntax::byte_span(&length);
                let negative = length.children_with_tokens().any(|element| {
                    matches!(element, NodeOrToken::Token(token)
                        if token.kind() == SyntaxKind::Punctuation && token.text() == "-")
                });
                if negative {
                    return ScalarType::Error;
                }
                let Some(length) = parse_integer(token.text()).and_then(|value| u64::try_from(value).ok())
                else {
                    return ScalarType::Error;
                };
                ty = ScalarType::Array {
                    element: Box::new(ty), length, length_span, span: wosy_syntax::byte_span(node),
                };
            }
            SyntaxKind::ErasedArraySuffix => {
                ty = ScalarType::RuntimeArray { element: Box::new(ty), span: wosy_syntax::byte_span(node) };
            }
            _ => {}
        }
    }
    ty
}

fn runtime_array_suffix_count(ty: &ScalarType) -> usize {
    match ty {
        ScalarType::RuntimeArray { element, .. } => 1 + runtime_array_suffix_count(element),
        ScalarType::RawPointer(inner)
        | ScalarType::CheckedReference { inner, .. }
        | ScalarType::Array { element: inner, .. } => runtime_array_suffix_count(inner),
        ScalarType::Callable { outputs, parameters } => outputs
            .outputs
            .iter()
            .map(|output| runtime_array_suffix_count(&output.ty))
            .chain(parameters.iter().map(runtime_array_suffix_count))
            .sum(),
        _ => 0,
    }
}

fn derive_callable_array_type(node: &CstNode) -> ScalarType {
    derive_type(node)
}

fn fixed_array_length_diagnostic(
    source: &SourceIdentity,
    length: &CstNode,
) -> Option<super::Diagnostic> {
    let token = direct_token(length, SyntaxKind::Integer)?;
    let negative = length
        .children_with_tokens()
        .any(|element| matches!(element, NodeOrToken::Token(token) if token.kind() == SyntaxKind::Punctuation && token.text() == "-"));
    (negative || parse_integer(token.text()).and_then(|value| u64::try_from(value).ok()).is_none())
        .then(|| super::Diagnostic {
            code: "B0003".to_owned(),
            severity: super::DiagnosticSeverity::Error,
            message: "fixed array length must be an unsigned u64".to_owned(),
            labels: vec![super::DiagnosticLabel {
                kind: super::DiagnosticLabelKind::Primary,
                span: SourceSpan::new(source.clone(), wosy_syntax::byte_span(length)),
                message: "invalid fixed array length".to_owned(),
            }],
            notes: Vec::new(),
        })
}

fn qualified_type(node: &CstNode) -> ScalarType {
    let identifiers = node
        .children_with_tokens()
        .filter_map(|element| match element {
            NodeOrToken::Token(token) if token.kind() == SyntaxKind::Identifier => Some(token),
            _ => None,
        })
        .collect::<Vec<_>>();
    ScalarType::Qualified {
        receiver: identifiers[0].text().to_owned(),
        receiver_span: token_span(&identifiers[0]),
        member: identifiers[1].text().to_owned(),
        member_span: token_span(&identifiers[1]),
        span: wosy_syntax::byte_span(node),
    }
}

fn type_from_name(value: &str, span: ByteSpan) -> ScalarType {
    match value {
        "unit" => ScalarType::Unit,
        "bool" => ScalarType::Bool,
        "i8" => ScalarType::I8,
        "i16" => ScalarType::I16,
        "i32" => ScalarType::I32,
        "i64" => ScalarType::I64,
        "i128" => ScalarType::I128,
        "u8" => ScalarType::U8,
        "u16" => ScalarType::U16,
        "u32" => ScalarType::U32,
        "u64" => ScalarType::U64,
        "u128" => ScalarType::U128,
        "f32" => ScalarType::F32,
        "f64" => ScalarType::F64,
        "char" => ScalarType::Char,
        "artifact_id" => ScalarType::ArtifactId,
        value => ScalarType::Named {
            name: value.to_owned(),
            span,
        },
    }
}

fn decode_string(value: &str) -> Result<String, (usize, usize)> {
    let Some(quoted) = value
        .strip_prefix('"')
        .and_then(|value| value.strip_suffix('"'))
    else {
        return Err((0, value.len()));
    };
    let mut decoded = String::new();
    let mut chars = quoted.char_indices();
    while let Some((index, character)) = chars.next() {
        if character != '\\' {
            decoded.push(character);
            continue;
        }
        let Some((escape_index, escape)) = chars.next() else {
            return Err((index, 1));
        };
        match escape {
            'n' => decoded.push('\n'),
            'r' => decoded.push('\r'),
            't' => decoded.push('\t'),
            '0' => decoded.push('\0'),
            '"' => decoded.push('"'),
            '\'' => decoded.push('\''),
            '\\' => decoded.push('\\'),
            'u' => {
                let Some((brace_index, brace)) = chars.next() else {
                    return Err((index, escape_index + escape.len_utf8() - index));
                };
                if brace != '{' {
                    return Err((index, brace_index + brace.len_utf8() - index));
                }
                let mut code_point = 0u32;
                let mut digit_count = 0;
                let mut end = brace_index + brace.len_utf8();
                let mut closed = false;
                while let Some((digit_index, digit)) = chars.next() {
                    end = digit_index + digit.len_utf8();
                    if digit == '}' {
                        closed = true;
                        break;
                    }
                    let Some(digit_value) = digit.to_digit(16) else {
                        return Err((index, end - index));
                    };
                    code_point = match code_point
                        .checked_mul(16)
                        .and_then(|value| value.checked_add(digit_value))
                    {
                        Some(value) => value,
                        None => return Err((index, end - index)),
                    };
                    digit_count += 1;
                }
                if !closed || digit_count == 0 {
                    return Err((index, end - index));
                }
                let Some(character) = char::from_u32(code_point) else {
                    return Err((index, end - index));
                };
                decoded.push(character);
            }
            _ => return Err((index, escape_index + escape.len_utf8() - index)),
        }
    }
    Ok(decoded)
}

fn decode_char(value: &str) -> Result<char, (usize, usize)> {
    let decoded = value
        .strip_prefix('\'')
        .and_then(|value| value.strip_suffix('\''))
        .ok_or((0, value.len()))?;
    let decoded = decode_string(&format!("\"{}\"", decoded))
        .map_err(|(start, length)| (start.saturating_sub(1), length))?;
    let mut characters = decoded.chars();
    let character = characters
        .next()
        .ok_or((1, value.len().saturating_sub(2)))?;
    if characters.next().is_some() {
        return Err((1, value.len().saturating_sub(2)));
    }
    Ok(character)
}

fn parse_float(text: &str) -> Option<f64> {
    let normalized;
    let text = if text.contains('_') {
        if text.starts_with('_') || text.ends_with('_') || text.contains("__") {
            return None;
        }
        let mut previous = None;
        for character in text.chars() {
            if character == '_'
                && matches!(
                    previous,
                    None | Some('.') | Some('e') | Some('E') | Some('+') | Some('-')
                )
            {
                return None;
            }
            previous = Some(character);
        }
        normalized = text.replace('_', "");
        normalized.as_str()
    } else {
        text
    };
    let value = text.parse::<f64>().ok()?;
    value.is_finite().then_some(value)
}

fn string_error_span(token: &CstToken, start: usize, length: usize) -> ByteSpan {
    let span = token_span(token);
    ByteSpan::new(
        span.start + 1 + start as u32,
        span.start + 1 + (start + length) as u32,
    )
}

fn derive_block(node: &CstNode) -> ScalarBlock {
    derive_block_with_context(node, false, &contextual::ContextualPlaces::default())
}

fn derive_block_with_context(node: &CstNode, unsafe_context: bool, places: &contextual::ContextualPlaces) -> ScalarBlock {
    let mut items = Vec::new();
    let mut terminated_items = Vec::new();
    let mut last_block_item = None;
    let mut final_list = None;
    for child in node.children() {
        match child.kind() {
            SyntaxKind::BlockItem => {
                let item = derive_block_item(&child, places);
                let has_nested_terminator = matches!(item, ScalarBlockItem::LocalFunction(_));
                items.push(item);
                terminated_items.push(has_nested_terminator || child.children_with_tokens().any(|element| {
                    matches!(
                        element,
                        NodeOrToken::Token(token)
                            if token.kind() == SyntaxKind::Punctuation && token.text() == ";"
                    )
                }));
                last_block_item = Some(child);
            }
            SyntaxKind::FinalOutputList if final_list.is_none() => final_list = Some(child),
            _ => {}
        }
    }
    let mut final_output_values = final_list
        .map(|final_list| {
            let output_list = final_list.children()
                .find(|child| child.kind() == SyntaxKind::OutputList)
                .expect("final output list");
            output_list
                .children()
                .filter(|child| child.kind() == SyntaxKind::Expression)
                .enumerate()
                .map(|(position, child)| {
                    let value = derive_expression_with_places(&child, places);
                    let metadata = ScalarOutputMetadata {
                        position,
                        ty: ScalarType::Error,
                        span: span_of(&value),
                    };
                    items.push(ScalarBlockItem::Expression(value));
                    metadata
                })
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    if final_output_values.is_empty() {
        if let Some((item, ScalarBlockItem::Expression(_), false)) = last_block_item
            .as_ref()
            .zip(items.last())
            .zip(terminated_items.last())
            .map(|((item, value), terminated)| (item, value, *terminated))
        {
            if let Some(expression) = direct_nodes(item).into_iter().find(|child| {
                child.kind() == SyntaxKind::Expression
                    && direct_nodes(child)
                        .into_iter()
                        .any(|actual| actual.kind() == SyntaxKind::Unsafe)
            }) {
                final_output_values.push(ScalarOutputMetadata {
                    position: 0,
                    ty: ScalarType::Error,
                    span: wosy_syntax::byte_span(&expression),
                });
                terminated_items.pop();
            }
        }
    }
    terminated_items.extend(final_output_values.iter().map(|_| false));
    ScalarBlock {
        items,
        terminated_items,
        final_output_values,
        span: wosy_syntax::byte_span(node),
        unsafe_context,
    }
}

fn derive_block_item(node: &CstNode, places: &contextual::ContextualPlaces) -> ScalarBlockItem {
    let child = node.children().next().expect("block item");
    match child.kind() {
        SyntaxKind::FunctionDecl => ScalarBlockItem::LocalFunction(Box::new(derive_function(&child, places))),
        SyntaxKind::LocalBinding => ScalarBlockItem::LocalBinding(derive_binding(&child, places)),
        SyntaxKind::Expression => {
            let actual = child.children().next().expect("expression");
            match actual.kind() {
                SyntaxKind::Assignment => ScalarBlockItem::Assignment(derive_assignment(&actual, places)),
                _ => match derive_expression_with_places(&child, places) {
                    ScalarExpression::Assignment(assignment) => ScalarBlockItem::Assignment(*assignment),
                    expression => ScalarBlockItem::Expression(expression),
                },
            }
        }
        _ => panic!("block item grammar"),
    }
}

fn derive_executable_item(node: &CstNode, places: &contextual::ContextualPlaces) -> ScalarBlockItem {
    let child = node.children().next().expect("executable item");
    match child.kind() {
        SyntaxKind::Assignment => ScalarBlockItem::Assignment(derive_assignment(&child, places)),
        SyntaxKind::Expression => {
            let actual = child.children().next().expect("expression");
            match actual.kind() {
                SyntaxKind::Assignment => ScalarBlockItem::Assignment(derive_assignment(&actual, places)),
                _ => ScalarBlockItem::Expression(derive_expression_with_places(&child, places)),
            }
        }
        _ => panic!("top-level item grammar"),
    }
}

// Only a direct named member can use the legacy receiver/name pair.
fn assignment_member_receiver(place: &ScalarPlace) -> Option<(String, ByteSpan)> {
    let ScalarPlace::Field { base, .. } = place else { return None; };
    match base.as_ref() {
        ScalarPlace::Name { name, span } => Some((name.clone(), *span)),
        _ => None,
    }
}

fn derive_assignment(node: &CstNode, places: &contextual::ContextualPlaces) -> ScalarAssignment {
    let compound = node.children_with_tokens()
        .find(|child| child.kind() == SyntaxKind::CompoundAssignmentOperator)
        .map(|element| {
            let operator = match element.to_string().as_str() {
                "+=" => BinaryOperator::Add,
                "-=" => BinaryOperator::Subtract,
                "*=" => BinaryOperator::Multiply,
                "/=" => BinaryOperator::Divide,
                _ => unreachable!("compound assignment grammar"),
            };
            let range = element.text_range();
            ScalarAssignmentCompound { operator, span: ByteSpan::new(range.start().into(), range.end().into()) }
        });
    let targets_node = direct_nodes(node)
        .into_iter()
        .find(|child| child.kind() == SyntaxKind::AssignmentTargets)
        .expect("assignment targets node");
    let targets = targets_node
        .children()
        .filter(|child| child.kind() == SyntaxKind::AssignmentTarget)
        .map(|target_node| {
            let identifiers: Vec<CstToken> = target_node
                .descendants_with_tokens()
                .filter_map(|element| match element {
                    NodeOrToken::Token(token) if token.kind() == SyntaxKind::Identifier => {
                        Some(token)
                    }
                    _ => None,
                })
                .collect();
            let target = identifiers.last().expect("assignment target name");
            let place = derive_place(&target_node, places);
            let receiver = assignment_member_receiver(&place);
            ScalarAssignmentTarget {
                receiver: receiver.as_ref().map(|(name, _)| name.clone()),
                target: target.text().to_owned(),
                receiver_span: receiver.map(|(_, span)| span),
                target_span: token_span(target),
                span: ByteSpan::new(
                    wosy_syntax::byte_span(&target_node).start,
                    scalar_place_target_span(&place).end,
                ),
                place,
            }
        })
        .collect::<Vec<_>>();
    let primary = targets.first().expect("assignment target");
    let receiver = primary.receiver.clone();
    let target = primary.target.clone();
    let receiver_span = primary.receiver_span;
    let target_span = primary.target_span;
    let output_list = direct_nodes(node)
        .into_iter()
        .find(|child| child.kind() == SyntaxKind::OutputList)
        .expect("assignment output list");
    let values = output_list
        .children()
        .filter(|child| child.kind() == SyntaxKind::Expression)
        .map(|child| derive_expression_with_places(&child, places))
        .collect::<Vec<_>>();
    ScalarAssignment {
        compound,
        receiver,
        target,
        receiver_span,
        target_span,
        targets,
        values,
        span: wosy_syntax::byte_span(node),
    }
}

fn derive_match(actual: &CstNode, places: &contextual::ContextualPlaces) -> ScalarExpression {
    let scrutinee = actual.children().find(|child| child.kind() == SyntaxKind::Expression)
        .expect("match scrutinee");
    let arms = actual.children().filter(|child| child.kind() == SyntaxKind::MatchArm)
        .map(|arm| {
            let variant = direct_token(&arm, SyntaxKind::Identifier).expect("match variant");
            let bindings = arm.children().find(|child| child.kind() == SyntaxKind::Parameters)
                .into_iter()
                .flat_map(|node| node.children_with_tokens().filter_map(NodeOrToken::into_token)
                    .filter(|token| token.kind() == SyntaxKind::Identifier))
                .map(|token| (token.text().to_owned(), token_span(&token))).collect();
            let body = arm.children().find(|child| child.kind() == SyntaxKind::Block)
                .expect("match arm body");
            ScalarMatchArm {
                variant: variant.text().to_owned(),
                variant_span: token_span(&variant),
                bindings,
                tag: None,
                payload_types: Vec::new(),
                body: derive_block_with_context(&body, false, places),
            }
        }).collect();
    let span = wosy_syntax::byte_span(actual);
    ScalarExpression::Match { scrutinee: Box::new(derive_expression_with_places(&scrutinee, places)), arms,
        scrutinee_type: None, proof_receipt: places.runtime_matches.get(&span).cloned(), span }
}

fn derive_enum_constructor(actual: &CstNode) -> ScalarExpression {
    let mut names = actual.children_with_tokens().filter_map(NodeOrToken::into_token)
        .filter(|token| token.kind() == SyntaxKind::Identifier)
        .map(|token| token.text().to_owned()).collect::<Vec<_>>();
    let variant = names.pop().expect("variant identifier");
    ScalarExpression::EnumConstructor {
        enumeration: names.join("."),
        variant,
        arguments: actual.children().filter(|node| node.kind() == SyntaxKind::Expression)
            .map(|node| derive_expression(&node)).collect(),
        resolved: None,
        span: wosy_syntax::byte_span(actual),
    }
}

fn derive_expression(node: &CstNode) -> ScalarExpression {
    derive_expression_with_places(node, &contextual::ContextualPlaces::default())
}

fn derive_expression_with_places(node: &CstNode, places: &contextual::ContextualPlaces) -> ScalarExpression {
    let wrapped;
    let actual = if node.kind() == SyntaxKind::Expression {
        wrapped = node.children().next().unwrap_or_else(|| semantic_child_out_of_bounds(0));
        &wrapped
    } else {
        node
    };
    match actual.kind() {
        SyntaxKind::CallableLiteral => ScalarExpression::CallableLiteral(Box::new(derive_callable_literal(actual))),
        SyntaxKind::MatchExpr => derive_match(actual, places),
        SyntaxKind::EnumConstructor => derive_enum_constructor(actual),
        SyntaxKind::IfExpr => {
            let mut children = actual.children();
            ScalarExpression::If {
                condition: Box::new(derive_expression_with_places(&children.next().unwrap_or_else(|| semantic_child_out_of_bounds(0)), places)),
                then_branch: derive_block_with_context(&children.next().unwrap_or_else(|| semantic_child_out_of_bounds(1)), false, places),
                else_branch: derive_block_with_context(&children.next().unwrap_or_else(|| semantic_child_out_of_bounds(2)), false, places),
                span: wosy_syntax::byte_span(actual),
            }
        }
        SyntaxKind::UnitIfExpr => {
            let mut children = actual.children();
            ScalarExpression::UnitIf {
                condition: Box::new(derive_expression_with_places(&children.next().unwrap_or_else(|| semantic_child_out_of_bounds(0)), places)),
                then_branch: derive_block_with_context(&children.next().unwrap_or_else(|| semantic_child_out_of_bounds(1)), false, places),
                span: wosy_syntax::byte_span(actual),
            }
        }
        SyntaxKind::Unsafe => ScalarExpression::Block(derive_block_with_context(
            &direct_nodes(actual)
                .into_iter()
                .find(|child| child.kind() == SyntaxKind::Block)
                .expect("unsafe block"),
            true, places,
        )),
        SyntaxKind::GeneratedArrayLiteral => {
            let mut expressions = actual.children().filter(|child| child.kind() == SyntaxKind::Expression);
            let factory = expressions.next().expect("generated array factory");
            let count = expressions.next().expect("generated array count");
            ScalarExpression::GeneratedArray {
                factory: Box::new(derive_expression(&factory)), count: Box::new(derive_expression(&count)),
                span: wosy_syntax::byte_span(actual),
            }
        }
        SyntaxKind::IndexedCall => {
            let receiver = actual.children().find(|child| child.kind() == SyntaxKind::IndexedPlace)
                .expect("indexed callable place");
            ScalarExpression::IndexedCall {
                place: derive_place(&receiver, places),
                arguments: actual.children().filter(|child| child.kind() == SyntaxKind::Expression)
                    .map(|child| derive_expression(&child)).collect(),
                span: wosy_syntax::byte_span(actual),
            }
        }
        SyntaxKind::GeneratedArray => {
            let children = direct_nodes(&actual);
            let [factory, count] = children.as_slice() else { unreachable!("authored generated array operands"); };
            ScalarExpression::GeneratedArray {
                factory: Box::new(derive_expression(factory)),
                count: Box::new(derive_expression(count)),
                span: wosy_syntax::byte_span(&actual),
            }
        }
        SyntaxKind::GeneratedCallableFactory => {
            let mut parameters = Vec::new();
            if let Some(list) = actual.children().find(|node| node.kind() == SyntaxKind::Parameters) {
                parameters.extend(list.children_with_tokens().filter_map(NodeOrToken::into_token)
                    .filter(|token| token.kind() == SyntaxKind::Identifier)
                    .map(|token| (token.text().to_owned(), token_span(&token))));
            }
            let body = actual.children().find(|node| node.kind() == SyntaxKind::Block)
                .expect("authored anonymous body");
            ScalarExpression::AnonymousCallable {
                parameters, body: Box::new(derive_block(&body)), span: wosy_syntax::byte_span(&actual),
            }
        }
        SyntaxKind::ArrayLiteral => ScalarExpression::ArrayLiteral {
            elements: direct_nodes(&actual)
                .into_iter()
                .filter(|child| matches!(child.kind(), SyntaxKind::Expression | SyntaxKind::CallableLiteral))
                .map(|child| derive_expression_with_places(&child, places))
                .collect(),
            span: wosy_syntax::byte_span(actual),
        },
        SyntaxKind::Primary
            if actual.children_with_tokens().any(|element| {
                matches!(element, NodeOrToken::Token(token) if token.kind() == SyntaxKind::ArrayLiteral)
            }) => ScalarExpression::ArrayLiteral {
            elements: Vec::new(),
            span: wosy_syntax::byte_span(actual),
        },
        SyntaxKind::Binary => {
            let mut children = semantic_children(actual).enumerate();
            let (_, first) = children
                .next()
                .unwrap_or_else(|| semantic_child_out_of_bounds(0));
            let mut value = derive_element(&first, places);
            while let Some((index, element)) = children.next() {
                let NodeOrToken::Token(operator_token) = element else {
                    panic!("binary operator token")
                };
                let operator = operator(operator_token.text());
                let (_, right) = children
                    .next()
                    .unwrap_or_else(|| semantic_child_out_of_bounds(index + 1));
                let right = derive_element(&right, places);
                let span = ByteSpan::new(span_of(&value).start, span_of(&right).end);
                value = ScalarExpression::Binary {
                    operator,
                    left: Box::new(value),
                    right: Box::new(right),
                    span,
                };
            }
            value
        }
        SyntaxKind::Unary => {
            let mut children = semantic_children(actual);
            let Some(first) = children.next() else {
                panic!("unary expression children")
            };
            let NodeOrToken::Token(operator_token) = first else {
                return derive_element(&first, places);
            };
            let operator = match operator_token.text() {
                "!" => UnaryOperator::LogicalNot,
                "~" => UnaryOperator::BitwiseNot,
                "-" => UnaryOperator::Negate,
                _ => panic!("unary operator grammar"),
            };
            let operand_syntax = children.next().expect("unary operand");
            let operand = derive_element(&operand_syntax, places);
            // The lowered operand can omit its grouping delimiters. Keep
            // the authored range of the unary expression for diagnostics.
            let span = ByteSpan::new(
                operator_token.text_range().start().into(),
                operand_syntax.text_range().end().into(),
            );
            if matches!(operator, UnaryOperator::Negate) {
                if let ScalarExpression::Float { value, spelling, .. } = &operand {
                    if !spelling.starts_with('-') {
                        return ScalarExpression::Float {
                            value: -*value,
                            spelling: format!("-{spelling}"),
                            span,
                        };
                    }
                }
            }
            ScalarExpression::Unary {
                operator,
                span,
                operand: Box::new(operand),
            }
        }
        SyntaxKind::Call => {
            let mut children = actual.children();
            let mut qualified = None;
            let mut generic = None;
            let mut first_argument = None;
            while let Some(child) = children.next() {
                match child.kind() {
                    SyntaxKind::QualifiedCall if qualified.is_none() => qualified = Some(child),
                    SyntaxKind::GenericTypeArguments if generic.is_none() => generic = Some(child),
                    SyntaxKind::Expression if first_argument.is_none() =>
                        first_argument = Some((child, children.clone())),
                    _ => {}
                }
                if qualified.is_some() && generic.is_some() {
                    break;
                }
            }
            let qualified = qualified.expect("qualified call");
            let mut identifiers = qualified
                .children_with_tokens()
                .filter_map(|element| match element {
                    NodeOrToken::Token(token) if token.kind() == SyntaxKind::Identifier => {
                        Some(token)
                    }
                    _ => None,
                });
            let first = identifiers.next().expect("call member");
            let (receiver, name_token) = match identifiers.next() {
                Some(second) => match identifiers.last() {
                    Some(last) => (None, last),
                    None => (Some(first), second),
                },
                None => (None, first),
            };
            let type_arguments = generic
                .map(|generic| {
                    generic
                        .children()
                        .filter(|child| child.kind() == SyntaxKind::GenericTypeArgument)
                        .map(|argument| ScalarTypeArgument {
                            ty: derive_type(
                                &argument.children().next().expect("generic type argument type"),
                            ),
                            span: wosy_syntax::byte_span(&argument),
                        })
                        .collect()
                })
                .unwrap_or_default();
            let (first_argument, remaining_arguments) =
                first_argument.map_or((None, children), |(first, rest)| (Some(first), rest));
            let arguments = first_argument.into_iter().chain(remaining_arguments)
                .filter(|child| child.kind() == SyntaxKind::Expression)
                .map(|child| derive_expression_with_places(&child, places))
                .collect();
            ScalarExpression::Call {
                receiver: receiver.as_ref().map(|token| token.text().to_owned()),
                name: name_token.text().to_owned(),
                receiver_span: receiver.as_ref().map(token_span),
                name_span: token_span(&name_token),
                type_arguments,
                arguments,
                overload_selection: None,
                span: wosy_syntax::byte_span(actual),
            }
        }
        SyntaxKind::QualifiedMember => {
            if let Some(tail) = actual.children().next() {
                return ScalarExpression::IndexedRead {
                    place: derive_qualified_member_place(actual, Some(tail)),
                    span: wosy_syntax::byte_span(actual),
                };
            }
            let identifiers: Vec<CstToken> = actual
                .children_with_tokens()
                .filter_map(|element| match element {
                    NodeOrToken::Token(token) if token.kind() == SyntaxKind::Identifier => {
                        Some(token)
                    }
                    _ => None,
                })
                .collect();
            let receiver = if identifiers.len() == 3 {
                format!("{}.{}", identifiers[0].text(), identifiers[1].text())
            } else {
                identifiers[0].text().to_owned()
            };
            let name = identifiers.last().expect("qualified member name");
            // Static enum selection is a zero-argument constructor, not an
            // instance field. In particular lexical callable bodies acquire
            // checked types without the outer module's member rewrite.
            if actual.children_with_tokens().any(|element| {
                element.into_token().is_some_and(|token| {
                    token.kind() == SyntaxKind::Punctuation
                        && matches!(token.text(), ":" | "::")
                })
            }) {
                return ScalarExpression::EnumConstructor {
                    enumeration: receiver,
                    variant: name.text().to_owned(),
                    arguments: Vec::new(),
                    resolved: None,
                    span: wosy_syntax::byte_span(actual),
                };
            }
            ScalarExpression::Member {
                receiver,
                name: name.text().to_owned(),
                enum_tag: None,
                receiver_span: token_span(&identifiers[0]),
                name_span: token_span(identifiers.last().expect("qualified member name")),
                span: wosy_syntax::byte_span(actual),
            }
        }
        SyntaxKind::ValueField => {
            let receiver = actual.children().next().expect("value field receiver");
            let name = direct_token(actual, SyntaxKind::Identifier).expect("value field identifier");
            let indices = actual.children().filter(|child| child.kind() == SyntaxKind::IndexSuffix)
                .map(|suffix| {
                    let node = suffix.children().find(|child| child.kind() == SyntaxKind::Expression)
                        .expect("indexed value field expression");
                    derive_expression(&node)
                }).collect();
            ScalarExpression::ValueField {
                receiver: Box::new(derive_expression(&receiver)),
                indices,
                name: name.text().to_owned(),
                name_span: token_span(&name),
                span: wosy_syntax::byte_span(actual),
            }
        }
        SyntaxKind::FieldAccess => {
            if let Some(field) = actual
                .descendants()
                .find(|child| child.kind() == SyntaxKind::DereferencedField)
            {
                ScalarExpression::Dereference {
                    place: derive_place(&field, places),
                    span: wosy_syntax::byte_span(actual),
                }
            } else {
                derive_element(
                    &semantic_children(actual)
                        .next()
                        .unwrap_or_else(|| semantic_child_out_of_bounds(0)),
                    places,
                )
            }
        }
        SyntaxKind::ContextualPlace => {
            let span = wosy_syntax::byte_span(&actual);
            let (binding, ty) = places.operand(span, contextual::ContextualRole::Read)
                .expect("prepared contextual read");
            ScalarExpression::Contextual { binding: binding.clone(), ty: ty.clone(), span }
        }
        SyntaxKind::IndexedCallableInvocation => {
            let nodes = direct_nodes(&actual);
            let (selected, arguments) = nodes.split_first().expect("indexed callable selection");
            ScalarExpression::IndexedInvoke {
                selected: Box::new(derive_expression_with_places(selected, places)),
                arguments: arguments.iter().map(|argument| derive_expression_with_places(argument, places)).collect(),
                span: wosy_syntax::byte_span(&actual),
            }
        }
        SyntaxKind::IndexedPlace => ScalarExpression::IndexedRead {
            place: derive_place(actual, places),
            span: wosy_syntax::byte_span(actual),
        },
        SyntaxKind::Dereference | SyntaxKind::DereferencedField => ScalarExpression::Dereference {
            place: derive_place(actual, places),
            span: wosy_syntax::byte_span(actual),
        },
        SyntaxKind::CheckedAddress => {
            let target = direct_nodes(actual)
                .into_iter()
                .find(|child| {
                    matches!(
                        child.kind(),
                        SyntaxKind::PlaceTarget | SyntaxKind::ParenthesizedDereferencePlace | SyntaxKind::IndexedPlace
                    )
                })
                .expect("checked address target");
            ScalarExpression::CheckedAddress {
                mutability: if actual.children_with_tokens().any(
                    |element| matches!(element, NodeOrToken::Token(token) if token.text() == "!"),
                ) {
                    ScalarReferenceMutability::Mutable
                } else {
                    ScalarReferenceMutability::Shared
                },
                place: derive_place(&target, places),
                span: wosy_syntax::byte_span(actual),
            }
        }
        SyntaxKind::RawAddress => {
            let target = direct_nodes(actual)
                .into_iter()
                .find(|child| child.kind() == SyntaxKind::PlaceTarget)
                .expect("raw address target");
            ScalarExpression::RawAddress {
                place: derive_place(&target, places),
                span: wosy_syntax::byte_span(actual),
            }
        }
        SyntaxKind::StructLiteral => ScalarExpression::StructLiteral {
            fields: actual
                .children()
                .filter(|child| child.kind() == SyntaxKind::StructLiteralField)
                .map(|field| {
                    let name = direct_token(&field, SyntaxKind::Identifier).expect("field name");
                    let value = field
                        .descendants()
                        .find(|child| child.kind() == SyntaxKind::Expression)
                        .map(|child| derive_expression_with_places(&child, places))
                        .expect("field value");
                    ScalarStructLiteralField {
                        name: name.text().to_owned(),
                        name_span: token_span(&name),
                        allocator: field.children()
                            .find(|node| node.kind() == SyntaxKind::AllocatorQualifier)
                            .and_then(|node| direct_token(&node, SyntaxKind::Identifier))
                            .map(|name| ScalarExpression::Name {
                                name: name.text().to_owned(), span: token_span(&name),
                            }),
                        value,
                        span: wosy_syntax::byte_span(&field),
                    }
                })
                .collect(),
            span: wosy_syntax::byte_span(actual),
        },
        SyntaxKind::Assignment => ScalarExpression::Assignment(Box::new(derive_assignment(actual, places))),
        SyntaxKind::Parenthesized => derive_expression_with_places(
            &actual.children().next().unwrap_or_else(|| semantic_child_out_of_bounds(0)), places,
        ),
        SyntaxKind::Expression => derive_element(
            &semantic_children(actual)
                .next()
                .unwrap_or_else(|| semantic_child_out_of_bounds(0)),
            places,
        ),
        _ => semantic_children(actual)
            .next()
            .map(|first| derive_element(&first, places))
            .unwrap_or_else(|| panic!("expression grammar {:?}", actual.kind())),
    }
}

fn derive_place(node: &CstNode, places: &contextual::ContextualPlaces) -> ScalarPlace {
    match node.kind() {
        SyntaxKind::ParenthesizedDereferencePlace => derive_place(
            &node.descendants()
                .find(|child| child.kind() == SyntaxKind::Dereference)
                .expect("parenthesized dereference place"),
            places,
        ),
        SyntaxKind::PlaceTarget => {
            derive_place(&direct_nodes(node).into_iter().next().expect("place target"), places)
        }
        SyntaxKind::AssignmentTarget => {
            if let Some(child) = direct_nodes(node).into_iter().next() {
                derive_place(&child, places)
            } else {
                let name = direct_token(node, SyntaxKind::Identifier).expect("place name");
                ScalarPlace::Name {
                    name: name.text().to_owned(),
                    span: token_span(&name),
                }
            }
        }
        SyntaxKind::Identifier => {
            let token = direct_token(node, SyntaxKind::Identifier).expect("place name");
            ScalarPlace::Name {
                name: token.text().to_owned(),
                span: token_span(&token),
            }
        }
        SyntaxKind::QualifiedMember => derive_qualified_member_place(node, node.children().next()),
        SyntaxKind::ContextualPlace => {
            let span = wosy_syntax::byte_span(node);
            let (binding, ty) = places.operand(span, contextual::ContextualRole::Assign)
                .expect("prepared contextual assignment");
            ScalarPlace::Contextual { binding: binding.clone(), ty: ty.clone(), span }
        }
        SyntaxKind::DereferencedField => {
            let field = direct_token(node, SyntaxKind::Identifier).expect("field name");
            let parent = direct_nodes(node)
                .into_iter()
                .find(|child| child.kind() == SyntaxKind::Parenthesized)
                .expect("dereference receiver");
            let dereference = parent
                .descendants()
                .find(|child| child.kind() == SyntaxKind::Dereference)
                .expect("dereference expression");
            ScalarPlace::Field {
                base: Box::new(derive_place(&dereference, places)),
                field: ScalarFieldReference::Unresolved {
                    name: field.text().to_owned(),
                    span: token_span(&field),
                },
                span: wosy_syntax::byte_span(node),
            }
        }
        SyntaxKind::Dereference => ScalarPlace::Dereference {
            raw_explicit: node.children_with_tokens().any(|element| {
                matches!(element, NodeOrToken::Token(token) if token.text() == "*?")
            }),
            pointer: Box::new(derive_expression_with_places(
                &direct_nodes(node)
                    .into_iter()
                    .next()
                    .expect("dereference pointer"),
                places,
            )),
            span: wosy_syntax::byte_span(node),
        },
        SyntaxKind::IndexedPlace => {
            let children = direct_nodes(node);
            let mut place = children
                .iter()
                .find(|child| {
                    !matches!(child.kind(), SyntaxKind::IndexSuffix | SyntaxKind::IndexFieldSuffix)
                })
                .map(|child| derive_place(child, places))
                .unwrap_or_else(|| {
                    let name =
                        direct_token(node, SyntaxKind::Identifier).expect("indexed place name");
                    ScalarPlace::Name {
                        name: name.text().to_owned(),
                        span: token_span(&name),
                    }
                });
            for suffix in children.iter().filter(|child|
                matches!(child.kind(), SyntaxKind::IndexSuffix | SyntaxKind::IndexFieldSuffix))
            {
                let span = ByteSpan::new(wosy_syntax::byte_span(node).start, wosy_syntax::byte_span(suffix).end);
                place = if suffix.kind() == SyntaxKind::IndexSuffix {
                    let index = suffix.children().find(|child| child.kind() == SyntaxKind::Expression)
                        .expect("indexed place expression");
                    ScalarPlace::Index { base: Box::new(place),
                        index_span: wosy_syntax::byte_span(&index),
                        index: Box::new(derive_expression_with_places(&index, places)), span }
                } else {
                    let field = direct_token(suffix, SyntaxKind::Identifier).expect("indexed field name");
                    ScalarPlace::Field { base: Box::new(place), field: ScalarFieldReference::Unresolved {
                        name: field.text().to_owned(), span: token_span(&field),
                    }, span }
                };
            }
            place
        }
        _ => panic!("place grammar"),
    }
}

fn derive_qualified_member_place(node: &CstNode, tail: Option<CstNode>) -> ScalarPlace {
    fn identifiers(node: &CstNode) -> impl Iterator<Item = CstToken> + '_ {
        node.children_with_tokens().filter_map(|element| match element {
            NodeOrToken::Token(token) if token.kind() == SyntaxKind::Identifier => Some(token),
            _ => None,
        })
    }

    let mut head = identifiers(node);
    let name = head.next().expect("qualified place root");
    let field = head.next().expect("qualified place member");
    let start = token_span(&name).start;
    let mut place = ScalarPlace::Name {
        name: name.text().to_owned(),
        span: token_span(&name),
    };
    let head_end = if tail.is_some() {
        token_span(&field).end
    } else {
        wosy_syntax::byte_span(node).end
    };
    let project = |field: CstToken, end| {
        let name = field.text().to_owned();
        let span = token_span(&field);
        (ScalarFieldReference::Unresolved { name, span }, ByteSpan::new(start, end))
    };
    let (field, span) = project(field, head_end);
    place = ScalarPlace::Field { base: Box::new(place), field, span };
    if let Some(tail) = tail {
        debug_assert_eq!(tail.kind(), SyntaxKind::DirectFieldChainTail);
        for field in identifiers(&tail) {
            let end = token_span(&field).end;
            let (field, span) = project(field, end);
            place = ScalarPlace::Field { base: Box::new(place), field, span };
        }
    }
    place
}

fn direct_nodes(node: &CstNode) -> Vec<CstNode> {
    node.children().collect()
}

#[cold]
fn semantic_child_out_of_bounds(index: usize) -> ! {
    panic!("index out of bounds: the len is {index} but the index is {index}")
}

fn semantic_children(node: &CstNode) -> impl Iterator<Item = NodeOrToken<CstNode, CstToken>> {
    node.children_with_tokens()
        .filter(|element| match element {
            NodeOrToken::Node(_) => true,
            NodeOrToken::Token(token) => matches!(
                token.kind(),
                SyntaxKind::Identifier
                    | SyntaxKind::TypeName
                    | SyntaxKind::Integer
                    | SyntaxKind::Float
                    | SyntaxKind::Char
                    | SyntaxKind::Boolean
                    | SyntaxKind::String
                    | SyntaxKind::Operator
            ),
        })
}

fn direct_token(node: &CstNode, kind: SyntaxKind) -> Option<CstToken> {
    node.children_with_tokens()
        .find_map(|element| match element {
            NodeOrToken::Token(token) if token.kind() == kind => Some(token),
            _ => None,
        })
}

fn derive_element(element: &NodeOrToken<CstNode, CstToken>, places: &contextual::ContextualPlaces) -> ScalarExpression {
    match element {
        NodeOrToken::Node(node) => derive_expression_with_places(node, places),
        NodeOrToken::Token(token) => match token.kind() {
            SyntaxKind::Boolean => ScalarExpression::Boolean {
                value: token.text() == "true",
                span: token_span(token),
            },
            SyntaxKind::Identifier => ScalarExpression::Name {
                name: token.text().to_owned(),
                span: token_span(token),
            },
            SyntaxKind::Integer => {
                let span = token_span(token);
                match parse_integer(token.text()) {
                    Some(value) => ScalarExpression::Integer { value, span },
                    None => ScalarExpression::InvalidInteger {
                        span,
                        error_span: None,
                    },
                }
            }
            SyntaxKind::Float => {
                let span = token_span(token);
                match parse_float(token.text()) {
                    Some(value) => ScalarExpression::Float {
                        value,
                        spelling: token.text().to_owned(),
                        span,
                    },
                    None => ScalarExpression::InvalidFloat { span },
                }
            }
            SyntaxKind::Char => {
                let span = token_span(token);
                match decode_char(token.text()) {
                    Ok(value) => ScalarExpression::Char {
                        value,
                        spelling: token.text().to_owned(),
                        span,
                    },
                    Err((start, length)) => ScalarExpression::InvalidInteger {
                        span,
                        error_span: Some(string_error_span(token, start, length)),
                    },
                }
            }
            SyntaxKind::String => {
                let span = token_span(token);
                match decode_string(token.text()) {
                    Ok(value) => ScalarExpression::Utf8 {
                        value: value.into_bytes(),
                        span,
                    },
                    Err((start, length)) => ScalarExpression::InvalidInteger {
                        span,
                        error_span: Some(string_error_span(token, start, length)),
                    },
                }
            }
            _ => panic!("expression token"),
        },
    }
}

fn parse_integer(text: &str) -> Option<BigInt> {
    let (digits, radix) = if text.starts_with("0x") || text.starts_with("0X") {
        (&text[2..], 16)
    } else if text.starts_with("0b") || text.starts_with("0B") {
        (&text[2..], 2)
    } else if text.starts_with("0o") || text.starts_with("0O") {
        (&text[2..], 8)
    } else {
        (text, 10)
    };
    if digits.is_empty() || digits.starts_with('_') || digits.ends_with('_') {
        return None;
    }
    let mut previous_underscore = false;
    for character in digits.chars() {
        if character == '_' {
            if previous_underscore {
                return None;
            }
            previous_underscore = true;
        } else {
            let valid = character.to_digit(radix).is_some();
            if !valid {
                return None;
            }
            previous_underscore = false;
        }
    }
    BigInt::parse_bytes(digits.as_bytes(), radix)
}

fn token_span(token: &CstToken) -> ByteSpan {
    let range = token.text_range();
    ByteSpan::new(u32::from(range.start()), u32::from(range.end()))
}

fn span_of(expression: &ScalarExpression) -> ByteSpan {
    match expression {
        ScalarExpression::CallableLiteral(literal) => literal.span,
        ScalarExpression::Assignment(assignment) => assignment.span,
        ScalarExpression::EnumConstructor { span, .. } | ScalarExpression::Match { span, .. } => *span,
        ScalarExpression::RuntimeMatch(site) => site.span(),
        ScalarExpression::AnonymousCallable { span, .. } => *span,
        ScalarExpression::Name { span, .. }
        | ScalarExpression::Contextual { span, .. }
        | ScalarExpression::Member { span, .. }
        | ScalarExpression::ValueField { span, .. }
        | ScalarExpression::Integer { span, .. }
        | ScalarExpression::Float { span, .. }
        | ScalarExpression::InvalidFloat { span }
        | ScalarExpression::InvalidInteger { span, .. }
        | ScalarExpression::Boolean { span, .. }
        | ScalarExpression::Char { span, .. }
        | ScalarExpression::Utf8 { span, .. }
        | ScalarExpression::Binary { span, .. }
        | ScalarExpression::Unary { span, .. }
        | ScalarExpression::Call { span, .. }
        | ScalarExpression::If { span, .. }
        | ScalarExpression::UnitIf { span, .. } => *span,
        ScalarExpression::RawAddress { span, .. }
        | ScalarExpression::CheckedAddress { span, .. }
        | ScalarExpression::Dereference { span, .. }
        | ScalarExpression::IndexedRead { span, .. }
        | ScalarExpression::IndexedInvoke { span, .. }
        | ScalarExpression::StructLiteral { span, .. }
        | ScalarExpression::ArrayLiteral { span, .. }
        | ScalarExpression::GeneratedArray { span, .. }
        | ScalarExpression::IndexedCall { span, .. } => *span,
        ScalarExpression::Block(block) => block.span,
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod extraction_tests;

#[cfg(test)]
mod project_static_tests;

#[cfg(test)]
mod standalone_static_tests;

#[cfg(test)]
pub(crate) use static_calls::analyze_scalar_build_without_projected;
