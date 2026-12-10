use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write;
use std::mem::ManuallyDrop;
use std::num::NonZeroU32;

use inkwell::builder::{Builder, BuilderError};
use inkwell::context::Context;
use inkwell::module::{Linkage, Module};
use inkwell::types::{BasicMetadataTypeEnum, BasicType, BasicTypeEnum, FunctionType, StructType};
use inkwell::values::{
    BasicMetadataValueEnum, BasicValueEnum, FunctionValue, GlobalValue, PointerValue, StructValue,
    ValueKind,
};
use inkwell::AddressSpace;
use inkwell::{FloatPredicate, IntPredicate};
use serde::{Deserialize, Serialize};

use crate::scalar::control::{
    CallableBodyCallNodes, InitializerCallNodes, ModuleInitializationCallTarget,
    ModuleInitializationRegion, ModuleInitializationStepKind, NamespaceTarget,
};
use crate::scalar::layout::ScalarTargetLayouts;
use crate::scalar::{
    CfgPointKind, CoreOperationId, IntegerArithmeticKind, IntegerArithmeticMode, InvalidationCandidate, InvalidationInputs, ReferenceBindingKind,
    ReferenceOrigin, ReleaseTarget, ResolvedCallTarget, ScalarAllocationIdentity,
    ScalarAutomaticReturnResult, ScalarAutomaticReturnResultState, ScalarBindingOutput,
    ScalarBindingOutputOrigin, ScalarFieldReference, ScalarOverloadSelection, ScalarReferenceCfg,
};
use crate::{
    BinaryOperator, ScalarAssignment, ScalarBlock, ScalarBlockItem, ScalarBuildValidation,
    ScalarExpression, ScalarFunction, ScalarItem, ScalarModule, ScalarPlace, ScalarProject,
    ScalarProjectValidation, ScalarStruct, ScalarTargetLayout, ScalarType, ScalarValidation,
};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum LlvmValueType {
    Void,
    Aggregate(Vec<LlvmValueType>),
    InlineBytes(u64),
    I1,
    I16,
    I32,
    I8,
    I64,
    I128,
    F32,
    F64,
    Char,
    ArtifactId,
    Pointer,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct LlvmPartition {
    pub module_name: String,
    pub declarations: Vec<LlvmFunction>,
    pub functions: Vec<LlvmFunction>,
    text: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct LlvmFunction {
    pub name: String,
    pub result: LlvmValueType,
    pub parameters: Vec<(String, LlvmValueType)>,
    pub attributes: Vec<LlvmFunctionAttributes>,
    pub body: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct LlvmFunctionAttributes {
    pub group: u32,
    pub wasm_import_module: String,
    pub wasm_import_name: String,
}

#[derive(Clone)]
enum EmitValue<'ctx> {
    Unit,
    Basic(BasicValueEnum<'ctx>),
    Aggregate {
        value: StructValue<'ctx>,
        outputs: Vec<ScalarType>,
    },
}

type GlobalStorage<'ctx> = (GlobalValue<'ctx>, ScalarType);
struct GlobalNames<'ctx, 'module>(
    BTreeMap<&'module str, &'module GlobalStorage<'ctx>>,
    Vec<PointerValue<'ctx>>,
    Vec<PointerValue<'ctx>>,
);

fn has_module_nominal_storage(binding: &crate::ScalarBinding) -> bool {
    matches!(binding.receivers.as_slice(), [receiver]
        if matches!(receiver.ty, ScalarType::Struct(_) | ScalarType::Array { .. })
            && (binding.fallible_allocation_span.is_some() || receiver.allocator.is_some()))
}

fn global_object_address<'ctx>(
    state: &EmitState<'ctx, '_>, slot: PointerValue<'ctx>,
) -> Result<PointerValue<'ctx>, String> {
    if !(state.globals.2.contains(&slot) || state.project_names.is_some_and(|names|
        names.scopes.iter().any(|scope| scope.globals.2.contains(&slot))))
    {
        return Ok(slot);
    }
    state.builder.build_load(slot.get_type(), slot, "nominal_module_address")
        .map_err(builder_error).map(|value| value.into_pointer_value())
}

fn is_fallible_global_runtime_array(binding: &crate::ScalarBinding) -> bool {
    binding.fallible_allocation_span.is_some() &&
        matches!(binding.declared_type, ScalarType::RuntimeArray { .. })
}

impl<'ctx, 'module> GlobalNames<'ctx, 'module> {
    fn get(&self, name: &str) -> Option<&'module GlobalStorage<'ctx>> {
        self.0.get(name).copied()
    }
}

struct ModuleNames<'ctx, 'module> {
    globals: GlobalNames<'ctx, 'module>,
    unit_values: BTreeSet<&'module str>,
    members: BTreeMap<&'module str, MemberName<'module>>,
    namespaces: BTreeMap<&'module str, &'module wosy_syntax::SourceIdentity>,
    externs: BTreeMap<&'module str, &'module crate::scalar::ScalarExtern>,
}

struct MemberName<'module> {
    ty: &'module ScalarType,
    unsigned: bool,
}

struct ProjectNames<'ctx, 'module> {
    scopes: Vec<ModuleNames<'ctx, 'module>>,
    positions: HashMap<&'module wosy_syntax::SourceIdentity, usize>,
}

impl<'ctx, 'module> ProjectNames<'ctx, 'module> {
    fn for_module(&self, module: &ScalarModule) -> &ModuleNames<'ctx, 'module> {
        &self.scopes[self.positions[&module.source]]
    }
}

type StorageBinding<'ctx> = (PointerValue<'ctx>, ScalarType);

#[derive(Default)]
struct StorageBindings<'ctx> {
    entries: BTreeMap<String, StorageBinding<'ctx>>,
    authored_tokens: BTreeMap<String, wosy_syntax::ByteSpan>,
    capture_tokens: HashSet<wosy_syntax::ByteSpan>,
    // This tracks authored destination slots, not names or type-wide policy.
    // Scope undo never reuses the LLVM identity of a retired declaration.
    fallible_slots: HashSet<PointerValue<'ctx>>,
    named_object_owners: HashMap<PointerValue<'ctx>, (ownership::NamedObjectStorage<'ctx>, PointerValue<'ctx>)>,
    named_retirement_sites: HashMap<PointerValue<'ctx>, crate::scalar::NamedRetirement>,
    region_members: Vec<(PointerValue<'ctx>, PointerValue<'ctx>, ScalarType)>,
    // The canonical instance survives physical slot changes on exact moves.
    region_owner_origins: HashMap<PointerValue<'ctx>, PointerValue<'ctx>>,
    // Root storage + checked byte offset. A whole-record move changes the
    // root, a nested construction rebases the offset, not the region identity.
    region_subplaces: Vec<(PointerValue<'ctx>, u64, PointerValue<'ctx>, ScalarType)>,
    undo: Vec<(String, Option<StorageBinding<'ctx>>, Option<wosy_syntax::ByteSpan>)>,
    scoped: bool,
}

struct StorageScope {
    undo_start: usize,
    previously_scoped: bool,
}

impl<'ctx> StorageBindings<'ctx> {
    fn get(&self, name: &str) -> Option<&StorageBinding<'ctx>> {
        self.entries.get(name)
    }

    fn insert(&mut self, name: String, binding: StorageBinding<'ctx>) {
        self.insert_with_token(name, binding, None);
    }

    fn insert_with_token(
        &mut self,
        name: String,
        binding: StorageBinding<'ctx>,
        token: Option<wosy_syntax::ByteSpan>,
    ) {
        let token = token.filter(|token| self.capture_tokens.contains(token) || matches!(
            binding.1,
            ScalarType::Callable { .. } | ScalarType::Struct(_) | ScalarType::CheckedReference { .. },
        ));
        let previous_token = match token {
            Some(token) => self.authored_tokens.insert(name.clone(), token),
            None => self.authored_tokens.remove(&name),
        };
        if self.scoped {
            let undo_name = name.clone();
            let previous = self.entries.insert(name, binding);
            self.undo.push((undo_name, previous, previous_token));
        } else {
            self.entries.insert(name, binding);
        }
    }

    // Each function instantiates its own checked body and one StorageBindings.
    // Track only declarations that the authenticated capture plan requests,
    // avoiding metadata for unrelated scalar names.
    fn track_capture_declarations(
        &mut self,
        declares: impl IntoIterator<Item = wosy_syntax::ByteSpan>,
    ) {
        self.capture_tokens.extend(declares);
    }

    fn checked_get(&self, name: &str, token: wosy_syntax::ByteSpan)
        -> Option<&StorageBinding<'ctx>>
    {
        if self.authored_tokens.get(name).copied() != Some(token) {
            return None;
        }
        self.get(name)
    }

    fn enter_scope(&mut self) -> StorageScope {
        StorageScope {
            undo_start: self.undo.len(),
            previously_scoped: std::mem::replace(&mut self.scoped, true),
        }
    }

    fn introduced_in(&self, scope: &StorageScope) -> Vec<(String, StorageBinding<'ctx>)> {
        let mut names = BTreeSet::new();
        self.undo[scope.undo_start..].iter().rev().filter_map(|(name, _, _)| {
            if names.insert(name.clone()) {
                self.entries.get(name).cloned().map(|binding| (name.clone(), binding))
            } else {
                None
            }
        }).collect()
    }

    fn rebase_region_subplaces(
        &mut self, previous: PointerValue<'ctx>, new_root: PointerValue<'ctx>, offset: u64,
    ) -> Result<(), String> {
        for (root, member_offset, _, _) in &mut self.region_subplaces {
            if *root == previous {
                *root = new_root;
                *member_offset = member_offset.checked_add(offset).ok_or("region field offset overflow")?;
            }
        }
        Ok(())
    }

    fn region_origin(&self, owner: PointerValue<'ctx>) -> PointerValue<'ctx> {
        self.region_owner_origins.get(&owner).copied().unwrap_or(owner)
    }

    fn bind_region_storage(&mut self, previous: PointerValue<'ctx>, destination: PointerValue<'ctx>) {
        let origin = self.region_origin(previous);
        if destination == origin {
            self.region_owner_origins.remove(&destination);
        } else {
            self.region_owner_origins.insert(destination, origin);
        }
    }

    fn leave_scope(&mut self, scope: StorageScope) {
        if !self.region_members.is_empty() || !self.region_subplaces.is_empty()
            || !self.region_owner_origins.is_empty()
        {
            let local = self.introduced_in(&scope).into_iter()
                .map(|(_, (slot, _))| slot).collect::<HashSet<_>>();
            self.region_members.retain(|(slot, _, _)| !local.contains(slot));
            self.region_subplaces.retain(|(root, _, _, _)| !local.contains(root));
            self.region_owner_origins.retain(|slot, _| !local.contains(slot));
        }
        while self.undo.len() > scope.undo_start {
            let (name, previous, previous_token) = self.undo.pop().expect("pending storage change");
            match previous_token {
                Some(token) => { self.authored_tokens.insert(name.clone(), token); }
                None => { self.authored_tokens.remove(&name); }
            }
            if let Some(binding) = previous {
                self.entries.insert(name, binding);
            } else {
                self.entries.remove(&name);
            }
        }
        self.scoped = scope.previously_scoped;
    }
}

/// Runtime evidence belongs to the same checked activation as lowering.
#[derive(Default)]
struct PreparedBodyView {
    booleans: BTreeMap<usize, u8>,
    match_arms: BTreeMap<usize, BTreeSet<(usize, u32)>>,
    local_fixed: HashMap<crate::SemanticFlowPoint, crate::scalar::PreparedLocalBacking>,
    named_retirements: HashMap<crate::SemanticFlowPoint, crate::scalar::NamedRetirement>,
}
type PreparedBodyViews = BTreeMap<(crate::SemanticExecutionAddress, Option<crate::SemanticInstanceId>), PreparedBodyView>;

fn prepared_body_views(transport: &crate::scalar::PreparedProjectedTransport<'_>) -> PreparedBodyViews {
    use crate::{SemanticFlowGuard as Guard, SemanticFlowPoint as Point, SemanticNode as Node};
    let mut result = PreparedBodyViews::new();
    for (scope, instance, point, backing) in transport.local_fixed_bindings() {
        result.entry((scope.clone(), instance.cloned())).or_default().local_fixed.insert(point, backing);
    }
    for (scope, instance, row) in transport.named_scope_retirements() {
        result.entry((scope.clone(), instance.cloned())).or_default().named_retirements.insert(row.installed, row);
    }
    for (scope, instance, edge, _) in transport.runtime_unreachable_edges() {
        match edge.guard {
            Guard::Boolean { condition, value } if edge.from == Point::Leave(Node::Expression(condition)) => {
                *result.entry((scope.clone(), instance.cloned())).or_default().booleans.entry(condition).or_default() |=
                    if value { 2 } else { 1 };
            }
            Guard::Match { scrutinee, index, tag: Some(tag) } if edge.from == Point::Leave(Node::Expression(scrutinee)) => {
                result.entry((scope.clone(), instance.cloned())).or_default().match_arms.entry(scrutinee).or_default()
                    .insert((index, tag));
            }
            _ => {}
        }
    }
    result
}

struct EmitState<'ctx, 'module> {
    prepared_render: bool,
    generic_substitutions: Option<&'module BTreeMap<String, ScalarType>>,
    aggregate: Option<aggregate_transfer::AggregateEmitter<'ctx, 'module>>,
    initializer_aggregate: Option<aggregate_transfer::InitializerEmitter<'ctx, 'module>>,
    initializer_nodes: Option<&'module InitializerCallNodes<'module>>,
    body_call_nodes: Option<&'module CallableBodyCallNodes<'module>>,
    runtime_branches: Option<&'module PreparedBodyView>,
    scalar_value_entry: bool,
    scalar_value_forward: Option<(usize, FunctionValue<'ctx>)>,
    scalar_value_startup: Option<&'module HashMap<wosy_syntax::SourceIdentity, BTreeMap<usize, FunctionValue<'ctx>>>>,
    scalar_value_initializer: Option<&'module BTreeMap<usize, FunctionValue<'ctx>>>,
    lexical_entries: Option<&'module closure_cells::LexicalEntries<'ctx, 'module>>,
    capture_lifetimes: Option<closure_lifetimes::CaptureLifetimes<'ctx, 'module>>,

    initializer_symbols: Option<&'module InitializerSymbols>,
    builder: &'ctx Builder<'ctx>,
    module: &'module Module<'ctx>,
    functions: &'ctx BTreeMap<String, FunctionValue<'ctx>>,
    call_targets: &'ctx BTreeMap<String, String>,
    signatures: &'ctx BTreeMap<String, ScalarType>,
    runtime_array_results: &'ctx BTreeMap<String, RuntimeArrayResultProvenance>,
    dynamic_owner_outputs: &'ctx BTreeMap<String, ownership::CallableReturnOwners>,
    values: BTreeMap<String, EmitValue<'ctx>>,
    storage: StorageBindings<'ctx>,
    return_bindings: BTreeMap<String, ScalarExpression>,
    fresh_return_outputs: BTreeSet<usize>,
    branch_return_outputs: ownership::ReturnBranches,
    joined_return_bindings: BTreeMap<String, (PointerValue<'ctx>, ScalarType)>,
    joined_assignment_owners: BTreeMap<(u32, u32), CheckedAssignmentOwner>,
    return_output_types: Vec<ScalarType>,
    checked_call_owners: BTreeMap<(u32, u32, usize), CheckedCallOwner>,
    indirect_checked_returns: BTreeSet<(u32, u32, usize)>,
    checked_owner_flags: BTreeMap<String, inkwell::values::IntValue<'ctx>>,
    checked_release_receipts: BTreeMap<String, runtime_array::AllocatorRelease<'ctx>>,
    call_owner_receipts: BTreeMap<usize, owner_receipt::CallOwnerReceipt<'ctx>>,
    return_owner_flags: BTreeMap<usize, inkwell::values::IntValue<'ctx>>,
    return_owner_slots: BTreeMap<usize, owner_receipt::BoundOwnerResultSlot<'ctx>>,
    projected_producer: Option<owner_receipt::ProjectedProducer<'ctx, 'module>>,
    projected_callers: owner_receipt::ProjectedBodyRoutes<'ctx, 'module>,
    // A constructed aggregate's extractvalue is not the original pointer
    // SSA instruction. Keep exact producer places for allocator provenance.
    selected_return_places: HashMap<(StructValue<'ctx>, usize), PointerValue<'ctx>>,
    regional_receiving_pairs: &'module [(wosy_syntax::ByteSpan, usize, usize, Vec<crate::scalar::ScalarStructFieldId>)],
    regional_borrowed_pairs: &'module [(wosy_syntax::ByteSpan, crate::scalar::ReferenceBindingId, usize, Vec<crate::scalar::ScalarStructFieldId>)],
    runtime_array_owners: BTreeMap<String, bool>,
    assignment_array_receipts: HashMap<(u32, u32, usize), bool>,
    assignment_checked_receipts: HashMap<(u32, u32, usize), Option<inkwell::values::IntValue<'ctx>>>,
    projected_previous_borrowed: BTreeSet<(u32, u32)>,
    runtime_array_allocations: BTreeMap<String, bool>,
    runtime_array_live: BTreeMap<String, PointerValue<'ctx>>,
    mutable_runtime_allocations: BTreeSet<(u32, u32)>,
    invalidations: BTreeMap<
        (u32, u32),
        (
            CoreOperationId,
            Vec<InvalidationCandidate>,
            InvalidationInputs,
        ),
    >,
    automatic_return_result_owners: BTreeMap<String, ScalarAutomaticReturnResult>,
    globals: &'module GlobalNames<'ctx, 'module>,
    all_globals: &'module BTreeMap<String, GlobalStorage<'ctx>>,
    module_nominal_lifetimes: Vec<(GlobalValue<'ctx>, ScalarType, bool)>,
    unit_values: &'module BTreeSet<&'module str>,
    project_names: Option<&'module ProjectNames<'ctx, 'module>>,
    structs: &'module [&'module ScalarStruct],
    layouts: &'module crate::scalar::layout::ScalarLayoutIndex<'module>,
    target_layout: ScalarTargetLayout,
    next_literal: usize,
    next_block: usize,
}

#[derive(Clone, Copy)]
enum CheckedCallOwner {
    Fresh,
    Borrowed,
    Mixed,
}

#[derive(Clone, Copy)]
enum CheckedAssignmentOwner {
    Local,
    External,
    Borrowed,
}

fn mutable_runtime_allocations(reference_cfg: &ScalarReferenceCfg) -> BTreeSet<(u32, u32)> {
    let mut result = BTreeSet::new();
    for point in &reference_cfg.points {
        match &point.kind {
            CfgPointKind::Assign { target, .. } if target.projections.is_empty() => {
                result.insert((target.declaration_span.start, target.declaration_span.end));
            }
            CfgPointKind::Release {
                target: ReleaseTarget::Checked { candidates, .. },
            }
            | CfgPointKind::Invalidate { candidates, .. } => {
                for candidate in candidates {
                    result.insert((
                        candidate.place.declaration_span.start,
                        candidate.place.declaration_span.end,
                    ));
                }
            }
            _ => {}
        }
    }
    result
}

fn resolved_invalidations(
    reference_cfg: &ScalarReferenceCfg,
) -> Result<
    BTreeMap<
        (u32, u32),
        (
            CoreOperationId,
            Vec<InvalidationCandidate>,
            InvalidationInputs,
        ),
    >,
    String,
> {
    let mut events = BTreeMap::new();
    for point in &reference_cfg.points {
        let (operation, candidates, inputs) = match &point.kind {
            CfgPointKind::Invalidate {
                operation,
                candidates,
                inputs,
                ..
            } => (*operation, candidates, inputs.clone()),
            CfgPointKind::Release {
                target: ReleaseTarget::Checked { candidates, .. },
            } => (CoreOperationId::Free, candidates, InvalidationInputs::Free),
            _ => continue,
        };
        if !reference_cfg.points.iter().any(|call| {
            call.source_span == point.source_span && matches!(&call.kind,
                CfgPointKind::Call { target: ResolvedCallTarget::Core(target), .. } if *target == operation)
        }) {
            return Err("core invalidation lacks a resolved call target".to_owned());
        }
        if candidates.is_empty() {
            return Err("core invalidation lacks a resolved allocation place".to_owned());
        }
        let range = point.source_span.range;
        events.insert(
            (range.start, range.end),
            (operation, candidates.clone(), inputs),
        );
    }
    Ok(events)
}

#[derive(Clone, Copy)]
enum RuntimeArrayResultProvenance {
    LocalOwner,
    ParameterAlias,
    FixedWidening,
    FreshCall,
}

impl RuntimeArrayResultProvenance {
    fn owns(self) -> bool {
        matches!(self, Self::LocalOwner | Self::FreshCall)
    }
}

#[derive(Clone)]
struct RuntimeArrayAssignmentProvenance {
    result: RuntimeArrayResultProvenance,
    source_name: Option<String>,
}

#[derive(Clone, Copy)]
struct ProjectCallScope<'a> {
    module: &'a ScalarModule,
    modules: &'a [&'a ScalarModule],
}

struct LlvmExternIdentity {
    internal_name: String,
    import_module: String,
    import_name: String,
    signature: ScalarType,
}

const CORE_GLOBAL_REGION_SYMBOL: &str = "__wosy_global_storage_region";
const CORE_ALLOC_SYMBOL: &str = "__wosy_core_alloc";
const CORE_FREE_SYMBOL: &str = "__wosy_core_free";
const CORE_SYSTEM_PANIC_SYMBOL: &str = "__wosy_core_system_panic";

fn declare_core_runtime<'ctx>(context: &'ctx Context, module: &Module<'ctx>) {
    let pointer = context.ptr_type(AddressSpace::default());
    let u64_type = context.i64_type();
    // Independent emission paths need the same ABI. Re-registering a name
    // makes LLVM emit a renamed, unused declaration rather than reusing it.
    for (name, signature) in [
        (CORE_ALLOC_SYMBOL, pointer.fn_type(&[u64_type.into(), u64_type.into()], false)),
        (CORE_FREE_SYMBOL, context.void_type().fn_type(&[pointer.into()], false)),
        (CORE_SYSTEM_PANIC_SYMBOL, context.void_type().fn_type(&[], false)),
    ] {
        if module.get_function(name).is_none() {
            module.add_function(name, signature, None);
        }
    }
}

/// Source and identity of a policy module from the project's resolved `std`.
pub struct StdlibPolicySource {
    pub identity: wosy_syntax::SourceIdentity,
    pub text: String,
    pub comment_categories: Vec<String>,
    pub used: std::sync::atomic::AtomicBool,
}

#[derive(Clone, Copy, Default)]
pub struct ResolvedStdlibPolicies<'a> {
    pub checked_access: Option<&'a StdlibPolicySource>,
    pub integer_modes: Option<&'a StdlibPolicySource>,
}

#[derive(Clone, Copy)]
enum PartitionMetadata<'a> {
    Full,
    ResolvedFull(ResolvedStdlibPolicies<'a>),
    ExternsOnly,
    VerifiedPolicyText,
    CliExternsOnly(ResolvedStdlibPolicies<'a>),
}

impl<'a> PartitionMetadata<'a> {
    fn nested_text(self) -> Self {
        match self {
            // Policy implementations must use the mechanical primitives, not
            // recursively dispatch into their own surface lowering.
            Self::ResolvedFull(_) | Self::VerifiedPolicyText => Self::VerifiedPolicyText,
            Self::CliExternsOnly(_) => Self::CliExternsOnly(ResolvedStdlibPolicies::default()),
            _ => Self::ExternsOnly,
        }
    }

    fn checked_access(self) -> Option<&'a StdlibPolicySource> {
        match self {
            Self::ResolvedFull(policies) | Self::CliExternsOnly(policies) => policies.checked_access,
            Self::VerifiedPolicyText => None,
            _ => {
                #[cfg(test)]
                return Some(test_stdlib_policies().0);
                #[cfg(not(test))]
                None
            }
        }
    }

    fn integer_modes(self) -> Option<&'a StdlibPolicySource> {
        match self {
            Self::ResolvedFull(policies) | Self::CliExternsOnly(policies) => policies.integer_modes,
            Self::VerifiedPolicyText => None,
            _ => {
                #[cfg(test)]
                return Some(test_stdlib_policies().1);
                #[cfg(not(test))]
                None
            }
        }
    }
}

// Raw emitter unit tests have no project/package loader. Give them explicit
// source fixtures without shipping a production fallback.
#[cfg(test)]
fn test_stdlib_policies() -> (&'static StdlibPolicySource, &'static StdlibPolicySource) {
    static SOURCES: std::sync::OnceLock<(StdlibPolicySource, StdlibPolicySource)> =
        std::sync::OnceLock::new();
    let (checked, integers) = SOURCES.get_or_init(|| {
        let fixture = |path: &str, text: &str| StdlibPolicySource {
            identity: wosy_syntax::SourceIdentity::new(
                "wosy-toolchain".into(), "stdlib".into(), path.into(),
                env!("CARGO_PKG_VERSION").into(),
            ),
            text: text.to_owned(),
            comment_categories: Vec::new(),
            used: std::sync::atomic::AtomicBool::new(false),
        };
        (
            fixture("src/checked_access.w", include_str!("../../../stdlib/src/checked_access.w")),
            fixture("src/integer_modes.w", include_str!("../../../stdlib/src/integer_modes.w")),
        )
    });
    (checked, integers)
}

pub fn emit_scalar_llvm(validation: &ScalarValidation) -> Result<LlvmPartition, String> {
    emit_scalar_llvm_with_metadata(validation, PartitionMetadata::Full)
}

fn emit_scalar_llvm_with_metadata(
    validation: &ScalarValidation,
    metadata: PartitionMetadata<'_>,
) -> Result<LlvmPartition, String> {
    if !validation.diagnostics.is_empty() {
        return Err("cannot emit LLVM for an invalid scalar program".into());
    }
    let prepared = crate::scalar::PreparedProgram::rebuild_raw(&validation.program)?;
    let program = prepared.program();
    emit_single_module_llvm(
        &program.source,
        &program.items,
        &crate::scalar::InferredModuleStorage::new(),
        prepared.initialization_region(),
        &program.structs,
        &program.layouts,
        program.target_layout,
        GenericInitializerInput::RawStandalone(&prepared),
        &|reservations| prepared.aggregate(reservations),
        &|_, _, function| Some(&function.reference_cfg),
        metadata,
        &[],
    )
}

pub fn emit_scalar_build_single_module_llvm(
    validation: &ScalarBuildValidation<'_>,
) -> Result<LlvmPartition, String> {
    emit_scalar_build_single_module_with_metadata(validation, PartitionMetadata::Full, &[])
}

pub fn emit_scalar_build_single_module_llvm_text(
    validation: &ScalarBuildValidation<'_>,
) -> Result<String, String> {
    Ok(emit_scalar_build_single_module_artifact_llvm(validation)?.into_text())
}

pub fn emit_scalar_build_single_module_artifact_llvm(
    validation: &ScalarBuildValidation<'_>,
) -> Result<LlvmPartition, String> {
    emit_scalar_build_single_module_with_metadata(validation, PartitionMetadata::ExternsOnly, &[])
}

struct WasmRootExport<'a> {
    label: &'a str,
    symbol: String,
    signature: &'a ScalarType,
}

pub fn emit_scalar_build_wasm_root_exports_llvm_text(
    validation: &ScalarBuildValidation<'_>,
    root: &wosy_syntax::SourceIdentity,
    requested: &BTreeMap<String, String>,
) -> Result<String, String> {
    Ok(emit_scalar_build_wasm_root_exports_artifact_llvm(validation, root, requested)?.into_text())
}

pub fn emit_scalar_build_wasm_root_exports_artifact_llvm(
    validation: &ScalarBuildValidation<'_>,
    root: &wosy_syntax::SourceIdentity,
    requested: &BTreeMap<String, String>,
) -> Result<LlvmPartition, String> {
    emit_scalar_build_wasm_root_exports_with_metadata(validation, root, requested, PartitionMetadata::ExternsOnly)
}

#[doc(hidden)]
pub fn emit_scalar_build_cli_artifact_llvm(
    validation: &ScalarBuildValidation<'_>,
    singleton: bool,
    root_exports: Option<(&wosy_syntax::SourceIdentity, &BTreeMap<String, String>)>,
    stdlib: ResolvedStdlibPolicies<'_>,
) -> Result<LlvmPartition, String> {
    let metadata = PartitionMetadata::CliExternsOnly(stdlib);
    if let Some((root, requested)) = root_exports {
        emit_scalar_build_wasm_root_exports_with_metadata(validation, root, requested, metadata)
    } else if singleton {
        emit_scalar_build_single_module_with_metadata(validation, metadata, &[])
    } else {
        emit_scalar_build_project_with_policy(validation, EmissionPolicy::Prepared, metadata, &[])
    }
}

fn emit_scalar_build_wasm_root_exports_with_metadata(
    validation: &ScalarBuildValidation<'_>,
    root: &wosy_syntax::SourceIdentity,
    requested: &BTreeMap<String, String>,
    metadata: PartitionMetadata<'_>,
) -> Result<LlvmPartition, String> {
    let prepared = validation.prepared();
    let singleton = prepared.project().modules.len() == 1;
    let exports = prepare_wasm_root_export_rows(prepared, root, requested, singleton)?;
    if singleton {
        emit_scalar_build_single_module_with_metadata(validation, metadata, &exports)
    } else {
        emit_scalar_build_project_with_policy(
            validation, EmissionPolicy::Prepared, metadata, &exports,
        )
    }
}

fn prepare_wasm_root_export_rows<'a>(
    prepared: &'a crate::PreparedScalarProject,
    root: &wosy_syntax::SourceIdentity,
    requested: &'a BTreeMap<String, String>,
    unqualified_symbols: bool,
) -> Result<Vec<WasmRootExport<'a>>, String> {
    let modules = &prepared.project().modules;
    let root_module = modules.iter().find(|module| &module.source == root)
        .ok_or_else(|| format!("missing selected Wasm export root {}", root.path))?;
    if root_module.target_layout != ScalarTargetLayout::WASM32 {
        return Err("Wasm root exports require a Wasm artifact".into());
    }
    let direct = |ty: &ScalarType| matches!(
        ty, ScalarType::I32 | ScalarType::U32 | ScalarType::I64 | ScalarType::U64
            | ScalarType::F32 | ScalarType::F64
    );
    let mut root_functions = requested
        .values()
        .map(|name| (name.as_str(), None))
        .collect::<BTreeMap<_, _>>();
    for item in &root_module.items {
        if let ScalarItem::Function(function) = item {
            if let Some(entry) = root_functions.get_mut(function.name.as_str()) {
                match entry {
                    Some((_, ambiguous)) => *ambiguous = true,
                    None => *entry = Some((function, false)),
                }
            }
        }
    }
    let mut exports = Vec::with_capacity(requested.len());
    for (label, authored) in requested {
        let mut bytes = label.bytes();
        if !bytes.next().is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
            || !bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_')
            || matches!(label.as_str(), "main" | "_start" | "memory")
            || label.starts_with("__") || label.starts_with("wosy_")
        {
            return Err(format!("invalid or reserved Wasm root export label {label:?}"));
        }
        let (function, ambiguous) = root_functions[authored.as_str()].ok_or_else(|| {
            format!("Wasm root export {label:?} names no root function {authored:?}")
        })?;
        if ambiguous || !function.generic_parameters.is_empty()
            || !function.overload_arms.is_empty()
        {
            return Err(format!("Wasm root export {label:?} needs an unambiguous concrete declaration"));
        }
        let ScalarType::Callable { outputs, parameters } = &function.signature else {
            return Err(format!("Wasm root export {label:?} is not callable"));
        };
        if !parameters.iter().all(direct) || !match outputs.outputs.as_slice() {
            [] => true,
            [output] => output.ty == ScalarType::Unit || direct(&output.ty),
            _ => false,
        } {
            return Err(format!("Wasm root export {label:?} needs only direct scalar ABI values"));
        }
        exports.push(WasmRootExport {
            label,
            symbol: if unqualified_symbols { authored.clone() } else { project_function_name(root, authored) },
            signature: &function.signature,
        });
    }
    Ok(exports)
}

fn emit_wasm_root_export_wrappers<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    functions: &BTreeMap<String, FunctionValue<'ctx>>,
    exports: &[WasmRootExport<'_>],
) -> Result<(), String> {
    for export in exports {
        let implementation = functions.get(&export.symbol).copied().ok_or_else(|| {
            format!("missing emitted implementation of Wasm root export {:?}", export.label)
        })?;
        let expected = function_type(context, export.signature, ScalarTargetLayout::WASM32)?;
        if implementation.get_type() != expected || implementation.get_call_conventions() != 0 {
            return Err(format!("Wasm root export {:?} has a non-direct ABI", export.label));
        }
        if module.get_global(export.label).is_some()
            || (export.label != export.symbol && module.get_function(export.label).is_some())
        {
            return Err(format!("Wasm root export {:?} collides with an emitted symbol", export.label));
        }
    }
    if exports.is_empty() {
        return Ok(());
    }
    let builder = context.create_builder();
    for export in exports {
        if export.label == export.symbol {
            continue;
        }
        let implementation = functions[&export.symbol];
        let wrapper = module.add_function(export.label, implementation.get_type(), Some(Linkage::External));
        builder.position_at_end(context.append_basic_block(wrapper, "entry"));
        let arguments = wrapper.get_param_iter().map(Into::into).collect::<Vec<BasicMetadataValueEnum<'ctx>>>();
        let call = builder.build_call(implementation, &arguments, "root_export_call")
            .map_err(builder_error)?;
        let result = call.try_as_basic_value().basic();
        builder.build_return(result.as_ref().map(|v| v as &dyn inkwell::values::BasicValue))
            .map_err(builder_error)?;
    }
    Ok(())
}

fn emit_scalar_build_single_module_with_metadata(
    validation: &ScalarBuildValidation<'_>,
    metadata: PartitionMetadata<'_>,
    exports: &[WasmRootExport<'_>],
) -> Result<LlvmPartition, String> {
    if !validation.diagnostics().is_empty() {
        return Err("cannot emit LLVM for an invalid scalar program".into());
    }
    let prepared = validation.prepared();
    let modules = &prepared.project().modules;
    let [module] = modules.as_slice() else {
        return Err(format!(
            "single-module LLVM emission requires exactly one prepared module, found {}",
            modules.len()
        ));
    };
    let initialization_region = prepared.initialization_region(0).ok_or_else(|| {
        format!(
            "internal error: missing module initialization region for {:?} (module 0)",
            module.source,
        )
    })?;
    emit_single_module_llvm(
        &module.source,
        &module.items,
        &module.inferred_storage,
        initialization_region,
        &module.structs,
        &module.layouts,
        module.target_layout,
        GenericInitializerInput::PreparedRows(prepared, validation),
        &|reservations| validation.aggregate(reservations),
        &|item, arm, _| validation.reference_cfg(0, item, arm),
        metadata,
        exports,
    )
}

/// Set the target's pointer size and ABI alignment before constructing any
/// loads or stores: LLVM's default is a 64-bit pointer even on a WASM host
/// interface. Other target-machine choices belong to the artifact builder.
fn configure_pointer_layout(module: &Module<'_>, target: ScalarTargetLayout) -> Result<(), String> {
    let layout = match target {
        ScalarTargetLayout::WASM32 => "e-p:32:32-i64:64-i128:128",
        ScalarTargetLayout::NATIVE64 => "e-p:64:64-i64:64-i128:128",
        _ => return Err(format!("unsupported LLVM target layout {target:?}")),
    };
    let data = inkwell::targets::TargetData::create(layout);
    module.set_data_layout(&data.get_data_layout());
    Ok(())
}

fn emit_single_module_llvm<'a>(
    source: &'a wosy_syntax::SourceIdentity,
    items: &'a [ScalarItem],
    inferred_storage: &'a crate::scalar::InferredModuleStorage,
    initialization_region: &'a ModuleInitializationRegion,
    structs: &[ScalarStruct],
    layouts: &ScalarTargetLayouts,
    target_layout: ScalarTargetLayout,
    generic_input: GenericInitializerInput<'a>,
    close_aggregates: &dyn Fn(&crate::scalar::AggregateReservations) -> Result<crate::scalar::ClosedAggregates, String>,
    reference_cfg: &dyn Fn(
        usize,
        Option<usize>,
        &'a ScalarFunction,
    ) -> Option<&'a ScalarReferenceCfg>,
    metadata: PartitionMetadata<'_>,
    exports: &[WasmRootExport<'_>],
) -> Result<LlvmPartition, String> {
    let prepared_render = generic_input.prepared_render();
    let uses_owned_capture_runtime = generic_input.uses_owned_capture_runtime();
    let no_local_promotions = closure_cells::CapturePromotionIndex::default();
    let initializer_nodes = Some(initialization_region.bind_call_nodes(items)?);
    let require_cfg = |item_ordinal, arm_index, function: &'a ScalarFunction| {
        reference_cfg(item_ordinal, arm_index, function).ok_or_else(|| {
            let span = function.span;
            format!(
                "internal error: missing reference CFG for {} in {source:?} at {}..{} (module 0, item {item_ordinal}, arm {arm_index:?})",
                function.name, span.start, span.end,
            )
        })
    };
    let context = Context::create();
    let module = ManuallyDrop::new(context.create_module(&source.path));
    configure_pointer_layout(&module, target_layout)?;
    let builder = context.create_builder();
    let layouts = crate::scalar::layout::ScalarLayoutIndex::program(layouts);
    let structs = structs.iter().collect::<Vec<_>>();
    let inline_results = InlineResultShapes::new(&structs);
    let mut globals = BTreeMap::new();
    for (name, (_, ty)) in inferred_storage {
        if let Some(storage) = declare_inferred_global(&context, &module, name, ty, &layouts, target_layout)? {
            globals.insert(name.clone(), storage);
        }
    }
    for item in items {
        if let ScalarItem::Binding(binding) = item {
            for (name, ty) in binding_receivers(binding).iter() {
                if *ty == ScalarType::Unit {
                    continue;
                }
                let (llvm_ty, alignment) = if has_module_nominal_storage(binding) {
                    (context.ptr_type(AddressSpace::default()).into(), Some(target_layout.pointer_alignment))
                } else {
                    storage_type_and_alignment(&context, ty, &layouts, target_layout)?
                };
                let global = module.add_global(llvm_ty, None, name);
                if let Some(alignment) = storage_alignment(alignment)? {
                    global.set_alignment(alignment);
                }
                global.set_linkage(Linkage::Internal);
                global.set_initializer(&llvm_ty.const_zero());
                globals.insert(name.clone(), (global, ty.clone()));
            }
        }
    }
    let mut signatures = items
        .iter()
        .filter_map(|item| match item {
            ScalarItem::Binding(binding) => {
                Some((binding.name.clone(), binding.declared_type.clone()))
            }
            ScalarItem::Function(function) => {
                Some((function.name.clone(), function.signature.clone()))
            }
            ScalarItem::Namespace(_) | ScalarItem::Extern(_) | ScalarItem::Executable(_) => None,
        })
        .collect::<BTreeMap<_, _>>();
    let mut externs = Vec::new();
    let mut functions = BTreeMap::new();
    let mut call_targets = BTreeMap::new();
    let mut initializer_symbols = InitializerSymbols::default();
    let mut definitions = Vec::new();
    for (item_ordinal, item) in items.iter().enumerate() {
        if prepared_render {
            if let ScalarItem::Binding(binding) = item {
                initializer_symbols.callable_binding(source, binding);
            }
        }
        let ScalarItem::Function(function) = item else {
            continue;
        };
        initializer_symbols.function(source, function, function.name.clone());
        if !function.generic_parameters.is_empty() || !function.overload_arms.is_empty() {
            continue;
        }
        let cfg = require_cfg(item_ordinal, None, function)?;
        definitions.push((function, cfg, function.name.as_str(), item_ordinal, None));
    }
    let ordinary_count = definitions.len();
    let mut ordinary_reservations = generic_specializations(
        std::iter::once((0, source, items, initialization_region)),
        |_, name| name.to_owned(),
        prepared_render,
    )?;
    let mut prepared_overloads = prepared_initializer_overloads(
        initializer_nodes
            .iter()
            .filter(|_| prepared_render)
            .map(|_| initialization_region),
        &initializer_symbols,
    )?;
    if !prepared_render {
        collect_body_overload_reservations(
            generic_input,
            0,
            items,
            initialization_region,
            &initializer_symbols,
            &mut prepared_overloads,
        )?;
    }
    let mut overload_reservations = BTreeMap::from([(0, selected_overload_specializations(
        items,
        str::to_owned,
        prepared_overloads.remove(source).into_iter().flatten(),
    ))]);
    if let GenericInitializerInput::PreparedRows(_, build) = generic_input {
        reserve_checked_body_generics(
            build, &[(0, source, items)], &mut ordinary_reservations, &mut overload_reservations, |_, name| name.to_owned(),
        )?;
    }
    let specializations = ordinary_reservations.remove(&0).expect("single module has a specialization set");
    let overloads = overload_reservations.remove(&0).expect("single module has an overload set");
    let mut reservations = crate::scalar::AggregateReservations::default();
    reservations.modules.push(0);
    for &(_, _, _, item, arm) in &definitions {
        reservations.bodies.insert((0, item, arm), true);
    }
    for specialization in specializations.values().chain(overloads.values()) {
        reservations.bodies.insert((0, specialization.item_ordinal, specialization.arm_index), matches!(specialization.function, Cow::Borrowed(_)));
    }
    let aggregates = close_aggregates(&reservations)?;
    for &(function, cfg, _, item_ordinal, _) in &definitions {
        let value = module.add_function(
            &function.name,
            aggregate_transfer::definition_type(
                &context,
                function,
                cfg,
                target_layout,
                &inline_results,
                &layouts,
                aggregates.body(0, item_ordinal, None),
            )?,
            aggregate_transfer::linkage(aggregates.body(0, item_ordinal, None)),
        );
        for (index, name) in function.parameters.iter().enumerate() {
            if let Some(parameter) = value.get_nth_param(index as u32) {
                parameter.set_name(name);
            }
        }
        functions.insert(function.name.clone(), value);
        call_targets.insert(function.name.clone(), function.name.clone());
    }
    let mut substitutions_by_symbol = BTreeMap::new();
    for (
        lookup,
        LlvmSpecialization {
            function,
            name,
            template,
            item_ordinal,
            arm_index,
            substitutions,
        },
    ) in specializations.iter().chain(&overloads)
    {
        let cfg = require_cfg(*item_ordinal, *arm_index, template)?;
        let value = module.add_function(
            name,
            aggregate_transfer::definition_type(&context, function, cfg, target_layout, &inline_results, &layouts, aggregates.body(0, *item_ordinal, *arm_index))?,
            aggregate_transfer::linkage(aggregates.body(0, *item_ordinal, *arm_index)),
        );
        for (index, parameter) in function.parameters.iter().enumerate() {
            if let Some(argument) = value.get_nth_param(index as u32) {
                argument.set_name(parameter);
            }
        }
        substitutions_by_symbol.insert(name.clone(), substitutions.clone());
        call_targets.insert(lookup.clone(), name.clone());
        signatures.insert(name.clone(), function.signature.clone());
        functions.insert(name.clone(), value);
        definitions.push((
            function.as_ref(),
            cfg,
            name.as_str(),
            *item_ordinal,
            *arm_index,
        ));
    }
    for item in items {
        if let ScalarItem::Extern(extern_decl) = item {
            for function in &extern_decl.functions {
                let key = format!("{}.{}", extern_decl.binding, function.name);
                let crate::scalar::ScalarExternModule::Valid(import_module) =
                    &extern_decl.actual_module
                else {
                    continue;
                };
                let identity = llvm_extern_identity(
                    source,
                    &extern_decl.binding,
                    import_module,
                    &function.name,
                    &function.signature,
                );
                let value = module.add_function(
                    &identity.internal_name,
                    function_type(&context, &function.signature, target_layout)?,
                    None,
                );
                if prepared_render {
                    initializer_symbols.external(
                        source,
                        function.name_span,
                        &identity.internal_name,
                    );
                }
                call_targets.insert(key, identity.internal_name.clone());
                signatures.insert(identity.internal_name.clone(), function.signature.clone());
                functions.insert(identity.internal_name.clone(), value);
                externs.push(identity);
            }
        }
    }
    functions.insert(
        "main".into(),
        module.add_function("main", context.i32_type().fn_type(&[], false), None),
    );
    let mut runtime_array_results = BTreeMap::new();
    let mut dynamic_owner_outputs = BTreeMap::new();
    for (item_ordinal, item) in items.iter().enumerate() {
        let ScalarItem::Function(function) = item else {
            continue;
        };
        if let Some(target) = call_targets.get(&function.name) {
            let cfg = require_cfg(item_ordinal, None, function)?;
            insert_function_result_provenance(
                &mut runtime_array_results,
                &mut dynamic_owner_outputs,
                target,
                function,
                cfg,
            );
        }
    }
    for &(function, _, _, item, _) in &definitions[..ordinary_count] {
        if aggregates.body(0, item, None).is_some_and(|plan| plan.dependent_checked_backing.is_some()) {
            let owners = dynamic_owner_outputs.get_mut(&function.name)
                .ok_or("missing proved dependent result ownership convention")?;
            owners.dynamic.insert(0);
            owners.checked.insert(0, ownership::CallableOutputOwner::Dynamic);
        }
    }
    for &(function, cfg, name, _, _) in &definitions[ordinary_count..] {
        insert_function_result_provenance(
            &mut runtime_array_results,
            &mut dynamic_owner_outputs,
            name,
            function,
            cfg,
        );
    }
    let names = ModuleNames {
        globals: GlobalNames(
            globals
                .iter()
                .map(|(name, global)| (name.as_str(), global))
                .collect(),
            items.iter().filter_map(|item| match item {
                ScalarItem::Binding(binding) if is_fallible_global_runtime_array(binding) =>
                    globals.get(&binding.name).map(|(global, _)| global.as_pointer_value()),
                _ => None,
            }).collect(),
            items.iter().filter_map(|item| match item {
                ScalarItem::Binding(binding) if has_module_nominal_storage(binding) =>
                    globals.get(&binding.name).map(|(global, _)| global.as_pointer_value()),
                _ => None,
            }).collect(),
        ),
        unit_values: unit_values(items).into_iter()
            .chain(inferred_storage.iter().filter_map(|(name, (_, ty))|
                (*ty == ScalarType::Unit).then_some(name.as_str())))
            .collect(),
        members: BTreeMap::new(),
        namespaces: BTreeMap::new(),
        externs: BTreeMap::new(),
    };
    for (function, cfg, name, item, arm) in definitions {
        let nodes = generic_input.bind_body(0, item, arm, &function.body)?;
        let lexical = nodes.as_ref().filter(|nodes| !nodes.lexical_constructions().is_empty())
            .map(|nodes| closure_cells::LexicalReservation {
                context: &context, llvm: &module, source, generic_input: &generic_input,
                module: 0, owner: closure_cells::LexicalReservationOwner::Body { item, arm }, structs: &structs, layouts: &layouts, target: target_layout,
                substitutions: substitutions_by_symbol.get(name),
            }.reserve(name, nodes.lexical_constructions()))
            .transpose()?;
        emit_function(
            prepared_render,
            aggregates.body(0, item, arm),
            &context,
            &builder,
            &functions,
            &call_targets,
            &signatures,
            &runtime_array_results,
            &dynamic_owner_outputs,
            &globals,
            function.into(),
            substitutions_by_symbol.get(name),
            cfg,
            nodes.as_ref(),
            None,
            lexical.as_ref().map(|prepared| &prepared.entries),
            uses_owned_capture_runtime.then(|| (
                lexical.as_ref().map_or(&no_local_promotions, |prepared| &prepared.promotions), source,
            )),
            &initializer_symbols,
            name,
            &names,
            &module,
            &structs,
            &layouts,
            target_layout,
        )?;
        if let Some(prepared) = lexical {
            for child in &prepared.bodies {
                let child_name = child.input.entry.get_name().to_str().map_err(|error| error.to_string())?;
                emit_function(
                    prepared_render,
                    None,
                    &context,
                    &builder,
                    &functions,
                    &call_targets,
                    &signatures,
                    &runtime_array_results,
                    &dynamic_owner_outputs,
                    &globals,
                    child.occurrence.into(),
                    substitutions_by_symbol.get(name),
                    child.cfg,
                    Some(&child.nodes),
                    Some(&child.input),
                    Some(&child.entries),
                    uses_owned_capture_runtime.then_some((&prepared.promotions, source)),
                    &initializer_symbols,
                    child_name,
                    &names,
                    &module,
                    &structs,
                    &layouts,
                    target_layout,
                )?;
            }
        }
    }
    let startup = initializer_nodes.as_ref().filter(|nodes| !nodes.lexical_constructions().is_empty())
        .map(|nodes| closure_cells::LexicalReservation {
            context: &context, llvm: &module, source, generic_input: &generic_input,
            module: 0, owner: closure_cells::LexicalReservationOwner::Initializer,
            structs: &structs, layouts: &layouts, target: target_layout,
            substitutions: None,
        }.reserve("main", nodes.lexical_constructions()))
        .transpose()?;
    if let Some(prepared) = &startup {
        for child in &prepared.bodies {
            let entry = child.input.entry.get_name().to_str().map_err(|error| error.to_string())?;
            emit_function(
                prepared_render, None, &context, &builder, &functions, &call_targets,
                &signatures, &runtime_array_results, &dynamic_owner_outputs, &globals,
                child.occurrence.into(), None, child.cfg, Some(&child.nodes), Some(&child.input),
                Some(&child.entries),
                uses_owned_capture_runtime.then_some((&prepared.promotions, source)),
                &initializer_symbols, entry, &names, &module, &structs, &layouts, target_layout,
            )?;
        }
    }
    emit_main(
        prepared_render,
        !exports.is_empty(),
        uses_owned_capture_runtime.then(|| (
            startup.as_ref().map_or(&no_local_promotions, |prepared| &prepared.promotions), source,
        )),
        startup.as_ref().map(|prepared| &prepared.entries),
        aggregates.initializer(source),
        &context,
        &builder,
        &functions,
        &call_targets,
        &signatures,
        &runtime_array_results,
        &dynamic_owner_outputs,
        &globals,
        &names,
        items,
        initialization_region,
        initializer_nodes.as_ref(),
        &initializer_symbols,
        &module,
        &structs,
        &layouts,
        target_layout,
    )?;
    if !exports.is_empty() {
        emit_wasm_root_export_wrappers(&context, &module, &functions, exports)?;
    }
    link_checked_access_stdlib(&context, &module, target_layout, metadata)?;
    integer_modes::link(&context, &module, target_layout, metadata)?;
    if prepared_render {
        exclusive_alias::annotate(&context, &module, &functions, &signatures)?;
    }
    finish_partition(
        ManuallyDrop::into_inner(module),
        source.path.clone(),
        &functions,
        &signatures,
        &externs,
        metadata,
    )
}

pub fn emit_scalar_project_llvm(
    validation: &ScalarProjectValidation,
) -> Result<LlvmPartition, String> {
    if !validation.diagnostics.is_empty() {
        return Err("cannot emit LLVM for an invalid scalar project".into());
    }
    let prepared = crate::PreparedScalarProject::new(validation.project.clone())
        .map_err(|_| "cannot emit LLVM for an invalid scalar project".to_owned())?;
    let build = crate::analyze_scalar_build(&prepared);
    emit_scalar_build_project_with_policy(
        &build,
        EmissionPolicy::RawCompatibility,
        PartitionMetadata::Full,
        &[],
    )
}

pub fn emit_scalar_build_project_llvm(
    validation: &ScalarBuildValidation<'_>,
) -> Result<LlvmPartition, String> {
    emit_scalar_build_project_with_policy(
        validation,
        EmissionPolicy::Prepared,
        PartitionMetadata::Full,
        &[],
    )
}

/// Emit verified project IR and metadata with the standard-library policies
/// already resolved by the caller. No bundled fallback is used.
pub fn emit_scalar_build_project_llvm_with_stdlib(
    validation: &ScalarBuildValidation<'_>,
    stdlib: ResolvedStdlibPolicies<'_>,
) -> Result<LlvmPartition, String> {
    emit_scalar_build_project_with_policy(
        validation,
        EmissionPolicy::Prepared,
        PartitionMetadata::ResolvedFull(stdlib),
        &[],
    )
}

pub fn emit_scalar_build_project_llvm_text(
    validation: &ScalarBuildValidation<'_>,
) -> Result<String, String> {
    Ok(emit_scalar_build_project_artifact_llvm(validation)?.into_text())
}

pub fn emit_scalar_build_project_artifact_llvm(
    validation: &ScalarBuildValidation<'_>,
) -> Result<LlvmPartition, String> {
    emit_scalar_build_project_with_policy(
        validation,
        EmissionPolicy::Prepared,
        PartitionMetadata::ExternsOnly,
        &[],
    )
}

fn emit_scalar_build_project_with_policy(
    validation: &ScalarBuildValidation<'_>,
    policy: EmissionPolicy,
    metadata: PartitionMetadata<'_>,
    exports: &[WasmRootExport<'_>],
) -> Result<LlvmPartition, String> {
    if !validation.diagnostics().is_empty() {
        return Err("cannot emit LLVM for an invalid scalar project".into());
    }
    let prepared = validation.prepared();
    emit_project_llvm(
        prepared.project(),
        &|module| prepared.initialization_region(module),
        match policy {
            EmissionPolicy::RawCompatibility => GenericInitializerInput::RawProject(prepared, validation),
            EmissionPolicy::Prepared => GenericInitializerInput::PreparedRows(prepared, validation),
        },
        &|reservations| validation.aggregate(reservations),
        &|module, item, arm, _| validation.reference_cfg(module, item, arm),
        match policy {
            EmissionPolicy::RawCompatibility => None,
            EmissionPolicy::Prepared => Some(validation),
        },
        metadata,
        exports,
    )
}

/// The old Build validator may consume an owned lexical-output fact
/// only when this same artifact lowering will install its exact backing
/// transport. Source location is a local adapter for the legacy CFG key.
fn prepared_lexical_origin_keys(
    prepared: &crate::PreparedScalarProject,
    rows: &[crate::scalar::PreparedTransportProducer<'_>],
) -> Result<HashSet<(wosy_syntax::SourceIdentity, wosy_syntax::ByteSpan, usize)>, String> {
    use crate::{SemanticExecutionAddress::Closure, SemanticLexicalRoot::Callable, SemanticLookup::Found};
    let mut keys = HashSet::new();
    for row in rows {
        // Generic capture analysis and startup use separate validation
        // contexts. Keep this bridge on the exact non-generic callable.
        if row.instance.is_some() || row.layout.projected_fields.is_empty() { continue; }
        let Closure { root: Callable(template), path } = row.scope else { continue; };
        let Some((&first, children)) = path.split_first() else {
            return Err("lexical backing transport does not identify its authored construction".into());
        };
        let Found(templates) = prepared.semantic_templates(&template.function).result else {
            return Err("missing exact prepared template for lexical output transport".into());
        };
        let body = templates.into_iter().find(|candidate| &candidate.id == template)
            .ok_or("missing selected template for lexical output transport")?.body;
        let Found(mut selected) = body.closure(first) else {
            return Err("missing exact prepared lexical output provider".into());
        };
        for &child in children {
            let Found(next) = selected.closure(child) else {
                return Err("missing prepared descendant for lexical output transport".into());
            };
            selected = next;
        }
        for site in &row.layout.projected_fields {
            if !keys.insert((body.provenance().clone(), selected.provenance, site.output())) {
                return Err("duplicate field output on one exact lexical provider".into());
            }
        }
    }
    Ok(keys)
}

/// Lower the authenticated result transport using the ordinary LLVM
/// partition emitter. The consumer, not the emitter, owns the derivation.
pub(crate) fn emit_prepared_owner_transport(
    prepared: &crate::PreparedScalarProject,
    transport: &crate::scalar::PreparedProjectedTransport<'_>,
    stdlib: ResolvedStdlibPolicies<'_>,
    root_exports: Option<(&wosy_syntax::SourceIdentity, &BTreeMap<String, String>)>,
) -> Result<LlvmPartition, String> {
    if !std::ptr::eq(prepared, transport.prepared()) {
        return Err("owner result transport belongs to another Prepare snapshot".into());
    }
    if let Some(finding) = transport.structural_diagnostics().first() {
        return Err(format!("{}: {}", finding.code, finding.message));
    }
    let rows = transport.rows().map_err(|issue| issue.to_string())?;
    let transported = prepared_lexical_origin_keys(prepared, &rows)?;
    let validation = &crate::scalar::analyze_scalar_build_for_owner_transport(prepared, &transported);
    if !validation.diagnostics().is_empty() {
        return Err(format!("cannot emit LLVM for an invalid prepared project: {:?}", validation.diagnostics()));
    }
    // The project emitter names even a singleton's checked definitions
    // by their project identity. The export wrapper must use that map.
    let exports = root_exports.map(|(root, requested)|
        prepare_wasm_root_export_rows(prepared, root, requested, false)).transpose()?.unwrap_or_default();
    let definitions = rows.into_iter().map(|row|
        owner_receipt::ProjectedProducerDefinition::from_prepared_row(prepared, row)).collect::<Vec<_>>();
    let definitions = definitions.iter().collect::<Vec<_>>();
    let exclusions = prepared_body_views(transport);
    emit_project_llvm_inner(
        prepared.project(), &|module| prepared.initialization_region(module),
        GenericInitializerInput::PreparedRows(prepared, validation),
        &|reservations| validation.aggregate(reservations),
        &|module, item, arm, _| validation.reference_cfg(module, item, arm),
        Some(validation), PartitionMetadata::CliExternsOnly(stdlib), &exports, &definitions, Some(&exclusions),
    )
}

fn emit_project_llvm<'a>(
    project: &'a ScalarProject,
    initialization_region: &dyn Fn(usize) -> Option<&'a ModuleInitializationRegion>,
    generic_input: GenericInitializerInput<'a>,
    close_aggregates: &dyn Fn(&crate::scalar::AggregateReservations) -> Result<crate::scalar::ClosedAggregates, String>,
    reference_cfg: &dyn Fn(
        usize,
        usize,
        Option<usize>,
        &'a ScalarFunction,
    ) -> Option<&'a ScalarReferenceCfg>,
    project_build: Option<&'a ScalarBuildValidation<'a>>,
    metadata: PartitionMetadata<'_>,
    exports: &[WasmRootExport<'_>],
) -> Result<LlvmPartition, String> {
    emit_project_llvm_inner(project, initialization_region, generic_input, close_aggregates, reference_cfg,
        project_build, metadata, exports, &[], None)
}

fn emit_project_llvm_inner<'a>(
    project: &'a ScalarProject,
    initialization_region: &dyn Fn(usize) -> Option<&'a ModuleInitializationRegion>,
    generic_input: GenericInitializerInput<'a>,
    close_aggregates: &dyn Fn(&crate::scalar::AggregateReservations) -> Result<crate::scalar::ClosedAggregates, String>,
    reference_cfg: &dyn Fn(
        usize,
        usize,
        Option<usize>,
        &'a ScalarFunction,
    ) -> Option<&'a ScalarReferenceCfg>,
    project_build: Option<&'a ScalarBuildValidation<'a>>,
    metadata: PartitionMetadata<'_>,
    exports: &[WasmRootExport<'_>],
    projected_definitions: &[&'a owner_receipt::ProjectedProducerDefinition<'a>],
    runtime_exclusions: Option<&'a PreparedBodyViews>,
) -> Result<LlvmPartition, String> {
    let mut projected = owner_receipt::ProjectedPartition::new(project, projected_definitions)?;
    let mut module_ordinals = HashMap::with_capacity(project.modules.len());
    for (ordinal, module) in project.modules.iter().enumerate() {
        module_ordinals.entry(&module.source).or_insert(ordinal);
    }
    let ordered_modules = project
        .initialization_order
        .iter()
        .map(|source| {
            module_ordinals
                .get(source)
                .map(|&ordinal| (ordinal, &project.modules[ordinal]))
                .ok_or_else(|| format!("missing module {}", source.path))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let modules = ordered_modules
        .iter()
        .map(|&(_, module)| module)
        .collect::<Vec<_>>();
    let regions = ordered_modules
        .iter()
        .map(|&(ordinal, module)| {
            initialization_region(ordinal).ok_or_else(|| {
                format!(
                    "internal error: missing module initialization region for {:?} (module {ordinal})",
                    module.source,
                )
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let prepared_render = generic_input.prepared_render();
    let uses_owned_capture_runtime = generic_input.uses_owned_capture_runtime();
    let no_local_promotions = closure_cells::CapturePromotionIndex::default();
    let initializer_nodes = Some(
        modules
            .iter()
            .zip(&regions)
            .map(|(module, region)| region.bind_call_nodes(&module.items))
            .collect::<Result<Vec<_>, _>>()?,
    );
    let require_cfg = |module_ordinal, item_ordinal, arm_index, function: &'a ScalarFunction| {
        reference_cfg(module_ordinal, item_ordinal, arm_index, function).ok_or_else(|| {
            let source = &project.modules[module_ordinal].source;
            let span = function.span;
            format!(
                "internal error: missing reference CFG for {} in {source:?} at {}..{} (module {module_ordinal}, item {item_ordinal}, arm {arm_index:?})",
                function.name, span.start, span.end,
            )
        })
    };
    let all_structs = modules
        .iter()
        .flat_map(|module| module.structs.iter())
        .collect::<Vec<_>>();
    let inline_results = InlineResultShapes::new(&all_structs);
    let layouts = crate::scalar::layout::ScalarLayoutIndex::project(&project.modules);
    let module_name = modules
        .first()
        .ok_or_else(|| "project has no reachable modules".to_owned())?
        .source
        .path
        .clone();
    let context = Context::create();
    let module = ManuallyDrop::new(context.create_module(&module_name));
    let builder = context.create_builder();
    let target_layout = project
        .modules
        .first()
        .ok_or_else(|| "project has no reachable modules".to_owned())?
        .target_layout;
    configure_pointer_layout(&module, target_layout)?;
    let mut globals = BTreeMap::new();
    let mut functions = BTreeMap::new();
    let mut signatures = BTreeMap::new();
    let mut externs = Vec::new();
    let mut call_targets = BTreeMap::new();
    let mut initializer_symbols = InitializerSymbols::default();
    enum Declaration<'a> {
        Ordinary(usize),
        Extern(LlvmExternIdentity, String, &'a ScalarType),
    }
    let mut declarations = Vec::new();
    let mut definitions = Vec::new();
    for &(module_ordinal, source_module) in &ordered_modules {
        for (name, (_, ty)) in &source_module.inferred_storage {
            let symbol = project_global_name(&source_module.source, name);
            if let Some(storage) = declare_inferred_global(&context, &module, &symbol, ty, &layouts, target_layout)? {
                globals.insert(symbol, storage);
            }
        }
        for (item_ordinal, item) in source_module.items.iter().enumerate() {
            if let ScalarItem::Binding(binding) = item {
                if prepared_render {
                    initializer_symbols.callable_binding(&source_module.source, binding);
                }
                for (name, ty) in binding_receivers(binding).iter() {
                    if *ty == ScalarType::Unit {
                        continue;
                    }
                    let name = project_global_name(&source_module.source, name);
                    let (llvm_ty, alignment) = if has_module_nominal_storage(binding) {
                        (context.ptr_type(AddressSpace::default()).into(), Some(target_layout.pointer_alignment))
                    } else {
                        storage_type_and_alignment(&context, ty, &layouts, target_layout)?
                    };
                    let global = module.add_global(llvm_ty, None, &name);
                    if let Some(alignment) = storage_alignment(alignment)? {
                        global.set_alignment(alignment);
                    }
                    global.set_linkage(Linkage::Internal);
                    global.set_initializer(&llvm_ty.const_zero());
                    globals.insert(name, (global, ty.clone()));
                }
            }
            if let ScalarItem::Function(function) = item {
                let name = project_function_name(&source_module.source, &function.name);
                initializer_symbols.function(&source_module.source, function, name.clone());
                if !function.generic_parameters.is_empty() || !function.overload_arms.is_empty() {
                    continue;
                }
                let cfg = require_cfg(module_ordinal, item_ordinal, None, function)?;
                declarations.push(Declaration::Ordinary(definitions.len()));
                definitions.push((
                    module_ordinal,
                    source_module,
                    function,
                    cfg,
                    name,
                    item_ordinal,
                    None,
                ));
            }
            if let ScalarItem::Extern(extern_decl) = item {
                let module_name = match &extern_decl.actual_module {
                    crate::scalar::ScalarExternModule::Valid(name) => name,
                    crate::scalar::ScalarExternModule::Invalid { .. } => continue,
                };
                for function in &extern_decl.functions {
                    let identity = llvm_extern_identity(
                        &source_module.source,
                        &extern_decl.binding,
                        module_name,
                        &function.name,
                        &function.signature,
                    );
                    let key = project_extern_lookup_key(
                        &source_module.source,
                        &extern_decl.binding,
                        module_name,
                        &function.name,
                    );
                    if prepared_render {
                        initializer_symbols.external(
                            &source_module.source,
                            function.name_span,
                            &identity.internal_name,
                        );
                    }
                    declarations.push(Declaration::Extern(identity, key, &function.signature));
                }
            }
        }
    }
    let mut prepared_specializations = generic_specializations(
        ordered_modules
            .iter()
            .zip(&regions)
            .map(|(&(ordinal, module), &region)| {
                (ordinal, &module.source, module.items.as_slice(), region)
            }),
        project_function_name,
        prepared_render,
    )?;
    let mut project_overloads = Vec::new();
    let mut prepared_overloads = prepared_initializer_overloads(
        initializer_nodes
            .iter()
            .filter(|_| prepared_render)
            .flat_map(|_| regions.iter().copied()),
        &initializer_symbols,
    )?;
    if !prepared_render {
    for (&(ordinal, source_module), &region) in ordered_modules.iter().zip(&regions) {
        collect_body_overload_reservations(
            generic_input,
            ordinal,
            &source_module.items,
            region,
            &initializer_symbols,
            &mut prepared_overloads,
        )?;
    }
    }
    let mut overload_reservations = BTreeMap::new();
    for &(ordinal, source_module) in &ordered_modules {
        overload_reservations.insert(ordinal, selected_overload_specializations(
            &source_module.items,
            |name| project_function_name(&source_module.source, name),
            prepared_overloads
                .remove(&source_module.source)
                .into_iter()
                .flatten(),
        ));
    }
    if let Some(build) = project_build {
        let generic_modules = ordered_modules.iter().map(|(ordinal, module)|
            (*ordinal, &module.source, module.items.as_slice())).collect::<Vec<_>>();
        reserve_checked_body_generics(
            build, &generic_modules, &mut prepared_specializations, &mut overload_reservations, project_function_name,
        )?;
    }
    let mut reservations = crate::scalar::AggregateReservations::default();
    reservations.modules.extend(ordered_modules.iter().map(|&(ordinal, _)| ordinal));
    for &(ordinal, _, _, _, _, item, arm) in &definitions {
        reservations.bodies.insert((ordinal, item, arm), true);
    }
    for (&ordinal, rows) in prepared_specializations.iter().chain(&overload_reservations) {
        for specialization in rows.values() {
            reservations.bodies.insert((ordinal, specialization.item_ordinal, specialization.arm_index), matches!(specialization.function, Cow::Borrowed(_)));
        }
    }
    let snapshot_struct = |id: &crate::scalar::ScalarStructId| {
        let &module = module_ordinals.get(&id.source)?;
        let definition = project.modules.get(module)?.structs.get(id.index)?;
        (&definition.id == id && layouts.aggregate(id).is_some()).then_some(definition)
    };
    if prepared_render && reservations.modules.len() > 1 {
        reservations.snapshot_struct = Some(&snapshot_struct);
    }
    let aggregates = close_aggregates(&reservations)?;
    for declaration in declarations {
        match declaration {
            Declaration::Ordinary(index) => {
                let (module_ordinal, _, function, cfg, ref name, item_ordinal, _) = definitions[index];
                let ordinary = || aggregate_transfer::definition_type(
                    &context, function, cfg, target_layout, &inline_results, &layouts,
                    aggregates.body(module_ordinal, item_ordinal, None),
                );
                let ty = if let Some(selected) = projected.named((module_ordinal, item_ordinal)) {
                    authored_function_type_with_owner_slots(&context, &function.signature,
                        target_layout, &layouts, None, selected.lanes.iter().map(|lane| lane.1))?
                } else if let Some(lanes) = owner_receipt::compose_relay_layout(projected.callers((module_ordinal, item_ordinal)))? {
                    authored_function_type_with_owner_slots(&context, &function.signature,
                        target_layout, &layouts, None, lanes.into_iter().map(|lane| lane.1))?
                } else { ordinary()? };
                let value = module.add_function(&name, ty,
                    aggregate_transfer::linkage(aggregates.body(module_ordinal, item_ordinal, None)));
                for (index, parameter) in function.parameters.iter().enumerate() {
                    if let Some(argument) = value.get_nth_param(index as u32) {
                        argument.set_name(parameter);
                    }
                }
                functions.insert(name.clone(), value);
                call_targets.insert(name.clone(), name.clone());
                signatures.insert(name.clone(), function.signature.clone());
            }
            Declaration::Extern(identity, key, signature) => {
                let value = module.add_function(&identity.internal_name, function_type(&context, signature, target_layout)?, None);
                call_targets.insert(key, identity.internal_name.clone());
                signatures.insert(identity.internal_name.clone(), signature.clone());
                functions.insert(identity.internal_name.clone(), value);
                externs.push(identity);
            }
        }
    }
    let mut substitutions_by_symbol = BTreeMap::new();
    let mut project_specializations = Vec::new();
    for &(module_ordinal, source_module) in &ordered_modules {
        let specializations = prepared_specializations
            .remove(&module_ordinal)
            .expect("project module has a specialization set");
        for (lookup, specialization) in specializations {
            let LlvmSpecialization {
                function,
                name,
                template,
                item_ordinal,
                arm_index,
                substitutions,
            } = specialization;
            let cfg = require_cfg(module_ordinal, item_ordinal, arm_index, template)?;
            let projected_type = projected.reserve_specialization(
                (module_ordinal, item_ordinal), arm_index, &substitutions, &name,
            )?.map(|selected| authored_function_type_with_owner_slots(
                &context, &function.signature, target_layout, &layouts, None, selected.lanes.iter().map(|lane| lane.1),
            )).transpose()?;
            let ty = match projected_type {
                Some(ty) => ty,
                None => definition_function_type(&context, &function, cfg, target_layout, &inline_results, &layouts)?,
            };
            let value = module.add_function(&name, ty, None);
            for (index, parameter) in function.parameters.iter().enumerate() {
                if let Some(argument) = value.get_nth_param(index as u32) {
                    argument.set_name(parameter);
                }
            }
            substitutions_by_symbol.insert(name.clone(), substitutions);
            call_targets.insert(lookup, name.clone());
            signatures.insert(name.clone(), function.signature.clone());
            functions.insert(name.clone(), value);
            project_specializations.push((
                module_ordinal,
                source_module,
                function,
                cfg,
                name,
                item_ordinal,
                arm_index,
            ));
        }
    }
    for &(module_ordinal, source_module) in &ordered_modules {
        for (lookup, specialization) in overload_reservations.remove(&module_ordinal).expect("project module has an overload reservation set") {
            let LlvmSpecialization {
                function,
                name,
                template,
                item_ordinal,
                arm_index,
                substitutions,
            } = specialization;
            let cfg = require_cfg(module_ordinal, item_ordinal, arm_index, template)?;
            let ordinary = || aggregate_transfer::definition_type(&context, &function, cfg,
                target_layout, &inline_results, &layouts, aggregates.body(module_ordinal, item_ordinal, arm_index));
            let ty = if let Some(selected) = projected.reserve_specialization(
                (module_ordinal, item_ordinal), arm_index, &substitutions, &name)?
            {
                authored_function_type_with_owner_slots(&context, &function.signature,
                    target_layout, &layouts, None, selected.lanes.iter().map(|lane| lane.1))?
            } else { ordinary()? };
            let value = module.add_function(&name, ty,
                aggregate_transfer::linkage(aggregates.body(module_ordinal, item_ordinal, arm_index)));
            for (index, parameter) in function.parameters.iter().enumerate() {
                if let Some(argument) = value.get_nth_param(index as u32) {
                    argument.set_name(parameter);
                }
            }
            substitutions_by_symbol.insert(name.clone(), substitutions);
            call_targets.insert(lookup, name.clone());
            signatures.insert(name.clone(), function.signature.clone());
            functions.insert(name.clone(), value);
            project_overloads.push((
                module_ordinal,
                source_module,
                function,
                cfg,
                name,
                item_ordinal,
                arm_index,
            ));
        }
    }
    projected.finish_specialization_reservations()?;
    functions.insert(
        "main".into(),
        module.add_function("main", context.i32_type().fn_type(&[], false), None),
    );
    let mut value_entries = BTreeMap::new();
    for (ordinal, function, name, item, arm) in definitions.iter().map(|(ordinal, _, function, _, name, item, arm)| {
        (*ordinal, *function, name, *item, *arm)
    }).chain(project_specializations.iter().chain(&project_overloads).map(|(ordinal, _, function, _, name, item, arm)| {
        (*ordinal, function.as_ref(), name, *item, *arm)
    })) {
        let key = (ordinal, item, arm);
        if !aggregates.scalar_values.bodies.contains_key(&key) || value_entries.contains_key(&key) {
            continue;
        }
        let ScalarType::Callable { parameters, outputs } = &function.signature else { unreachable!() };
        let [crate::ScalarOutput { ty: ScalarType::CheckedReference { inner, .. }, .. }] = outputs.outputs.as_slice()
            else { return Err("proved value entry lost its scalar return".into()); };
        let scalar = basic_type(&context, inner, target_layout)?;
        let ty = context.struct_type(&[scalar, context.bool_type().into()], false);
        let operands = parameters.iter().map(|parameter| authored_parameter_type(&context, parameter, target_layout, &layouts).map(Into::into))
            .collect::<Result<Vec<BasicMetadataTypeEnum>, String>>()?;
        let entry = module.add_function(&format!("{name}__scalar_value"), ty.fn_type(&operands, false), Some(Linkage::Internal));
        value_entries.insert(key, entry);
    }
    let startup_scalar_values = aggregates.scalar_values.startup_calls.iter().map(|(source, calls)| {
        let entries = calls.iter().map(|(call, key)| value_entries.get(key).copied()
            .map(|entry| (*call, entry)).ok_or("proved initializer call has no private value entry"))
            .collect::<Result<BTreeMap<_, _>, _>>()?;
        Ok((source.clone(), entries))
    }).collect::<Result<HashMap<_, _>, &'static str>>()?;
    let mut runtime_array_results = BTreeMap::new();
    let mut dynamic_owner_outputs = BTreeMap::new();
    for (_, _, function, cfg, name, _, _) in &definitions {
        insert_function_result_provenance(
            &mut runtime_array_results,
            &mut dynamic_owner_outputs,
            name,
            function,
            cfg,
        );
    }
    for (module, _, _, _, name, item, _) in &definitions {
        if aggregates.body(*module, *item, None).is_some_and(|plan| plan.dependent_checked_backing.is_some()) {
            let owners = dynamic_owner_outputs.get_mut(name)
                .ok_or("missing proved dependent result ownership convention")?;
            owners.dynamic.insert(0);
            owners.checked.insert(0, ownership::CallableOutputOwner::Dynamic);
        }
    }
    for (_, _, function, cfg, name, _, _) in
        project_specializations.iter().chain(&project_overloads)
    {
        insert_function_result_provenance(
            &mut runtime_array_results,
            &mut dynamic_owner_outputs,
            name,
            function,
            cfg,
        );
    }
    let scopes = modules
        .iter()
        .map(|module| project_module_names(module, &globals))
        .collect();

    let mut module_positions = HashMap::with_capacity(modules.len());
    let mut ordered_positions = vec![0; project.modules.len()];
    for (position, &(ordinal, module)) in ordered_modules.iter().enumerate() {
        let first_position = *module_positions.entry(&module.source).or_insert(position);
        ordered_positions[ordinal] = first_position;
    }
    let names = ProjectNames {
        scopes,
        positions: module_positions,
    };
    for (ordinal, source_module, function, cfg, name, item, arm, original) in definitions
        .iter()
        .map(|(ordinal, module, function, cfg, name, item, arm)| {
            (*ordinal, *module, *function, *cfg, name, *item, *arm, true)
        })
        .chain(
            project_specializations
                .iter()
                .chain(&project_overloads)
                .map(|(ordinal, module, function, cfg, name, item, arm)| {
                    (
                        *ordinal,
                        *module,
                        function.as_ref(),
                        *cfg,
                        name,
                        *item,
                        *arm,
                        false,
                    )
                }),
        )
    {
        let nodes = match project_build {
            Some(build) if original && arm.is_none() => {
                Some(build.bind_original_project_body(ordinal, item, function)?)
            }
            _ => generic_input.bind_body(ordinal, item, arm, &function.body)?,
        };
        let runtime_activation = (runtime_exclusions.is_some() || projected.has_callable_lexical_providers()).then(|| {
            let prepared = project_build?.prepared();
            let template = prepared.bind_emission_template(ordinal, item, arm)?;
            let instance = if template.generic_arity == 0 { None } else {
                Some(prepared.bind_emission_instance(ordinal, item, arm, substitutions_by_symbol.get(name)?)?)
            };
            Some((template, instance))
        }).flatten();
        let projected_children = if let Some((_, instance)) = &runtime_activation {
            projected.take_lexical_providers((ordinal, item, arm), instance.as_ref())?
        } else { owner_receipt::PreparedLexicalProviderPaths::default() };
        let lexical_site = |child| nodes.as_ref()?.semantic_closure_site(child);
        let lexical_choice = |path: &[crate::SemanticClosureSite]| {
            let (template, instance) = runtime_activation.as_ref()?;
            runtime_exclusions?.get(&(crate::SemanticExecutionAddress::Closure {
                root: crate::SemanticLexicalRoot::Callable(template.clone()), path: path.to_vec(),
            }, instance.clone()))
        };
        let lexical_provider = |path: &[crate::SemanticClosureSite]| projected_children.at(path);
        let lexical = nodes.as_ref().filter(|nodes| !nodes.lexical_constructions().is_empty())
            .map(|nodes| closure_cells::LexicalReservation {
                context: &context, llvm: &module, source: &source_module.source, generic_input: &generic_input,
                module: ordinal, owner: closure_cells::LexicalReservationOwner::Body { item, arm }, structs: &all_structs, layouts: &layouts, target: target_layout,
                substitutions: substitutions_by_symbol.get(name),
            }.reserve_with_runtime(name, nodes.lexical_constructions(),
                (runtime_activation.is_some() || !projected_children.is_empty())
                    .then_some((&lexical_site as _, &lexical_choice as _, &lexical_provider as _))))
            .transpose()?;
        projected_children.verify(lexical.as_ref())?;
        let mut projected_child_callers = projected.lexical_caller_bodies(
            (ordinal, item, arm), (!(original && arm.is_none())).then_some(name.as_str()),
            nodes.as_ref(), lexical.as_ref(),
        )?;
        let runtime_branches = runtime_activation.as_ref().and_then(|(template, instance)|
            runtime_exclusions?.get(&(crate::SemanticExecutionAddress::Callable(template.clone()), instance.clone())));
        emit_project_function(
            prepared_render,
            aggregates.body(ordinal, item, arm),
            None,
            (
                if original && arm.is_none() { projected.named((ordinal, item)) } else { projected.specialized(name) },
                if original && arm.is_none() { projected.callers((ordinal, item)).to_vec() }
                    else { projected.specialized_callers(name).to_vec() },
            ),
            runtime_branches,
            &context,
            &builder,
            &functions,
            &call_targets,
            &signatures,
            &runtime_array_results,
            &dynamic_owner_outputs,
            function.into(),
            substitutions_by_symbol.get(name),
            cfg,
            nodes.as_ref(),
            None,
            lexical.as_ref().map(|prepared| &prepared.entries),
            uses_owned_capture_runtime.then(|| (
                lexical.as_ref().map_or(&no_local_promotions, |prepared| &prepared.promotions), &source_module.source,
            )),
            &initializer_symbols,
            source_module,
            &modules,
            &globals,
            &names,
            &names.scopes[ordered_positions[ordinal]],
            name,
            &module,
            &all_structs,
            &layouts,
            target_layout,
        )?;
        if let Some(&entry) = value_entries.get(&(ordinal, item, arm)) {
            let plan = &aggregates.scalar_values.bodies[&(ordinal, item, arm)];
            let forwarding = plan.forward.map(|(call, key)| (call, value_entries[&key]));
            emit_project_function(
                prepared_render, None, Some((entry, forwarding)),
                (None, Vec::new()),
                runtime_branches,
                &context, &builder, &functions, &call_targets, &signatures,
                &runtime_array_results, &dynamic_owner_outputs, function.into(),
                substitutions_by_symbol.get(name), cfg, nodes.as_ref(),
                None, None, None, &initializer_symbols, source_module, &modules,
                &globals, &names, &names.scopes[ordered_positions[ordinal]], name,
                &module, &all_structs, &layouts, target_layout,
            )?;
        }
        if let Some(prepared) = lexical {
            for child in &prepared.bodies {
                let child_name = child.input.entry.get_name().to_str().map_err(|error| error.to_string())?;
                emit_project_function(
                    prepared_render,
                    None,
                    None,
                    (
                        child.projected_producer,
                        projected_child_callers.remove(&std::ptr::from_ref(child.occurrence.body())).unwrap_or_default(),
                    ),
                    child.runtime_branches,
                    &context,
                    &builder,
                    &functions,
                    &call_targets,
                    &signatures,
                    &runtime_array_results,
                    &dynamic_owner_outputs,
                    child.occurrence.into(),
                    substitutions_by_symbol.get(name),
                    child.cfg,
                    Some(&child.nodes),
                    Some(&child.input),
                    Some(&child.entries),
                    uses_owned_capture_runtime.then_some((&prepared.promotions, &source_module.source)),
                    &initializer_symbols,
                    source_module,
                    &modules,
                    &globals,
                    &names,
                    &names.scopes[ordered_positions[ordinal]],
                    child_name,
                    &module,
                    &all_structs,
                    &layouts,
                    target_layout,
                )?;
            }
        }
        if !projected_child_callers.is_empty() {
            return Err("projected lexical caller has no emitted body".into());
        }
    }
    projected.finish_lexical_providers()?;
    let mut startup_promotions = closure_cells::CapturePromotionIndex::default();
    let mut startup = (0..modules.len()).map(|_| None).collect::<Vec<_>>();
    let mut startup_child_cases = (0..modules.len()).map(|_| HashMap::new()).collect::<Vec<_>>();
    if let Some(initializers) = initializer_nodes.as_deref() {
        for (ordinal, &position) in ordered_positions.iter().enumerate() {
            let source_module = modules[position];
            let nodes = &initializers[position];
            if nodes.lexical_constructions().is_empty() {
                if projected.requires_startup_lexical(Some(ordinal)) {
                    return Err("projected startup lexical caller has no authored construction".into());
                }
                continue;
            }
            let providers = projected.startup_lexical_providers(ordinal)?;
            let provider_at = |path: &[crate::SemanticClosureSite]| providers.at(path);
            let startup_lexical_site = |child| nodes.semantic_closure_site(child);
            let startup_lexical_choice = |path: &[crate::SemanticClosureSite]| runtime_exclusions?.get(&(
                crate::SemanticExecutionAddress::Closure {
                    root: crate::SemanticLexicalRoot::ModuleInitialization((&source_module.source).into()),
                    path: path.to_vec(),
                }, None));
            let prepared = closure_cells::LexicalReservation {
                context: &context, llvm: &module, source: &source_module.source, generic_input: &generic_input,
                module: ordinal, owner: closure_cells::LexicalReservationOwner::Initializer,
                structs: &all_structs, layouts: &layouts, target: target_layout,
                substitutions: None,
            }.reserve_with_runtime(&project_function_name(&source_module.source, "main"), nodes.lexical_constructions(),
                (runtime_exclusions.is_some() || !providers.is_empty())
                    .then_some((&startup_lexical_site as _, &startup_lexical_choice as _, &provider_at as _)))?;
            providers.verify(Some(&prepared))?;
            startup_promotions.merge(&prepared.promotions)?;
            startup_child_cases[position] = projected.startup_lexical_caller_bodies(ordinal, nodes, &prepared)?;
            startup[position] = Some(prepared);
        }
    } else if projected.requires_startup_lexical(None) {
        return Err("projected startup lexical caller has no prepared module".into());
    }
    for (position, entry) in startup.iter().enumerate() {
        let Some(prepared) = entry else { continue; };
        let source_module = modules[position];
        for child in &prepared.bodies {
            let name = child.input.entry.get_name().to_str().map_err(|error| error.to_string())?;
            emit_project_function(
                prepared_render, None, None, (child.projected_producer,
                    startup_child_cases[position].remove(&std::ptr::from_ref(child.occurrence.body())).unwrap_or_default()),
                child.runtime_branches,
                &context, &builder, &functions, &call_targets,
                &signatures, &runtime_array_results, &dynamic_owner_outputs,
                child.occurrence.into(), None, child.cfg, Some(&child.nodes), Some(&child.input),
                Some(&child.entries),
                uses_owned_capture_runtime.then_some((&startup_promotions, &source_module.source)),
                &initializer_symbols, source_module, &modules, &globals, &names,
                &names.scopes[position], name, &module, &all_structs, &layouts, target_layout,
            )?;
        }
    }
    if startup_child_cases.iter().any(|cases| !cases.is_empty()) {
        return Err("projected startup lexical caller has no emitted body".into());
    }
    let startup_entries = startup.iter().map(|entry| entry.as_ref().map(|prepared| &prepared.entries)).collect::<Vec<_>>();
    emit_project_main(
        prepared_render,
        !exports.is_empty(),
        projected.startup,
        runtime_exclusions,
        uses_owned_capture_runtime.then(|| (&startup_promotions, &modules[0].source)),
        &startup_entries,
        &startup_scalar_values,
        &aggregates,
        &context,
        &builder,
        &functions,
        &call_targets,
        &signatures,
        &runtime_array_results,
        &dynamic_owner_outputs,
        &modules,
        &regions,
        &names,
        initializer_nodes.as_deref(),
        &initializer_symbols,
        &globals,
        &module,
        &all_structs,
        &layouts,
        target_layout,
    )?;
    if !exports.is_empty() {
        emit_wasm_root_export_wrappers(&context, &module, &functions, exports)?;
    }
    link_checked_access_stdlib(&context, &module, target_layout, metadata)?;
    integer_modes::link(&context, &module, target_layout, metadata)?;
    if prepared_render {
        exclusive_alias::annotate(&context, &module, &functions, &signatures)?;
    }
    finish_partition(
        ManuallyDrop::into_inner(module),
        module_name,
        &functions,
        &signatures,
        &externs,
        metadata,
    )
}

pub fn emit_scalar_llvm_text(validation: &ScalarValidation) -> Result<String, String> {
    Ok(emit_scalar_llvm_with_metadata(validation, PartitionMetadata::ExternsOnly)?.into_text())
}

impl LlvmPartition {
    fn into_text(mut self) -> String {
        if !self.declarations.is_empty() || self.text.contains("\r\n") {
            return self.to_text();
        }
        if let Some(index) = extra_source_filename_blank(&self.text) {
            let offset = self.text.match_indices('\n').nth(index)
                .expect("blank LLVM header line has a newline").0;
            self.text.remove(offset);
        }
        self.text
    }

    pub fn to_text(&self) -> String {
        let mut bytes = Vec::with_capacity(self.text.len());
        self.write_text(&mut bytes)
            .expect("writing to a Vec cannot fail");
        String::from_utf8(bytes).expect("LLVM partition text is UTF-8")
    }

    pub fn write_text(&self, output: &mut impl std::io::Write) -> std::io::Result<()> {
        if !self.declarations.is_empty() {
            let mut declarations = self
                .declarations
                .iter()
                .map(|declaration| (declaration.name.as_str(), None))
                .collect::<HashMap<_, _>>();
            let simple_names = declarations.keys().all(|name| !name.contains('('));
            let mut excluded = Vec::with_capacity(declarations.len());
            for (index, line) in self.text.lines().enumerate() {
                let mut matched = false;
                if let Some((_, after_at)) = line
                    .strip_prefix("declare ")
                    .and_then(|declaration| declaration.split_once('@'))
                {
                    if simple_names && !after_at.contains('@') {
                        if let Some(first) = after_at
                            .split_once('(')
                            .and_then(|(name, _)| declarations.get_mut(name))
                        {
                            first.get_or_insert(line);
                            matched = true;
                        }
                    } else {
                        for (&name, first) in &mut declarations {
                            if line.contains(&format!("@{name}(")) {
                                first.get_or_insert(line);
                                matched = true;
                            }
                        }
                    }
                }
                if index >= 2 && matched {
                    excluded.push(index);
                }
            }
            let mut lines = self.text.lines().peekable();
            if let Some(first) = lines.next() {
                output.write_all(first.as_bytes())?;
            }
            if let Some(second) = lines.next() {
                output.write_all(b"\n")?;
                output.write_all(second.as_bytes())?;
            }
            let mut header_len = 2;
            while lines.peek().is_some_and(|line| line.starts_with("target ")) {
                output.write_all(b"\n")?;
                output.write_all(lines.next().expect("peeked target header").as_bytes())?;
                header_len += 1;
            }
            output.write_all(b"\n\n")?;
            for declaration in &self.declarations {
                let line = declarations[declaration.name.as_str()]
                    .expect("LLVM extern declaration is present in module text");
                writeln!(output, "{line} #{}", declaration.attributes[0].group)?;
            }
            output.write_all(b"\n")?;
            for attributes in declaration_attributes(&self.declarations) {
                writeln!(
                    output,
                    "attributes #{} = {{ \"wasm-import-module\"=\"{}\" \"wasm-import-name\"=\"{}\" }}",
                    attributes.group,
                    LlvmQuotedAttribute(&attributes.wasm_import_module),
                    LlvmQuotedAttribute(&attributes.wasm_import_name)
                )?;
            }
            let mut excluded = excluded.into_iter().peekable();
            let mut first = true;
            for (index, line) in lines.enumerate() {
                if excluded.peek() == Some(&(index + header_len)) {
                    excluded.next();
                    continue;
                }
                if !std::mem::replace(&mut first, false) {
                    output.write_all(b"\n")?;
                }
                output.write_all(line.as_bytes())?;
            }
        } else {
            let excluded = extra_source_filename_blank(&self.text);
            if !self.text.contains("\r\n") {
                if let Some(index) = excluded {
                    let offset = self.text.match_indices('\n').nth(index)
                        .expect("blank LLVM header line has a newline").0;
                    output.write_all(&self.text.as_bytes()[..offset])?;
                    return output.write_all(&self.text.as_bytes()[offset + 1..]);
                }
                return output.write_all(self.text.as_bytes());
            }
            let mut first = true;
            for (index, line) in self.text.lines().enumerate() {
                if excluded == Some(index) {
                    continue;
                }
                if !std::mem::replace(&mut first, false) {
                    output.write_all(b"\n")?;
                }
                output.write_all(line.as_bytes())?;
            }
            if self.text.ends_with('\n') {
                output.write_all(b"\n")?;
            }
        }
        Ok(())
    }
}

fn extra_source_filename_blank(text: &str) -> Option<usize> {
    let mut lines = text.lines().enumerate();
    let (index, _) = lines.find(|(_, line)| line.starts_with("source_filename"))?;
    (matches!(lines.next(), Some((_, ""))) && matches!(lines.next(), Some((_, ""))))
        .then_some(index + 2)
}

struct LlvmQuotedAttribute<'a>(&'a str);

impl std::fmt::Display for LlvmQuotedAttribute<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut start = 0;
        for (index, ch) in self.0.char_indices() {
            if ch.is_ascii() && !ch.is_ascii_control() && !matches!(ch, '"' | '\\') {
                continue;
            }
            formatter.write_str(&self.0[start..index])?;
            let mut buffer = [0; 4];
            for byte in ch.encode_utf8(&mut buffer).bytes() {
                write!(formatter, "\\{byte:02X}")?;
            }
            start = index + ch.len_utf8();
        }
        formatter.write_str(&self.0[start..])
    }
}

fn declaration_attributes(declarations: &[LlvmFunction]) -> Vec<&LlvmFunctionAttributes> {
    let mut attributes = declarations
        .iter()
        .flat_map(|declaration| declaration.attributes.iter())
        .collect::<Vec<_>>();
    attributes.sort_by_key(|attribute| attribute.group);
    attributes
}

fn first_external_attribute_group(text: &str) -> u32 {
    const PREFIX: &str = "\nattributes #";
    text.match_indices(PREFIX)
        .filter_map(|(start, _)| {
            text[start + PREFIX.len()..]
                .split_once(" = ")
                .and_then(|(group, _)| group.parse::<u32>().ok())
        })
        .max()
        .map_or(0, |group| group + 1)
}

fn omit_unobserved_global_region(module: &Module<'_>) {
    use inkwell::values::BasicValue;
    if let Some(anchor) = module.get_global(CORE_GLOBAL_REGION_SYMBOL) {
        if anchor.get_linkage() == Linkage::Internal && anchor.as_pointer_value().get_first_use().is_none() {
            // LLVM reports no uses of the internal token, and no emitter state
            // can use it after the partition is sealed.
            unsafe { anchor.delete() };
        }
    }
}

fn finish_partition<'ctx>(
    module: inkwell::module::Module<'ctx>,
    module_name: String,
    functions: &BTreeMap<String, FunctionValue<'ctx>>,
    signatures: &BTreeMap<String, ScalarType>,
    externs: &[LlvmExternIdentity],
    metadata: PartitionMetadata<'_>,
) -> Result<LlvmPartition, String> {
    omit_unobserved_global_region(&module);
    // The CLI builder still consumes and checks the resulting IR; skip only
    // the duplicate in-process verification on that artifact route.
    if cfg!(test) || !matches!(metadata, PartitionMetadata::CliExternsOnly(_)) {
        module.verify().map_err(|error| error.to_string())?;
    }
    let text = module.print_to_string().to_string();
    let metadata = match metadata {
        PartitionMetadata::ExternsOnly | PartitionMetadata::VerifiedPolicyText
        | PartitionMetadata::CliExternsOnly(_) => Vec::new(),
        PartitionMetadata::Full | PartitionMetadata::ResolvedFull(_) => {
            let target_data = inkwell::targets::TargetData::create(
                module.get_data_layout().as_str().to_str().map_err(|error| error.to_string())?,
            );
            functions.iter()
            .filter_map(|(name, function)| {
                let (result, parameters) = if name == "main" {
                    (LlvmValueType::I32, &[][..])
                } else {
                    let ScalarType::Callable { outputs, parameters } = signatures.get(name)? else {
                        return None;
                    };
                    (match function.get_type().get_return_type() {
                        Some(BasicTypeEnum::ArrayType(bytes)) => LlvmValueType::InlineBytes(target_data.get_store_size(&bytes)),
                        _ => function_value_result(outputs).ok()?,
                    }, parameters.as_slice())
                };
                let parameters = parameters
                    .iter()
                    .enumerate()
                    .map(|(index, ty)| {
                        let parameter = function.get_nth_param(index as u32)?;
                        let name = parameter.get_name();
                        Some((name.to_string_lossy().to_string(), value_type(ty).ok()?))
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(LlvmFunction {
                    name: name.clone(),
                    result,
                    parameters,
                    attributes: Vec::new(),
                    body: String::new(),
                })
            })
            .collect()
        },
    };
    let first_external_group = if externs.is_empty() {
        0
    } else {
        first_external_attribute_group(&text)
    };
    let declarations = externs
        .iter()
        .enumerate()
        .filter_map(|(group, extern_identity)| {
            let function = functions.get(&extern_identity.internal_name)?;
            let ScalarType::Callable {
                outputs,
                parameters,
            } = &extern_identity.signature
            else {
                return None;
            };
            let result = function_value_result(outputs).ok()?;
            let parameters = parameters
                .iter()
                .enumerate()
                .map(|(index, ty)| {
                    let value = function.get_nth_param(index as u32)?;
                    Some((
                        value.get_name().to_string_lossy().to_string(),
                        value_type(ty).ok()?,
                    ))
                })
                .collect::<Option<Vec<_>>>()?;
            Some(LlvmFunction {
                name: extern_identity.internal_name.clone(),
                result,
                parameters,
                attributes: vec![LlvmFunctionAttributes {
                    group: first_external_group + group as u32,
                    wasm_import_module: extern_identity.import_module.clone(),
                    wasm_import_name: extern_identity.import_name.clone(),
                }],
                body: String::new(),
            })
        })
        .collect();
    Ok(LlvmPartition {
        module_name,
        declarations,
        functions: metadata,
        text,
    })
}

fn function_type<'ctx>(
    context: &'ctx Context,
    signature: &ScalarType,
    target_layout: ScalarTargetLayout,
) -> Result<FunctionType<'ctx>, String> {
    let ScalarType::Callable {
        outputs,
        parameters,
    } = signature
    else {
        return Err("function has no callable signature".into());
    };
    let parameters = parameters
        .iter()
        .map(|ty| basic_type(context, ty, target_layout).map(Into::into))
        .collect::<Result<Vec<BasicMetadataTypeEnum>, _>>()?;
    Ok(match outputs.outputs.as_slice() {
        [] => context.void_type().fn_type(&parameters, false),
        [output] if output.ty == ScalarType::Unit => {
            context.void_type().fn_type(&parameters, false)
        }
        [output] => basic_type(context, &output.ty, target_layout)?.fn_type(&parameters, false),
        _ => aggregate_type(context, outputs, target_layout)?.fn_type(&parameters, false),
    })
}

fn function_value_result(
    outputs: &crate::ScalarOutputSequence,
) -> Result<LlvmValueType, String> {
    match outputs.outputs.as_slice() {
        [] => Ok(LlvmValueType::Void),
        [output] => value_type(&output.ty),
        _ => Ok(LlvmValueType::Aggregate(
            outputs
                .outputs
                .iter()
                .map(|output| {
                    if output.ty == ScalarType::Unit {
                        Ok(LlvmValueType::I8)
                    } else {
                        value_type(&output.ty)
                    }
                })
                .collect::<Result<Vec<_>, _>>()?,
        )),
    }
}

struct InlineResultShapes<'a> {
    definitions: HashMap<&'a crate::scalar::ScalarStructId, &'a ScalarStruct>,
    fixed: std::cell::RefCell<HashMap<&'a crate::scalar::ScalarStructId, bool>>,
}

impl<'a> InlineResultShapes<'a> {
    fn new(structs: &[&'a ScalarStruct]) -> Self {
        Self {
            definitions: structs.iter().map(|&decl| (&decl.id, decl)).collect(),
            fixed: Default::default(),
        }
    }

    fn fixed_inline(
        &self,
        ty: &ScalarType,
        memo: &mut HashMap<&'a crate::scalar::ScalarStructId, bool>,
        move_records: bool,
    ) -> bool {
        match ty {
            ScalarType::Bool | ScalarType::Char | ScalarType::Enum(_) | ScalarType::F32 | ScalarType::F64
            | ScalarType::RawPointer(_) | ScalarType::Callable { .. } => true,
            ty if integer_width(ty).is_some() => true,
            ScalarType::Array { element, .. } => self.fixed_inline(element, memo, move_records),
            ScalarType::Struct(id) => {
                let Some(&decl) = self.definitions.get(id) else { return false; };
                if let Some(&fixed) = memo.get(&decl.id) { return fixed; }
                memo.insert(&decl.id, false);
                let fixed = (move_records || decl.copy_policy == crate::scalar::CopyPolicy::Copy)
                    && decl.fields.iter().all(|field| self.fixed_inline(&field.ty, memo, move_records));
                memo.insert(&decl.id, fixed);
                fixed
            }
            _ => false,
        }
    }

    fn contains_runtime_array(&self, ty: &ScalarType) -> bool {
        match ty {
            ScalarType::RuntimeArray { .. } => true,
            ScalarType::Array { element, length, .. } => *length > 0 && self.contains_runtime_array(element),
            ScalarType::Struct(id) => self.definitions.get(id)
                .is_some_and(|decl| decl.fields.iter().any(|field| self.contains_runtime_array(&field.ty))),
            _ => false,
        }
    }

    fn result_type<'ctx>(
        &self,
        context: &'ctx Context,
        signature: &ScalarType,
        layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
        target_layout: ScalarTargetLayout,
    ) -> Result<Option<BasicTypeEnum<'ctx>>, String> {
        let ScalarType::Callable { outputs, .. } = signature else { return Ok(None); };
        let [output] = outputs.outputs.as_slice() else { return Ok(None); };
        if matches!(output.ty, ScalarType::Enum(_)) && memory::uses_address_value(&output.ty, layouts) {
            return Ok(Some(storage_type(context, &output.ty, layouts, target_layout)?));
        }
        if matches!(output.ty, ScalarType::Array { .. })
            && self.fixed_inline(&output.ty, &mut HashMap::new(), true)
        {
            // Fixed-size array results, like records, need value storage
            // transferred to the caller before the source frame disappears.
            return Ok(Some(storage_type(context, &output.ty, layouts, target_layout)?));
        }
        let ScalarType::Struct(id) = &output.ty else { return Ok(None); };
        let decl = self.definitions.get(id).ok_or_else(|| format!("unknown LLVM struct {}", id.index))?;
        // The descriptor's backing allocation can outlive this frame, but the
        // nominal record holding that descriptor is local. Pass the record
        // bytes as the return value rather than a pointer into the frame.
        if self.contains_runtime_array(&output.ty) {
            return Ok(Some(storage_type(context, &output.ty, layouts, target_layout)?));
        }
        if decl.copy_policy != crate::scalar::CopyPolicy::Copy {
            // Moving a plain fixed record out of the callee transfers its
            // bytes, not the callee's storage address. This is independent of
            // whether source assignments may copy that record.
            return if self.fixed_inline(&output.ty, &mut HashMap::new(), true) {
                Ok(Some(storage_type(context, &output.ty, layouts, target_layout)?))
            } else {
                Ok(None)
            };
        }
        if !self.fixed_inline(&output.ty, &mut self.fixed.borrow_mut(), false) {
            return Err("copy struct result lacks a supported fixed inline data layout".into());
        }
        Ok(Some(storage_type(context, &output.ty, layouts, target_layout)?))
    }
}

fn authored_parameter_type<'ctx>(
    context: &'ctx Context,
    ty: &ScalarType,
    target: ScalarTargetLayout,
    layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
) -> Result<BasicTypeEnum<'ctx>, String> {
    if memory::uses_address_value(ty, layouts) {
        return Ok(context.ptr_type(AddressSpace::default()).into());
    }
    basic_type(context, ty, target)
}

fn definition_function_type<'ctx>(
    context: &'ctx Context,
    function: &ScalarFunction,
    reference_cfg: &ScalarReferenceCfg,
    target_layout: ScalarTargetLayout,
    inline_results: &InlineResultShapes<'_>,
    layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
) -> Result<FunctionType<'ctx>, String> {
    let inline = inline_results.result_type(context, &function.signature, layouts, target_layout)?;
    let owner_outputs = dynamic_return_outputs(function.span, reference_cfg);
    if inline.is_some() && !owner_outputs.is_empty() {
        return Err("fixed copy callable result cannot have an ownership sidecar".into());
    }
    authored_function_type(
        context, &function.signature, target_layout, layouts, inline, owner_outputs.len(),
    )
}

fn legacy_definition_function_type<'ctx>(
    context: &'ctx Context,
    function: &ScalarFunction,
    reference_cfg: &ScalarReferenceCfg,
    target_layout: ScalarTargetLayout,
    layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
) -> Result<FunctionType<'ctx>, String> {
    authored_function_type(
        context, &function.signature, target_layout, layouts, None,
        dynamic_return_outputs(function.span, reference_cfg).len(),
    )
}

/// Lower the ordered source signature after the caller has selected its
/// aggregate convention and counted its proven ownership sidecars.
fn authored_function_type<'ctx>(
    context: &'ctx Context,
    signature: &ScalarType,
    target_layout: ScalarTargetLayout,
    layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
    inline_result: Option<BasicTypeEnum<'ctx>>,
    owner_outputs: usize,
) -> Result<FunctionType<'ctx>, String> {
    authored_function_type_with_owner_slots(context, signature, target_layout, layouts, inline_result,
        std::iter::repeat_n(crate::scalar::OwnerResultSlot::Whole, owner_outputs))
}

fn authored_function_type_with_owner_slots<'ctx>(
    context: &'ctx Context,
    signature: &ScalarType,
    target_layout: ScalarTargetLayout,
    layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
    inline_result: Option<BasicTypeEnum<'ctx>>,
    owner_outputs: impl IntoIterator<Item = crate::scalar::OwnerResultSlot>,
) -> Result<FunctionType<'ctx>, String> {
    let ScalarType::Callable {
        outputs,
        parameters,
    } = signature
    else {
        return Err("function has no callable signature".to_owned());
    };
    let mut arguments = parameters
        .iter()
        .map(|ty| authored_parameter_type(context, ty, target_layout, layouts).map(Into::into))
        .collect::<Result<Vec<BasicMetadataTypeEnum>, _>>()?;
    for shape in owner_outputs {
        owner_receipt::BoundOwnerResultSlot::append_parameter_types(context, shape, &mut arguments);
    }
    if let Some(result) = inline_result {
        return Ok(result.fn_type(&arguments, false));
    }
    match outputs.outputs.as_slice() {
        [] => Ok(context.void_type().fn_type(&arguments, false)),
        [output] if output.ty == ScalarType::Unit => Ok(context.void_type().fn_type(&arguments, false)),
        [output] => Ok(basic_type(context, &output.ty, target_layout)?.fn_type(&arguments, false)),
        _ => Ok(memory::authored_aggregate_type(context, outputs, target_layout, layouts)?.fn_type(&arguments, false)),
    }
}

mod exclusive_alias;
mod aggregate_transfer;
mod callable_value;
mod closure_cells;
mod closure_capture_layout;
mod closure_runtime;
mod closure_lifetimes;
mod packed_bits;
mod memory;
mod runtime_array;
use memory::{
    aggregate_type, align_storage_alloca, allocation_layout, basic_type, build_aggregate, builder_error,
    emit_array_literal, emit_place_value, emit_place_value_in_project, emit_struct_literal,
    emit_typed_expression, emit_utf8_literal, entry_alloca, entry_storage_alloca, extract_output, float_constant,
    integer_constant, integer_scalar_type, integer_type, integer_width, place_pointer,
    storage_alignment, storage_type, storage_type_and_alignment, store_value, struct_member_place, structure, take_basic,
    value_type,
};
fn emit_binding_value<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    binding: &crate::ScalarBinding,
) -> Result<EmitValue<'ctx>, String> {
    if binding.fallible_allocation_span.is_some() {
        if state.body_call_nodes.is_none() && state.initializer_nodes.is_none() {
            return Err("fallible destination has no bound ownership proof".into());
        }
        let [receiver] = binding.receivers.as_slice() else {
            return Err("fallible array materialization requires one destination".into());
        };
        let allocator = ownership::select_array_allocator(state, receiver.allocator.as_ref())?;
        let path = expression::ExpressionPath::Single;
        return match &binding.value {
            ScalarExpression::ArrayLiteral { elements, .. } => memory::emit_fallible_array_literal(
                context, state, &receiver.ty, elements, path, allocator),
            ScalarExpression::GeneratedArray { factory, count, span } => memory::emit_generated_array_attempt(
                context, state, &receiver.ty, factory, count, *span, path, allocator, true),
            _ => Err("fallible array binding has no lowered physical attempt".into()),
        };
    }

    if let ScalarExpression::Assignment(assignment) = &binding.value {
        if binding.output_origin == ScalarBindingOutputOrigin::SingleExpression {
            return emit_assignment(context, state, assignment, binding.receivers.len());
        }
    }
    if binding.output_origin == ScalarBindingOutputOrigin::SingleExpression
        && binding.receivers.len() > 1 && matches!(binding.value, ScalarExpression::Match { .. } | ScalarExpression::If { .. })
    {
        if let Some(result) = expression::emit_projected_branch_outputs(context, state, &binding.value,
            binding.receivers.len(), expression::ExpressionPath::Single)? {
            return Ok(result);
        }
        return expression::emit_ordered_branch_outputs(context, state, &binding.value,
            &binding.output_sequence, expression::ExpressionPath::Single);
    }
    if binding.output_sequence.outputs.len() == 1 {
        if let Some(allocator) = binding.receivers.first().and_then(|receiver| receiver.allocator.as_ref()) {
            return expression::emit_contextual_runtime_array_for(context, state, &binding.value, &binding.declared_type,
                expression::ExpressionPath::Single, ownership::select_array_allocator(state, Some(allocator))?);
        }
        return emit_typed_expression(context, state, &binding.value, &binding.declared_type);
    }
    match binding.output_origin {
        ScalarBindingOutputOrigin::SingleExpression => {
            emit_expression(context, state, &binding.value)
        }
        ScalarBindingOutputOrigin::IndependentExpressions => {
            let values = binding
                .output_values
                .iter()
                .enumerate()
                .map(|(position, output)| {
                    let ScalarBindingOutput::Evaluate(expression) = binding.output_source(position)
                    else {
                        unreachable!("independent binding output evaluates its source");
                    };
                    if let Some(allocator) = binding.receivers.get(position).and_then(|receiver| receiver.allocator.as_ref()) {
                        expression::emit_contextual_runtime_array_for(context, state, expression, &output.ty,
                            expression::ExpressionPath::Single, ownership::select_array_allocator(state, Some(allocator))?)
                    } else {
                        emit_typed_expression(context, state, expression, &output.ty)
                    }
                })
                .collect::<Result<Vec<_>, _>>()?;
            build_aggregate(context, state, &binding.output_sequence, values)
        }
    }
}

fn install_unwritten_raw_local<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    binding: &crate::ScalarBinding,
) -> Result<(), String> {
    let [receiver] = binding.receivers.as_slice() else {
        return Err("raw declaration requires one receiver".into());
    };
    let token = Some(receiver.name_span);
    let promoted = reserve_declared_capture(context, state, token, &receiver.ty)?;
    let slot = match promoted {
        Some(node) => node.payload,
        None => entry_storage_alloca(context, state, &receiver.ty, &receiver.name)?,
    };
    publish_declared_capture(context, state, promoted, &receiver.ty)?;
    state.storage.insert_with_token(receiver.name.clone(), (slot, receiver.ty.clone()), token);
    Ok(())
}

fn install_local_runtime_array<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    binding: &crate::ScalarBinding,
    receiver: &crate::scalar::ScalarOutputReceiver,
    element: &ScalarType,
    length: inkwell::values::IntValue<'ctx>,
) -> Result<(), String> {
    let (data, value) = ownership::emit_array_binding_backing(
        context, state, element, length, ownership::select_array_allocator(state, receiver.allocator.as_ref())?,
    )?;
    aggregate_transfer::record_allocation(state, binding, &receiver.name, data, value)?;
    let token = Some(receiver.name_span);
    let promoted = reserve_declared_capture(context, state, token, &receiver.ty)?;
    let slot = match promoted {
        Some(node) => node.payload,
        None => entry_storage_alloca(context, state, &receiver.ty, &receiver.name)?,
    };
    state.builder.build_store(slot, value).map_err(builder_error)?;
    publish_declared_capture(context, state, promoted, &receiver.ty)?;
    let live = entry_alloca(state, context.bool_type().into(), &format!("{}_live", receiver.name))?;
    state.builder.build_store(live, context.bool_type().const_int(1, false)).map_err(builder_error)?;
    if state.mutable_runtime_allocations.contains(&(receiver.name_span.start, receiver.name_span.end)) {
        aggregate_transfer::record_failure_allocation(state, binding, &receiver.name, value, live)?;
    }
    state.runtime_array_live.insert(receiver.name.clone(), live);
    state.storage.insert_with_token(receiver.name.clone(), (slot, receiver.ty.clone()), token);
    ownership::associate_regional_storage(state, slot, &receiver.ty, receiver.allocator.as_ref())?;
    state.runtime_array_owners.insert(receiver.name.clone(), true);
    state.runtime_array_allocations.insert(receiver.name.clone(), false);
    Ok(())
}

fn release_discarded_assignment_output<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    expression: &ScalarExpression,
    position: usize,
    ty: &ScalarType,
    value: EmitValue<'ctx>,
) -> Result<(), String> {
    let ScalarExpression::Assignment(assignment) = expression else { return Ok(()); };
    capture_transport_value(context, state, value.clone(), ty, CaptureTransport::Release)?;
    if matches!(ty, ScalarType::RuntimeArray { .. }) {
        let key = (assignment.span.start, assignment.span.end, position);
        let owns = *state.assignment_array_receipts.get(&key)
            .ok_or_else(|| format!("missing discarded previous array owner at {:?}", assignment.span))?;
        if owns {
            let slot = entry_storage_alloca(context, state, ty, "discarded_previous_array")?;
            store_value(context, state, slot, ty, value)?;
            runtime_array::drop_inline_owners(context, state, slot, ty)?;
        }
    } else if matches!(ty, ScalarType::CheckedReference { .. }) {
        let key = (assignment.span.start, assignment.span.end, position);
        let owner = *state.assignment_checked_receipts.get(&key)
            .ok_or_else(|| format!("missing discarded previous checked owner at {:?}", assignment.span))?;
        if let Some(owner) = owner {
            declare_core_runtime(context, state.module);
            let pointer = take_basic(value)?.into_pointer_value();
            let live = state.builder.build_is_not_null(pointer, "discarded_previous_reference_live")
                .map_err(builder_error)?;
            let release = state.builder.build_and(live, owner, "discarded_previous_reference_owns")
                .map_err(builder_error)?;
            ownership::consume_runtime_array_release(context, state,
                ownership::RuntimeArrayRelease { pointer: pointer.into(), receipt: None, live: Some(release) })?;
        }
    } else if memory::uses_address_value(ty, state.layouts) {
        runtime_array::drop_inline_owners(context, state, take_basic(value)?.into_pointer_value(), ty)?;
    }
    Ok(())
}

fn evaluate_scalar_assignment_output<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    expression: &ScalarExpression,
    value: EmitValue<'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    let EmitValue::Aggregate { outputs, .. } = &value else { return Ok(value); };
    for (position, ty) in outputs.iter().enumerate().skip(1) {
        let discarded = extract_output(state, &value, position)?;
        release_discarded_assignment_output(context, state, expression, position, ty, discarded)?;
    }
    extract_output(state, &value, 0)
}

#[derive(Clone, Copy)]
enum CaptureTransport {
    Hold,
    Release,
}

fn capture_transport_value<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    value: EmitValue<'ctx>,
    ty: &ScalarType,
    action: CaptureTransport,
) -> Result<(), String> {
    let Some(_) = &state.capture_lifetimes else { return Ok(()) };
    let shape = closure_capture_layout::FootprintResolver {
        structs: state.structs, layouts: state.layouts, target: state.target_layout,
    }.describe(ty)?;
    if shape == closure_capture_layout::DescriptorFootprint::None {
        return Ok(());
    }
    let basic = take_basic(value)?;
    let slot = match basic {
        BasicValueEnum::PointerValue(slot) if memory::uses_address_value(ty, state.layouts) => slot,
        // A by-value descriptor or inline return has no backing address.
        // Spill its bits for traversal without transferring their owners.
        bits => {
            let slot = entry_storage_alloca(context, state, ty, "capture_transport")?;
            state.builder.build_store(slot, bits).map_err(builder_error)?;
            slot
        }
    };
    let lifetime = state.capture_lifetimes.as_ref().expect("active capture transport context");
    let roots = closure_capture_layout::CaptureRootTransaction {
        context, builder: state.builder, runtime: &lifetime.runtime,
    };
    match action {
        CaptureTransport::Hold => roots.acquire(slot, &shape),
        CaptureTransport::Release => roots.release(slot, &shape),
    }
}

fn expression_delivers_capture_root(expression: &ScalarExpression) -> bool {
    matches!(expression,
        ScalarExpression::Call { .. } | ScalarExpression::CallableLiteral(_) | ScalarExpression::Assignment(_)
            | ScalarExpression::Block(_) | ScalarExpression::If { .. } | ScalarExpression::Match { .. }
            | ScalarExpression::StructLiteral { .. } | ScalarExpression::ArrayLiteral { .. }
            | ScalarExpression::EnumConstructor { .. } | ScalarExpression::GeneratedArray { .. }
            | ScalarExpression::IndexedCall { .. }
    )
}

fn release_consumed_capture_slot<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    slot: PointerValue<'ctx>,
    ty: &ScalarType,
) -> Result<(), String> {
    let Some(lifetime) = &state.capture_lifetimes else { return Ok(()) };
    let footprint = closure_capture_layout::FootprintResolver {
        structs: state.structs, layouts: state.layouts, target: state.target_layout,
    }.describe(ty)?;
    let roots = closure_capture_layout::CaptureRootTransaction {
        context, builder: state.builder, runtime: &lifetime.runtime,
    };
    roots.release(slot, &footprint)
}

fn capture_transport_return<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    block: &ScalarBlock,
    value: &EmitValue<'ctx>,
    outputs: &crate::ScalarOutputSequence,
) -> Result<(), String> {
    if state.capture_lifetimes.is_none() {
        return Ok(());
    }
    if block.final_output_values.len() > 1 {
        // Each independently-authored output was staged at its own source
        // evaluation, before a later output could modify its original slot.
        return Ok(());
    }
    for (position, output) in outputs.outputs.iter().enumerate() {
        let source = block.final_output_values.get(position)
            .or_else(|| block.final_output_values.as_slice().first());
        if source.is_some_and(|source| expression_delivers_capture_root(&source.value)) {
            // Calls and literal construction already provide a temporary root
            // for this value; tail transfer carries that root to the caller.
            continue;
        }
        let footprint = closure_capture_layout::FootprintResolver {
            structs: state.structs, layouts: state.layouts, target: state.target_layout,
        }.describe(&output.ty)?;
        if footprint == closure_capture_layout::DescriptorFootprint::None {
            continue;
        }
        let value = extract_output(state, value, position)?;
        capture_transport_value(context, state, value, &output.ty, CaptureTransport::Hold)?;
    }
    Ok(())
}

fn register_global_capture_slot<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    slot: PointerValue<'ctx>,
    ty: &ScalarType,
    binding: &crate::ScalarBinding,
    position: usize,
) -> Result<(), String> {
    if state.capture_lifetimes.is_none() {
        return Ok(());
    }
    if state.capture_lifetimes.as_ref().is_some_and(|lifetime| lifetime.keep_exported_globals) {
        let footprint = closure_capture_layout::FootprintResolver {
            structs: state.structs, layouts: state.layouts, target: state.target_layout,
        }.describe(ty)?;
        let lifetime = state.capture_lifetimes.as_ref().expect("initialized module capture ownership");
        let roots = closure_capture_layout::CaptureRootTransaction {
            context, builder: state.builder, runtime: &lifetime.runtime,
        };
        // Reactor entry returns before exports execute; this root is owned
        // by a module slot, not by the call to its startup routine.
        roots.acquire(slot, &footprint)?;
    } else {
        register_capture_slot(context, state, slot, ty)?;
    }
    let source = match binding.output_source(position) {
        ScalarBindingOutput::Evaluate(expression) => expression,
        ScalarBindingOutput::ProjectPrimary { .. } => &binding.value,
    };
    if expression_delivers_capture_root(source) {
        release_consumed_capture_slot(context, state, slot, ty)?;
    }
    Ok(())
}

fn register_capture_slot<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    slot: PointerValue<'ctx>,
    ty: &ScalarType,
) -> Result<(), String> {
    let Some(capture) = &mut state.capture_lifetimes else { return Ok(()) };
    let footprint = closure_capture_layout::FootprintResolver {
        structs: state.structs, layouts: state.layouts, target: state.target_layout,
    }.describe(ty)?;
    capture.register_external_slot(context, state.builder, slot, footprint)
}

fn reserve_declared_capture<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    declaration: Option<wosy_syntax::ByteSpan>,
    ty: &ScalarType,
) -> Result<Option<closure_runtime::CaptureNode<'ctx>>, String> {
    let (Some(token), Some(lifetimes)) = (declaration, &mut state.capture_lifetimes)
    else { return Ok(None) };
    lifetimes.if_promoted(context, state.builder, state.module, token, ty, state.layouts, state.target_layout)
}

fn publish_declared_capture<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    node: Option<closure_runtime::CaptureNode<'ctx>>,
    ty: &ScalarType,
) -> Result<(), String> {
    let Some(node) = node else { return Ok(()) };
    let lifetimes = state.capture_lifetimes.take()
        .ok_or("promoted binding has no active owning consumer")?;
    let result = lifetimes.publish_typed(context, state, node, ty);
    state.capture_lifetimes = Some(lifetimes);
    result
}

fn store_binding_outputs<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    binding: &crate::ScalarBinding,
    value: EmitValue<'ctx>,
) -> Result<(), String> {
    if binding.is_allocation {
        let receiver = binding
            .receivers
            .first()
            .ok_or_else(|| "runtime allocation has no receiver".to_owned())?;
        let ScalarType::RuntimeArray { element, .. } = &receiver.ty else {
            return Err("allocation binding requires a runtime array type".to_owned());
        };
        let length = receiver
            .allocation_length
            .as_ref()
            .ok_or_else(|| "runtime allocation has no length".to_owned())?;
        let length = take_basic(emit_typed_expression(
            context,
            state,
            length,
            &ScalarType::U64,
        )?)?
        .into_int_value();
        install_local_runtime_array(context, state, binding, receiver, element, length)?;
        return Ok(());
    }
    if let ScalarExpression::Call { span, .. } = &binding.value {
        let receiver_tokens = state.regional_receiving_pairs.iter().filter(|(call, _, _, _)| call == span)
            .flat_map(|(_, owner, member, _)| [*owner, *member])
            .chain(state.regional_borrowed_pairs.iter().filter(|(call, _, _, _)| call == span)
                .map(|(_, _, member, _)| *member))
            .map(|position| binding.receivers.get(position).map(|receiver| receiver.name_span)
                .ok_or("typed region result has no matched receiver declaration"))
            .collect::<Result<Vec<_>, _>>()?;
        state.storage.track_capture_declarations(receiver_tokens);
    }
    if aggregate_transfer::store_received_binding(state, binding, &value)? {
        owner_receipt::capture_installed_field_binding(context, state, binding)?;
        return register_received_region_bindings(state, binding);
    }
    let receivers = binding_receivers(binding);
    for (position, (name, ty)) in receivers.iter().enumerate() {
        let value = extract_output(state, &value, position)?;
        if *ty == ScalarType::Unit {
            state.values.insert(name.clone(), EmitValue::Unit);
            continue;
        }
        let token = binding.receivers.get(position).map(|receiver| receiver.name_span);
        let promoted = reserve_declared_capture(context, state, token, ty)?;
        let slot = match promoted {
            Some(node) => node.payload,
            None => entry_storage_alloca(context, state, ty, name)?,
        };
        store_value(context, state, slot, ty, value)?;
        publish_declared_capture(context, state, promoted, ty)?;
        if promoted.is_none() {
            register_capture_slot(context, state, slot, ty)?;
        }
        if state.capture_lifetimes.is_some() {
            let source = match binding.output_source(position) {
                ScalarBindingOutput::Evaluate(expression) => expression,
                ScalarBindingOutput::ProjectPrimary { .. } => &binding.value,
            };
            if expression_delivers_capture_root(source) {
                // Source temporary has now published its rooted destination or
                // the managed cell edge. No extra descriptor copy is needed.
                release_consumed_capture_slot(context, state, slot, ty)?;
            }
        }
        state.storage.insert_with_token(name.clone(), (slot, ty.clone()), token);
        if binding.fallible_allocation_span.is_some() {
            state.storage.fallible_slots.insert(slot);
        }
        if matches!(ty, ScalarType::RuntimeArray { .. }) {
            let receiver = binding.receivers.get(position).ok_or("missing typed array receiver")?;
            ownership::associate_regional_storage(state, slot, ty, receiver.allocator.as_ref())?;
        }
        transition_runtime_array_binding_initialization(state, name, ty, &binding.value, position)?;
        let projected_owner = projected_installation(state, binding)
            .and_then(|(install, site)| state.projected_callers.call(site).map(|caller| (caller, install)))
            .is_some_and(|(caller, install)| caller.owns_binding_receiver(install, position));
        if !projected_owner {
            transition_automatic_return_result_binding_initialization(
                state,
                name,
                ty,
                &binding.value,
                position,
            )?;
        }
    }
    owner_receipt::capture_installed_field_binding(context, state, binding)?;
    register_received_region_bindings(state, binding)?;
    if matches!(&binding.value, ScalarExpression::Assignment(_)) {
        if let EmitValue::Aggregate { outputs, .. } = &value {
            for (position, ty) in outputs.iter().enumerate().skip(receivers.len()) {
                let previous = extract_output(state, &value, position)?;
                release_discarded_assignment_output(context, state, &binding.value, position, ty, previous)?;
            }
        }
    }
    Ok(())
}

fn register_region_projection<'ctx>(
    state: &mut EmitState<'ctx, '_>, member: PointerValue<'ctx>, root_type: ScalarType,
    owner: PointerValue<'ctx>, fields: &[crate::scalar::ScalarStructFieldId],
) -> Result<(), String> {
    if fields.is_empty() {
        state.storage.region_members.push((member, owner, root_type));
        return Ok(());
    }
    let mut ty = root_type;
    let mut offset = 0u64;
    for selected in fields {
        let ScalarType::Struct(id) = &ty else {
            return Err("regional return field does not belong to a record".into());
        };
        if id != &selected.structure { return Err("regional return field changed its declared record".into()); }
        let record = structure(state.structs, id.clone())?;
        let field = record.fields.get(selected.index).filter(|field| &field.id == selected)
            .ok_or("regional return field has no checked layout identity")?;
        let addition = state.layouts.field(selected).and_then(|layout| layout.offset)
            .ok_or("regional return field has no checked byte offset")?;
        offset = offset.checked_add(addition).ok_or("regional return field offset overflow")?;
        ty = field.ty.clone();
    }
    state.storage.region_subplaces.push((member, offset, owner, ty));
    Ok(())
}

fn register_startup_region_receivers<'ctx>(
    state: &mut EmitState<'ctx, '_>, binding: &crate::ScalarBinding,
) -> Result<(), String> {
    let ScalarExpression::Call { arguments, .. } = &binding.value else { return Ok(()); };
    if binding.output_origin != ScalarBindingOutputOrigin::SingleExpression { return Ok(()); }
    let Some(nodes) = state.initializer_nodes else { return Ok(()); };
    let Ok(target @ ModuleInitializationCallTarget::Direct { .. }) = nodes.target(&binding.value) else {
        return Ok(());
    };
    let selected = state.direct_aggregate_symbol(&binding.value, Some(target))?;
    let proven_entries = state.dynamic_owner_outputs;
    let Some(proven) = proven_entries.get(selected) else { return Ok(()); };
    let slot = |state: &EmitState<'ctx, '_>, position| -> Result<_, String> {
        let receiver: &crate::ScalarOutputReceiver = binding.receivers.get(position)
            .ok_or("received startup region has no typed receiver")?;
        let (global, ty) = state.globals.get(&receiver.name).ok_or("received startup region receiver is not in module storage")?;
        if ty != &receiver.ty { return Err("received startup region receiver changed type".into()); }
        Ok((global.as_pointer_value(), ty.clone()))
    };
    for (owner, member, fields) in &proven.regional_pairs {
        let (owner, _) = slot(state, *owner)?;
        let (member, ty) = slot(state, *member)?;
        register_region_projection(state, member, ty, owner, fields)?;
    }
    for (formal, member, fields) in &proven.regional_borrowed_returns {
        let Some(ScalarExpression::CheckedAddress { place: place @ ScalarPlace::Name { name, .. }, .. }) = arguments.get(*formal)
            else { return Err("startup borrowed region output has no exact owner place".into()); };
        if nodes.module_place_value(place).is_none() { return Err("startup borrowed region owner was not proved".into()); }
        let (global, owner) = state.globals.get(name).ok_or("startup borrowed region owner storage disappeared")?;
        if !matches!(owner, ScalarType::Struct(_)) { return Err("startup borrowed region owner lost its type".into()); }
        let (member, ty) = slot(state, *member)?;
        register_region_projection(state, member, ty, global.as_pointer_value(), fields)?;
    }
    Ok(())
}

fn register_received_region_bindings<'ctx>(
    state: &mut EmitState<'ctx, '_>, binding: &crate::ScalarBinding,
) -> Result<(), String> {
    let ScalarExpression::Call { span, .. } = &binding.value else { return Ok(()); };
    if binding.output_origin != ScalarBindingOutputOrigin::SingleExpression {
        return Ok(());
    }
    let rows = state.regional_receiving_pairs;
    let borrowed = state.regional_borrowed_pairs;
    let receiver_slot = |state: &EmitState<'ctx, '_>, position| -> Result<_, String> {
        let receiver: &crate::ScalarOutputReceiver = binding.receivers.get(position)
            .ok_or("received region has no authored receiver")?;
        let token = state.storage.authored_tokens.get(&receiver.name);
        if token != Some(&receiver.name_span) {
            return Err("received region place lost its declaration identity".into());
        }
        state.storage.get(&receiver.name).cloned().ok_or_else(|| "received region place has no storage".into())
    };
    for (_, owner, member, fields) in rows.iter().filter(|(call, _, _, _)| call == span) {
        let (owner, _) = receiver_slot(state, *owner)?;
        let (member, ty) = receiver_slot(state, *member)?;
        register_region_projection(state, member, ty, owner, fields)?;
    }
    for (_, owner, member, fields) in borrowed.iter().filter(|(call, _, _, _)| call == span) {
        let mut slots = state.storage.authored_tokens.iter()
            .filter(|(_, span)| **span == owner.declaration_span)
            .filter_map(|(name, _)| state.storage.get(name));
        let (address, ty) = slots.next().cloned().ok_or("borrowed result lost its owner's authored place")?;
        if slots.next().is_some() {
            return Err("borrowed result has ambiguous owner storage".into());
        }
        let backing = if matches!(ty, ScalarType::CheckedReference { .. }) {
            state.builder.build_load(address.get_type(), address, "borrowed_region_owner").map_err(builder_error)?.into_pointer_value()
        } else { address };
        let (member, ty) = receiver_slot(state, *member)?;
        register_region_projection(state, member, ty, backing, fields)?;
    }
    Ok(())
}

fn transition_automatic_return_result_binding_initialization(
    state: &mut EmitState<'_, '_>,
    name: &str,
    ty: &ScalarType,
    value: &ScalarExpression,
    output: usize,
) -> Result<(), String> {
    let ScalarType::CheckedReference { inner, .. } = ty else {
        return Ok(());
    };
    let (source, owner_flag) = match value {
        ScalarExpression::Assignment(assignment) => {
            let key = (assignment.span.start, assignment.span.end, output);
            let owner = *state.assignment_checked_receipts.get(&key)
                .ok_or_else(|| format!("missing previous checked owner at {:?}, output {output}", assignment.span))?;
            (owner.is_some(), owner)
        }
        ScalarExpression::Call { span, .. } => match state
            .checked_call_owners
            .get(&(span.start, span.end, output))
            .ok_or_else(|| format!("missing validated checked-call owner at {span:?}"))?
        {
            CheckedCallOwner::Fresh => (true, state.call_owner_receipts.get(&output).map(|receipt| receipt.owned())),
            CheckedCallOwner::Borrowed => (false, None),
            CheckedCallOwner::Mixed => (
                true,
                Some(
                    state
                        .call_owner_receipts
                        .get(&output)
                        .map(|receipt| receipt.owned())
                        .ok_or_else(|| format!("missing mixed-call owner flag at {span:?}"))?,
                ),
            ),
        },
        ScalarExpression::Name { name: source, .. } => (
            state.automatic_return_result_owners.contains_key(source),
            state.checked_owner_flags.get(source).copied(),
        ),
        _ => (false, None),
    };
    if source {
        let release = match value {
            ScalarExpression::Call { .. } => state.call_owner_receipts.get(&output).and_then(|receipt| receipt.release()),
            ScalarExpression::Name { name: source, .. } => state.checked_release_receipts.get(source).copied(),
            _ => None,
        };
        if let Some(release) = release {
            state.checked_release_receipts.insert(name.to_owned(), release);
        }
        if let Some(owner_flag) = owner_flag {
            state
                .checked_owner_flags
                .insert(name.to_owned(), owner_flag);
        }
        state.automatic_return_result_owners.insert(
            name.to_owned(),
            ScalarAutomaticReturnResult {
                aggregate_type: inner.as_ref().clone(),
                allocation_identity: ScalarAllocationIdentity {
                    binding: name.to_owned(),
                },
                state: ScalarAutomaticReturnResultState::Live,
            },
        );
        if let ScalarExpression::Name { name: source, .. } = value {
            state.automatic_return_result_owners.remove(source);
            state.checked_owner_flags.remove(source);
            state.checked_release_receipts.remove(source);
        }
    }
    Ok(())
}

fn release_automatic_return_result_owners<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    outer_owners: &BTreeMap<String, ScalarAutomaticReturnResult>,
) -> Result<(), String> {
    let owners = state
        .automatic_return_result_owners
        .keys()
        .filter(|name| !outer_owners.contains_key(*name))
        .cloned()
        .collect::<Vec<_>>();
    for name in owners {
        let (slot, ty) = state
            .storage
            .get(&name)
            .cloned()
            .ok_or_else(|| format!("missing automatic return-result storage for {name}"))?;
        let address = state
            .builder
            .build_load(
                basic_type(context, &ty, state.target_layout)?,
                slot,
                "return_result_owner",
            )
            .map_err(builder_error)?
            .into_pointer_value();
        let block = state
            .builder
            .get_insert_block()
            .ok_or_else(|| "missing return-result release block".to_owned())?;
        let function = block
            .get_parent()
            .ok_or_else(|| "missing return-result release function".to_owned())?;
        let free = context.append_basic_block(function, "return_result_release.live");
        let next = context.append_basic_block(function, "return_result_release.next");
        let mut is_live = state
            .builder
            .build_int_compare(
                IntPredicate::NE,
                address,
                address.get_type().const_null(),
                "return_result_release_live",
            )
            .map_err(builder_error)?;
        if let Some(flag) = state.checked_owner_flags.get(&name) {
            is_live = state
                .builder
                .build_and(is_live, *flag, "return_result_owned")
                .map_err(builder_error)?;
        }
        state
            .builder
            .build_conditional_branch(is_live, free, next)
            .map_err(builder_error)?;
        state.builder.position_at_end(free);
        let pointer = address;
        declare_core_runtime(context, state.module);
        if let Some(release) = state.checked_release_receipts.remove(&name) {
            let ScalarType::CheckedReference { inner, .. } = &ty else {
                return Err("returned receipt has no owning checked shape".into());
            };
            let backing = owner_receipt::ReturnedBacking::from_allocation(pointer, inner, release);
            owner_receipt::retire_returned_storage(context, state, backing)?;
        } else {
            let release = state
                .module
                .get_function(CORE_FREE_SYMBOL)
                .ok_or_else(|| "core free runtime declaration is missing".to_owned())?;
            state.builder.build_call(release, &[pointer.into()], "return_result_release")
                .map_err(builder_error)?;
        }
        state
            .builder
            .build_unconditional_branch(next)
            .map_err(builder_error)?;
        state.builder.position_at_end(next);
        state.automatic_return_result_owners.remove(&name);
        state.checked_owner_flags.remove(&name);
    }
    Ok(())
}

fn transition_runtime_array_binding_initialization(
    state: &mut EmitState<'_, '_>,
    name: &str,
    ty: &ScalarType,
    value: &ScalarExpression,
    output: usize,
) -> Result<(), String> {
    if !matches!(ty, ScalarType::RuntimeArray { .. }) {
        return Ok(());
    }
    let provenance = runtime_array_assignment_provenance(state, value, output)?;
    let owns = provenance.result.owns();
    state.runtime_array_owners.insert(name.into(), owns);
    state.runtime_array_allocations.insert(name.into(), false);
    if owns {
        if let Some(source) = provenance.source_name.filter(|source| source != name) {
            if let (Some((old, _)), Some((new, _))) =
                (state.storage.get(&source), state.storage.get(name))
            {
                let (old, new) = (*old, *new);
                for (member, _, _) in &mut state.storage.region_members {
                    if *member == old {
                        *member = new;
                    }
                }
            }
            state.runtime_array_owners.insert(source, false);
        }
    }
    Ok(())
}

fn runtime_array_assignment_provenance(
    state: &EmitState<'_, '_>,
    expression: &ScalarExpression,
    output: usize,
) -> Result<RuntimeArrayAssignmentProvenance, String> {
    Ok(match expression {
        ScalarExpression::Assignment(assignment) => {
            let key = (assignment.span.start, assignment.span.end, output);
            let owns = *state.assignment_array_receipts.get(&key)
                .ok_or_else(|| format!("missing previous array owner at {:?}, output {output}", assignment.span))?;
            RuntimeArrayAssignmentProvenance {
                result: if owns { RuntimeArrayResultProvenance::LocalOwner }
                    else { RuntimeArrayResultProvenance::ParameterAlias },
                source_name: None,
            }
        }
        ScalarExpression::Name { name, .. } if memory::named_fixed_array_type(state, name).is_some() => {
            RuntimeArrayAssignmentProvenance {
                result: RuntimeArrayResultProvenance::FreshCall,
                source_name: None,
            }
        }
        ScalarExpression::Name { name, .. } => RuntimeArrayAssignmentProvenance {
            result: if state
                .runtime_array_owners
                .get(name)
                .copied()
                .unwrap_or(false)
            {
                RuntimeArrayResultProvenance::LocalOwner
            } else {
                RuntimeArrayResultProvenance::ParameterAlias
            },
            source_name: Some(name.clone()),
        },
        ScalarExpression::Call { .. } if state.has_prepared_calls() => {
            let target = state
                .prepared_call(expression)?
                .expect("prepared call node");
            let result = if let PreparedCall::Indirect(call) = &target {
                let (_, outputs) = call.signature()
                    .ok_or("indirect array result lacks its prepared signature")?;
                if !outputs.outputs.get(output)
                    .is_some_and(|output| matches!(output.ty, ScalarType::RuntimeArray { .. }))
                {
                    return Err("indirect array result lacks its exact owning output lane".into());
                }
                // A runtime array result is owned by value in the ordinary
                // calling convention, including a returned moved formal.
                RuntimeArrayResultProvenance::FreshCall
            } else {
                target.symbol()
                    .and_then(|target| state.runtime_array_results.get(target))
                    .copied()
                    .unwrap_or(RuntimeArrayResultProvenance::FreshCall)
            };
            RuntimeArrayAssignmentProvenance { result, source_name: None }
        }
        ScalarExpression::Call {
            receiver,
            name,
            type_arguments,
            ..
        } => {
            let qualified = receiver
                .as_ref()
                .map_or_else(|| name.clone(), |receiver| format!("{receiver}.{name}"));
            let target = state.raw_call_symbol(expression, &qualified, type_arguments)?;
            RuntimeArrayAssignmentProvenance {
                result: target
                    .and_then(|target| state.runtime_array_results.get(target))
                    .copied()
                    .unwrap_or(RuntimeArrayResultProvenance::FreshCall),
                source_name: None,
            }
        }
        ScalarExpression::Member { .. }
        | ScalarExpression::ArrayLiteral { .. }
        | ScalarExpression::GeneratedArray { .. }
        | ScalarExpression::IndexedCall { .. }
        | ScalarExpression::If { .. }
        | ScalarExpression::Match { .. }
        | ScalarExpression::Block(_) => RuntimeArrayAssignmentProvenance {
            result: RuntimeArrayResultProvenance::FreshCall,
            source_name: None,
        },
        _ => RuntimeArrayAssignmentProvenance {
            result: RuntimeArrayResultProvenance::FixedWidening,
            source_name: None,
        },
    })
}

fn insert_function_result_provenance(
    runtime_array_results: &mut BTreeMap<String, RuntimeArrayResultProvenance>,
    dynamic_owner_outputs: &mut BTreeMap<String, ownership::CallableReturnOwners>,
    name: &str,
    function: &ScalarFunction,
    reference_cfg: &ScalarReferenceCfg,
) {
    if let Some(provenance) = function_runtime_array_result_provenance(function) {
        runtime_array_results.insert(name.into(), provenance);
    }
    dynamic_owner_outputs.insert(
        name.into(),
        ownership::callable_return_owners(function.span, reference_cfg),
    );
}

mod ownership;
mod owner_receipt;
use ownership::{
    binding_receivers, checked_call_owners, dynamic_return_outputs,
    emit_runtime_array_allocation, fresh_return_outputs, function_runtime_array_result_provenance,
    initialize_joined_return_bindings, joined_assignment_owners, joined_return_binding_types,
    release_scope_runtime_array_owners, return_bindings, transfer_runtime_array_return,
};
fn emit_project_binding_value<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    binding: &crate::ScalarBinding,
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    if binding.fallible_allocation_span.is_some() {
        if state.body_call_nodes.is_none() && state.initializer_nodes.is_none() {
            return Err("fallible destination has no bound ownership proof".into());
        }
        let [receiver] = binding.receivers.as_slice() else {
            return Err("fallible array materialization requires one destination".into());
        };
        let allocator = ownership::select_array_allocator(state, receiver.allocator.as_ref())?;
        let path = expression::ExpressionPath::Project { module, modules };
        return match &binding.value {
            ScalarExpression::ArrayLiteral { elements, .. } => memory::emit_fallible_array_literal(
                context, state, &receiver.ty, elements, path, allocator),
            ScalarExpression::GeneratedArray { factory, count, span } => memory::emit_generated_array_attempt(
                context, state, &receiver.ty, factory, count, *span, path, allocator, true),
            _ => Err("fallible array binding has no lowered physical attempt".into()),
        };
    }

    if let ScalarExpression::Assignment(assignment) = &binding.value {
        if binding.output_origin == ScalarBindingOutputOrigin::SingleExpression {
            return emit_project_assignment(context, state, assignment, module, modules, binding.receivers.len());
        }
    }
    if binding.output_origin == ScalarBindingOutputOrigin::SingleExpression
        && binding.receivers.len() > 1 && matches!(binding.value, ScalarExpression::Match { .. } | ScalarExpression::If { .. })
    {
        if let Some(result) = expression::emit_projected_branch_outputs(context, state, &binding.value,
            binding.receivers.len(), expression::ExpressionPath::Project { module, modules })? {
            return Ok(result);
        }
        return expression::emit_ordered_branch_outputs(context, state, &binding.value,
            &binding.output_sequence, expression::ExpressionPath::Project { module, modules });
    }
    if binding.output_sequence.outputs.len() == 1 {
        if let Some(allocator) = binding.receivers.first().and_then(|receiver| receiver.allocator.as_ref()) {
            return expression::emit_contextual_runtime_array_for(context, state, &binding.value, &binding.declared_type,
                expression::ExpressionPath::Project { module, modules }, ownership::select_array_allocator(state, Some(allocator))?);
        }
        return emit_project_typed_expression(
            context,
            state,
            &binding.value,
            &binding.declared_type,
            module,
            modules,
        );
    }
    match binding.output_origin {
        ScalarBindingOutputOrigin::SingleExpression => {
            emit_project_expression(context, state, &binding.value, module, modules)
        }
        ScalarBindingOutputOrigin::IndependentExpressions => {
            let values = binding
                .output_values
                .iter()
                .enumerate()
                .map(|(position, output)| {
                    let ScalarBindingOutput::Evaluate(expression) = binding.output_source(position)
                    else {
                        unreachable!("independent binding output evaluates its source");
                    };
                    if let Some(allocator) = binding.receivers.get(position).and_then(|receiver| receiver.allocator.as_ref()) {
                        expression::emit_contextual_runtime_array_for(context, state, expression, &output.ty,
                            expression::ExpressionPath::Project { module, modules }, ownership::select_array_allocator(state, Some(allocator))?)
                    } else {
                        emit_project_typed_expression(context, state, expression, &output.ty, module, modules)
                    }
                })
                .collect::<Result<Vec<_>, _>>()?;
            build_aggregate(context, state, &binding.output_sequence, values)
        }
    }
}

// A view, not a synthesized ScalarFunction: call/initializer tables verify
// the exact AST occurrence for both named and anonymous authored bodies.
struct EmissionBody<'syntax> {
    declaration: Option<&'syntax ScalarFunction>,
    signature: &'syntax ScalarType,
    parameters: &'syntax [String],
    parameter_spans: &'syntax [wosy_syntax::ByteSpan],
    body: &'syntax ScalarBlock,
    span: wosy_syntax::ByteSpan,
}

impl<'syntax> From<&'syntax ScalarFunction> for EmissionBody<'syntax> {
    fn from(value: &'syntax ScalarFunction) -> Self {
        Self {
            declaration: Some(value),
            signature: &value.signature,
            parameters: &value.parameters,
            parameter_spans: &value.parameter_spans,
            body: &value.body,
            span: value.span,
        }
    }
}

impl<'syntax> From<crate::scalar::control::AuthoredLexicalOccurrence<'syntax>> for EmissionBody<'syntax> {
    fn from(value: crate::scalar::control::AuthoredLexicalOccurrence<'syntax>) -> Self {
        use crate::scalar::control::AuthoredLexicalOccurrence as Occurrence;
        match value {
            Occurrence::Declaration(function) => function.into(),
            Occurrence::Literal(literal, signature) => Self {
                declaration: None,
                signature,
                parameters: &literal.parameters,
                parameter_spans: &literal.parameter_spans,
                body: &literal.body,
                span: literal.span,
            },
        }
    }
}

fn emit_function<'ctx, 'module>(
    prepared_render: bool,
    aggregate_plan: Option<&'module crate::scalar::ClosedBody>,
    context: &'ctx Context,
    builder: &'ctx Builder<'ctx>,
    functions: &'ctx BTreeMap<String, FunctionValue<'ctx>>,
    call_targets: &'ctx BTreeMap<String, String>,
    signatures: &'ctx BTreeMap<String, ScalarType>,
    runtime_array_results: &'ctx BTreeMap<String, RuntimeArrayResultProvenance>,
    dynamic_owner_outputs: &'ctx BTreeMap<String, ownership::CallableReturnOwners>,
    globals: &'module BTreeMap<String, GlobalStorage<'ctx>>,
    function: EmissionBody<'_>,
    generic_substitutions: Option<&'module BTreeMap<String, ScalarType>>,
    reference_cfg: &'module ScalarReferenceCfg,
    body_call_nodes: Option<&'module CallableBodyCallNodes<'module>>,
    lexical_frame: Option<&closure_cells::LexicalFrameInput<'ctx, 'module>>,
    lexical_entries: Option<&'module closure_cells::LexicalEntries<'ctx, 'module>>,
    capture_plan: Option<(&'module closure_cells::CapturePromotionIndex, &wosy_syntax::SourceIdentity)>,
    initializer_symbols: &'module InitializerSymbols,
    name: &str,
    names: &'module ModuleNames<'ctx, 'module>,
    module: &'module Module<'ctx>,
    structs: &'module [&'module ScalarStruct],
    layouts: &'module crate::scalar::layout::ScalarLayoutIndex<'module>,
    target_layout: ScalarTargetLayout,
) -> Result<(), String> {
    let emitted_signature = if let (Some(_), Some(substitutions)) = (lexical_frame, generic_substitutions) {
        Cow::Owned(crate::scalar::substitute_type(function.signature, substitutions))
    } else {
        Cow::Borrowed(function.signature)
    };
    let function = EmissionBody { signature: &emitted_signature, ..function };
    let value = match lexical_frame {
        Some(frame) => frame.entry,
        None => *functions.get(name).ok_or_else(|| format!("unknown LLVM function {name}"))?,
    };
    let entry = context.append_basic_block(value, "entry");
    builder.position_at_end(entry);
    let (fresh_return_outputs, branch_return_outputs) =
        fresh_return_outputs(function.signature, function.body, function.span, reference_cfg)?;
    let joined_bindings = joined_return_binding_types(function.signature, &branch_return_outputs)?;
    let joined_assignment_owners =
        joined_assignment_owners(function.span, reference_cfg, &joined_bindings)?;
    let capture_lifetimes = capture_plan
        .map(|(plan, source)| closure_lifetimes::CaptureLifetimes::new(
            context, module, plan, source, function.span, name,
        )).transpose()?;
    let mut state = EmitState {
        generic_substitutions,
        prepared_render,
        aggregate: aggregate_transfer::AggregateEmitter::new(
            aggregate_plan,
            value,
            function.parameters.len(),
        )?,
        initializer_aggregate: None,
        initializer_nodes: None,
        body_call_nodes,
        lexical_entries,
        scalar_value_entry: false,
        scalar_value_forward: None,
        scalar_value_startup: None,
        scalar_value_initializer: None,
        capture_lifetimes,

        initializer_symbols: Some(initializer_symbols),
        builder,
        module,
        functions,
        call_targets,
        signatures,
        runtime_array_results,
        dynamic_owner_outputs,
        values: BTreeMap::new(),
        storage: StorageBindings::default(),
        return_bindings: return_bindings(function.body),
        fresh_return_outputs,
        branch_return_outputs,
        joined_return_bindings: BTreeMap::new(),
        joined_assignment_owners,
        return_output_types: match function.signature {
            ScalarType::Callable { outputs, .. } => outputs
                .outputs
                .iter()
                .map(|output| output.ty.clone())
                .collect(),
            _ => return Err("function has no callable signature".to_owned()),
        },
        checked_call_owners: checked_call_owners(reference_cfg)?,
        indirect_checked_returns: ownership::indirect_checked_returns(reference_cfg),
        checked_owner_flags: BTreeMap::new(),
        checked_release_receipts: BTreeMap::new(),
        call_owner_receipts: BTreeMap::new(),
        return_owner_flags: BTreeMap::new(),
        return_owner_slots: BTreeMap::new(),
        runtime_branches: None,
        projected_producer: None,
        projected_callers: owner_receipt::ProjectedBodyRoutes::empty(),
        selected_return_places: HashMap::new(),
        regional_receiving_pairs: &reference_cfg.regional_receiving_pairs,
        regional_borrowed_pairs: &reference_cfg.regional_borrowed_pairs,
        runtime_array_owners: BTreeMap::new(),
        assignment_array_receipts: HashMap::new(),
        assignment_checked_receipts: HashMap::new(),
        projected_previous_borrowed: projected_previous_borrowed(reference_cfg),
        runtime_array_allocations: BTreeMap::new(),
        runtime_array_live: BTreeMap::new(),
        mutable_runtime_allocations: mutable_runtime_allocations(reference_cfg),
        invalidations: resolved_invalidations(reference_cfg)?,
        automatic_return_result_owners: BTreeMap::new(),
        globals: &names.globals,
        all_globals: globals,
        module_nominal_lifetimes: Vec::new(),
        unit_values: &names.unit_values,
        project_names: None,
        structs,
        layouts,
        target_layout,
        next_literal: 0,
        next_block: 0,
    };
    if let Some(entries) = lexical_entries {
        entries.track_storage(&mut state.storage);
    }
    if let Some(lifetimes) = &mut state.capture_lifetimes {
        lifetimes.enter_scope();
    }
    if let Some(frame) = lexical_frame {
        frame.install(context, builder, &mut state.storage)?;
        if let Some(lifetimes) = &mut state.capture_lifetimes {
            frame.forward_promoted_cells(context, builder, &mut lifetimes.live, lifetimes.plan, &state.storage)?;
        }
    }
    state.storage.track_capture_declarations(reference_cfg.regional_borrowed_pairs.iter()
        .map(|(_, owner, _, _)| owner.declaration_span));
    initialize_joined_return_bindings(context, &mut state, joined_bindings)?;
    if let ScalarType::Callable { parameters, .. } = function.signature {
        let mut owner_outputs = dynamic_return_outputs(function.span, reference_cfg);
        if aggregate_plan.is_some_and(|plan| plan.dependent_checked_backing.is_some()) {
            owner_outputs.insert(0);
        }
        owner_receipt::bind_whole_owner_outputs(
            value, parameters.len(), owner_outputs, &mut state.return_owner_slots,
        )?;
        for (index, parameter) in parameters.iter().enumerate() {
            let argument = value
                .get_nth_param(index as u32)
                .ok_or_else(|| "missing function parameter".to_owned())?;
            let token = function.parameter_spans.get(index).copied();
            let promoted = reserve_declared_capture(context, &mut state, token, parameter)?;
            let slot = if let Some(node) = promoted {
                node.payload
            } else {
                let (storage, alignment) =
                    storage_type_and_alignment(context, parameter, layouts, target_layout)?;
                let slot = builder
                    .build_alloca(storage, &function.parameters[index])
                    .map_err(builder_error)?;
                align_storage_alloca(slot, alignment)?;
                slot
            };
            store_value(context, &mut state, slot, parameter, EmitValue::Basic(argument))?;
            publish_declared_capture(context, &mut state, promoted, parameter)?;
            if promoted.is_none() {
                register_capture_slot(context, &mut state, slot, parameter)?;
            }
            state.storage.insert_with_token(
                function.parameters[index].clone(), (slot, parameter.clone()), token,
            );
            if matches!(parameter, ScalarType::RuntimeArray { .. }) {
                state
                    .runtime_array_owners
                    .insert(function.parameters[index].clone(), true);
                state
                    .runtime_array_allocations
                    .insert(function.parameters[index].clone(), false);
            }
        }
    }
    let outputs = match function.signature {
        ScalarType::Callable { outputs, .. } => outputs,
        _ => return Err("function has no callable signature".into()),
    };
    if let (None, None, Some(declaration)) = (lexical_frame, &state.capture_lifetimes, function.declaration) {
        if !aggregate_plan.is_some_and(|plan| plan.input.is_some() || plan.ordinary_result || !plan.ordinary_calls.is_empty()) && !value.get_type().get_return_type().is_some_and(|ty| ty.is_array_type()) && self_tail::eligible(context, &state, value, declaration, reference_cfg) {
            return self_tail::emit(context, &mut state, value, declaration, None);
        }
    }
    let single_output = if state.capture_lifetimes.is_none() && function.body.items.len() == 1 {
        function.body.final_expressions().next()
    } else {
        None
    };
    let result = match single_output {
        Some((expression, _))
            if !aggregate_plan.is_some_and(|plan| plan.input.is_some() || plan.ordinary_result || !plan.ordinary_calls.is_empty()) && !value.get_type().get_return_type().is_some_and(|ty| ty.is_array_type()) && canonical_tail_if(function.body, BlockEmission::Return(outputs), false).is_none()
              && (outputs.outputs.len() == 1 || (function.body.tail_match().is_none() && function.body.tail_assignment().is_none())) =>
        {
            if outputs.outputs.len() == 1 {
                emit_typed_expression(context, &mut state, expression, &outputs.outputs[0].ty)?
            } else {
                let value = emit_expression(context, &mut state, expression)?;
                if !matches!(value, EmitValue::Aggregate { .. }) && outputs
                    .outputs
                    .iter()
                    .all(|output| output.ty == outputs.outputs[0].ty)
                {
                    build_aggregate(
                        context,
                        &mut state,
                        outputs,
                        vec![value; outputs.outputs.len()],
                    )?
                } else {
                    value
                }
            }
        }
        _ => emit_block_at(
            context,
            &mut state,
            function.body,
            BlockEmission::Return(outputs),
        )?,
    };
    if let Some((expression, _)) = single_output {
        if let [output] = outputs.outputs.as_slice() {
            transfer_runtime_array_return(&mut state, function.body, expression, &output.ty);
        }
        for output in state.return_owner_slots.keys().copied().collect::<Vec<_>>() {
            record_forwarded_return_owner(context, &mut state, expression, output)?;
        }
    }
    if let Some(lifetime) = &mut state.capture_lifetimes {
        lifetime.leave_external_scope(context, builder)?;
    }
    release_scope_runtime_array_owners(context, &mut state, &BTreeMap::new())?;
    release_automatic_return_result_owners(context, &mut state, &BTreeMap::new())?;
    if let Some(lifetime) = &mut state.capture_lifetimes {
        lifetime.leave_managed_scope(builder)?;
    }
    if let Some(returned) =
        aggregate_transfer::finish_return(&mut state)?
    {
        return Ok(returned);
    }
    emit_return(context, &mut state, result, outputs)
}

fn emit_main<'ctx, 'module>(
    prepared_render: bool,
    keep_exported_globals: bool,
    capture_plan: Option<(&'module closure_cells::CapturePromotionIndex, &wosy_syntax::SourceIdentity)>,
    lexical_entries: Option<&'module closure_cells::LexicalEntries<'ctx, 'module>>,
    initializer_plan: Option<&'module crate::scalar::ClosedInitializer>,
    context: &'ctx Context,
    builder: &'ctx Builder<'ctx>,
    functions: &'ctx BTreeMap<String, FunctionValue<'ctx>>,
    call_targets: &'ctx BTreeMap<String, String>,
    signatures: &'ctx BTreeMap<String, ScalarType>,
    runtime_array_results: &'ctx BTreeMap<String, RuntimeArrayResultProvenance>,
    dynamic_owner_outputs: &'ctx BTreeMap<String, ownership::CallableReturnOwners>,
    globals: &'module BTreeMap<String, GlobalStorage<'ctx>>,
    names: &'module ModuleNames<'ctx, 'module>,
    items: &[ScalarItem],
    initialization_region: &ModuleInitializationRegion,
    initializer_nodes: Option<&'module InitializerCallNodes<'module>>,
    initializer_symbols: &'module InitializerSymbols,
    module: &'module Module<'ctx>,
    structs: &'module [&'module ScalarStruct],
    layouts: &'module crate::scalar::layout::ScalarLayoutIndex<'module>,
    target_layout: ScalarTargetLayout,
) -> Result<(), String> {
    let main = *functions
        .get("main")
        .ok_or_else(|| "missing main".to_owned())?;
    let entry = context.append_basic_block(main, "entry");
    builder.position_at_end(entry);
    let mut capture_lifetimes = capture_plan.map(|(plan, source)| {
        closure_lifetimes::CaptureLifetimes::new(
            context, module, plan, source, wosy_syntax::ByteSpan::new(0, 0), "main",
        )
    }).transpose()?;
    if let Some(lifetimes) = &mut capture_lifetimes {
        lifetimes.enter_scope();
        lifetimes.keep_exported_globals = keep_exported_globals;
    }
    let mut state = EmitState {
        generic_substitutions: None,
        prepared_render,
        aggregate: None,
        initializer_aggregate: initializer_plan.map(aggregate_transfer::InitializerEmitter::new),
        initializer_nodes,
        body_call_nodes: None,
        lexical_entries,
        scalar_value_entry: false,
        scalar_value_forward: None,
        scalar_value_startup: None,
        scalar_value_initializer: None,
        capture_lifetimes,

        initializer_symbols: Some(initializer_symbols),
        builder,
        module,
        functions,
        call_targets,
        signatures,
        runtime_array_results,
        dynamic_owner_outputs,
        values: BTreeMap::new(),
        storage: StorageBindings::default(),
        return_bindings: BTreeMap::new(),
        fresh_return_outputs: BTreeSet::new(),
        branch_return_outputs: BTreeMap::new(),
        joined_return_bindings: BTreeMap::new(),
        joined_assignment_owners: BTreeMap::new(),
        return_output_types: Vec::new(),
        checked_call_owners: BTreeMap::new(),
        indirect_checked_returns: BTreeSet::new(),
        checked_owner_flags: BTreeMap::new(),
        checked_release_receipts: BTreeMap::new(),
        call_owner_receipts: BTreeMap::new(),
        return_owner_flags: BTreeMap::new(),
        return_owner_slots: BTreeMap::new(),
        runtime_branches: None,
        projected_producer: None,
        projected_callers: owner_receipt::ProjectedBodyRoutes::empty(),
        selected_return_places: HashMap::new(),
        regional_receiving_pairs: &[],
        regional_borrowed_pairs: &[],
        runtime_array_owners: BTreeMap::new(),
        assignment_array_receipts: HashMap::new(),
        assignment_checked_receipts: HashMap::new(),
        projected_previous_borrowed: BTreeSet::new(),
        runtime_array_allocations: BTreeMap::new(),
        runtime_array_live: BTreeMap::new(),
        mutable_runtime_allocations: BTreeSet::new(),
        invalidations: BTreeMap::new(),
        automatic_return_result_owners: BTreeMap::new(),
        globals: &names.globals,
        all_globals: globals,
        module_nominal_lifetimes: Vec::new(),
        unit_values: &names.unit_values,
        project_names: None,
        structs,
        layouts,
        target_layout,
        next_literal: 0,
        next_block: 0,
    };
    for step in &initialization_region.steps {
        match (&step.kind, &items[step.item]) {
            (ModuleInitializationStepKind::BindingInitialization, ScalarItem::Binding(binding)) => {
                if binding.is_raw_uninitialized() {
                    continue;
                }
                if emit_nominal_module_binding(context, &mut state, binding, expression::ExpressionPath::Single)? {
                    continue;
                }
                if aggregate_transfer::emit_initializer_binding(context, &mut state, binding, None)? {
                    continue;
                }
                if binding.is_allocation {
                    initialize_runtime_array_global(context, &mut state, binding, |state, length| {
                        emit_typed_expression(context, state, length, &ScalarType::U64)
                    })?;
                    continue;
                }
                let value = emit_binding_value(context, &mut state, binding)?;
                for (position, (name, ty)) in binding_receivers(binding).iter().enumerate() {
                    if *ty == ScalarType::Unit {
                        continue;
                    }
                    let value = extract_output(&mut state, &value, position)?;
                    let (global, _) = state
                        .globals
                        .get(name)
                        .cloned()
                        .ok_or_else(|| format!("unknown LLVM global {name}"))?;
                    store_value(context, &mut state, global.as_pointer_value(), ty, value)?;
                    register_global_capture_slot(
                        context, &mut state, global.as_pointer_value(), ty, binding, position,
                    )?;
                    if matches!(ty, ScalarType::RuntimeArray { .. }) {
                        if binding.fallible_allocation_span.is_some() {
                            state.storage.fallible_slots.insert(global.as_pointer_value());
                        }
                        let receiver = binding.receivers.get(position).ok_or("startup array lost its declared receiver")?;
                        ownership::associate_regional_storage(&mut state, global.as_pointer_value(), ty, receiver.allocator.as_ref())?;
                        state
                            .storage
                            .insert(name.clone(), (global.as_pointer_value(), ty.clone()));
                    }
                    transition_runtime_array_binding_initialization(
                        &mut state,
                        name,
                        ty,
                        &binding.value,
                        position,
                    )?;
                }
                register_startup_region_receivers(&mut state, binding)?;
            }
            (ModuleInitializationStepKind::ExecutableItem, ScalarItem::Executable(item)) => {
                emit_block_item(context, &mut state, item)?;
            }
            (ModuleInitializationStepKind::NamespaceDispatch { .. }, ScalarItem::Namespace(_)) => {}
            _ => panic!(
                "module initialization step disagrees with item {} in {:?}",
                step.item, initialization_region.source,
            ),
        }
    }
    aggregate_transfer::finish_initializer(&mut state)?;
    if let Some(lifetime) = &mut state.capture_lifetimes {
        lifetime.leave_external_scope(context, builder)?;
    }
    release_scope_runtime_array_owners(context, &mut state, &BTreeMap::new())?;
    release_automatic_return_result_owners(context, &mut state, &BTreeMap::new())?;
    if !keep_exported_globals {
        for (anchor, ty, _) in std::mem::take(&mut state.module_nominal_lifetimes).into_iter().rev() {
            ownership::finish_module_nominal(context, &mut state, anchor, &ty)?;
        }
    }
    if let Some(lifetime) = &mut state.capture_lifetimes {
        lifetime.leave_managed_scope(builder)?;
    }
    builder
        .build_return(Some(&context.i32_type().const_zero()))
        .map_err(builder_error)?;
    Ok(())
}

fn emit_project_function<'ctx, 'module>(
    prepared_render: bool,
    aggregate_plan: Option<&'module crate::scalar::ClosedBody>,
    value_entry: Option<(FunctionValue<'ctx>, Option<(usize, FunctionValue<'ctx>)>)>,
    projected: (
        Option<&'module owner_receipt::ProjectedProducerDefinition<'module>>,
        Vec<owner_receipt::ProjectedCallerCase<'module>>,
    ),
    runtime_branches: Option<&'module PreparedBodyView>,
    context: &'ctx Context,
    builder: &'ctx Builder<'ctx>,
    functions: &'ctx BTreeMap<String, FunctionValue<'ctx>>,
    call_targets: &'ctx BTreeMap<String, String>,
    signatures: &'ctx BTreeMap<String, ScalarType>,
    runtime_array_results: &'ctx BTreeMap<String, RuntimeArrayResultProvenance>,
    dynamic_owner_outputs: &'ctx BTreeMap<String, ownership::CallableReturnOwners>,
    function: EmissionBody<'_>,
    generic_substitutions: Option<&'module BTreeMap<String, ScalarType>>,
    reference_cfg: &'module ScalarReferenceCfg,
    body_call_nodes: Option<&'module CallableBodyCallNodes<'module>>,
    lexical_frame: Option<&closure_cells::LexicalFrameInput<'ctx, 'module>>,
    lexical_entries: Option<&'module closure_cells::LexicalEntries<'ctx, 'module>>,
    capture_plan: Option<(&'module closure_cells::CapturePromotionIndex, &wosy_syntax::SourceIdentity)>,
    initializer_symbols: &'module InitializerSymbols,
    source_module: &ScalarModule,
    modules: &[&'module ScalarModule],
    globals: &'module BTreeMap<String, GlobalStorage<'ctx>>,
    project_names: &'module ProjectNames<'ctx, 'module>,
    names: &'module ModuleNames<'ctx, 'module>,
    name: &str,
    module: &'module Module<'ctx>,
    structs: &'module [&'module ScalarStruct],
    layouts: &'module crate::scalar::layout::ScalarLayoutIndex<'module>,
    target_layout: ScalarTargetLayout,
) -> Result<(), String> {
    let (projected_definition, projected_cases) = projected;
    let relay_lanes = owner_receipt::compose_relay_layout(&projected_cases)?;
    let emitted_signature = if let (Some(_), Some(substitutions)) = (lexical_frame, generic_substitutions) {
        Cow::Owned(crate::scalar::substitute_type(function.signature, substitutions))
    } else {
        Cow::Borrowed(function.signature)
    };
    let function = EmissionBody { signature: &emitted_signature, ..function };
    let value = if let Some((entry, _)) = value_entry { entry } else { match lexical_frame {
        Some(frame) => frame.entry,
        None => *functions.get(name).ok_or_else(|| format!("unknown LLVM function {name}"))?,
    }};
    let entry = context.append_basic_block(value, "entry");
    builder.position_at_end(entry);
    let ordinary_returns = || fresh_return_outputs(function.signature, function.body, function.span, reference_cfg);
    let (fresh_return_outputs, branch_return_outputs) = if let Some(definition) = projected_definition {
        let physical = definition.lanes.iter().filter_map(|&(lane, shape)|
            matches!(shape, crate::scalar::OwnerResultSlot::Projected | crate::scalar::OwnerResultSlot::ProjectedArray).then_some(lane)).collect();
        (physical, ownership::ReturnBranches::new())
    } else if relay_lanes.is_some() {
        (BTreeSet::new(), ownership::ReturnBranches::new())
    } else {
        ordinary_returns()?
    };
    let joined_bindings = joined_return_binding_types(function.signature, &branch_return_outputs)?;
    let joined_assignment_owners =
        joined_assignment_owners(function.span, reference_cfg, &joined_bindings)?;
    let capture_lifetimes = capture_plan
        .map(|(plan, source)| closure_lifetimes::CaptureLifetimes::new(
            context, module, plan, source, function.span, name,
        )).transpose()?;
    let mut state = EmitState {
        generic_substitutions,
        prepared_render,
        aggregate: aggregate_transfer::AggregateEmitter::new(
            aggregate_plan,
            value,
            function.parameters.len(),
        )?,
        initializer_aggregate: None,
        initializer_nodes: None,
        body_call_nodes,
        lexical_entries,
        scalar_value_entry: value_entry.is_some(),
        scalar_value_forward: value_entry.and_then(|(_, forward)| forward),
        scalar_value_startup: None,
        scalar_value_initializer: None,
        capture_lifetimes,

        initializer_symbols: Some(initializer_symbols),
        builder,
        module,
        functions,
        call_targets,
        signatures,
        runtime_array_results,
        dynamic_owner_outputs,
        values: BTreeMap::new(),
        storage: StorageBindings::default(),
        return_bindings: return_bindings(function.body),
        fresh_return_outputs,
        branch_return_outputs,
        joined_return_bindings: BTreeMap::new(),
        joined_assignment_owners,
        return_output_types: match function.signature {
            ScalarType::Callable { outputs, .. } => outputs
                .outputs
                .iter()
                .map(|output| output.ty.clone())
                .collect(),
            _ => return Err("function has no callable signature".to_owned()),
        },
        checked_call_owners: checked_call_owners(reference_cfg)?,
        indirect_checked_returns: ownership::indirect_checked_returns(reference_cfg),
        checked_owner_flags: BTreeMap::new(),
        checked_release_receipts: BTreeMap::new(),
        call_owner_receipts: BTreeMap::new(),
        return_owner_flags: BTreeMap::new(),
        return_owner_slots: BTreeMap::new(),
        runtime_branches,
        projected_producer: projected_definition.map(|definition| definition.bind_body(
            body_call_nodes.ok_or("projected producer has no prepared body nodes")?, function.body,
        )).transpose()?,
        projected_callers: owner_receipt::ProjectedBodyRoutes::bind(projected_cases)?,
        selected_return_places: HashMap::new(),
        regional_receiving_pairs: &reference_cfg.regional_receiving_pairs,
        regional_borrowed_pairs: &reference_cfg.regional_borrowed_pairs,
        runtime_array_owners: BTreeMap::new(),
        assignment_array_receipts: HashMap::new(),
        assignment_checked_receipts: HashMap::new(),
        projected_previous_borrowed: projected_previous_borrowed(reference_cfg),
        runtime_array_allocations: BTreeMap::new(),
        runtime_array_live: BTreeMap::new(),
        mutable_runtime_allocations: mutable_runtime_allocations(reference_cfg),
        invalidations: resolved_invalidations(reference_cfg)?,
        automatic_return_result_owners: BTreeMap::new(),
        globals: &names.globals,
        all_globals: globals,
        module_nominal_lifetimes: Vec::new(),
        unit_values: &names.unit_values,
        project_names: Some(project_names),
        structs,
        layouts,
        target_layout,
        next_literal: 0,
        next_block: 0,
    };
    if let Some(entries) = lexical_entries {
        entries.track_storage(&mut state.storage);
    }
    if let Some(lifetimes) = &mut state.capture_lifetimes {
        lifetimes.enter_scope();
    }
    if let Some(frame) = lexical_frame {
        frame.install(context, builder, &mut state.storage)?;
        if let Some(lifetimes) = &mut state.capture_lifetimes {
            frame.forward_promoted_cells(context, builder, &mut lifetimes.live, lifetimes.plan, &state.storage)?;
        }
    }
    state.storage.track_capture_declarations(reference_cfg.regional_borrowed_pairs.iter()
        .map(|(_, owner, _, _)| owner.declaration_span));
    initialize_joined_return_bindings(context, &mut state, joined_bindings)?;
    if let ScalarType::Callable { parameters, .. } = function.signature {
        let mut whole = || {
            let mut owner_outputs = dynamic_return_outputs(function.span, reference_cfg);
            if aggregate_plan.is_some_and(|plan| plan.dependent_checked_backing.is_some()) {
                owner_outputs.insert(0);
            }
            owner_receipt::bind_whole_owner_outputs(
                value, parameters.len(), owner_outputs.into_iter().filter(|_| value_entry.is_none()),
                &mut state.return_owner_slots,
            )
        };
        if let Some(lanes) = projected_definition.map(|row| row.lanes.as_slice()).or(relay_lanes.as_deref()) {
            if value_entry.is_some() {
                return Err("this projected producer needs the corresponding private entry ABI".into());
            }
            owner_receipt::bind_owner_outputs(context, builder, value, parameters.len(), lanes.iter().copied(),
                &mut state.return_owner_slots)?;
        } else {
            whole()?;
        }
        for (index, parameter) in parameters.iter().enumerate() {
            let argument = value
                .get_nth_param(index as u32)
                .ok_or_else(|| "missing function parameter".to_owned())?;
            let token = function.parameter_spans.get(index).copied();
            let promoted = reserve_declared_capture(context, &mut state, token, parameter)?;
            let slot = if let Some(node) = promoted {
                node.payload
            } else {
                let (storage, alignment) =
                    storage_type_and_alignment(context, parameter, layouts, target_layout)?;
                let slot = builder
                    .build_alloca(storage, &function.parameters[index])
                    .map_err(builder_error)?;
                align_storage_alloca(slot, alignment)?;
                slot
            };
            store_value(context, &mut state, slot, parameter, EmitValue::Basic(argument))?;
            publish_declared_capture(context, &mut state, promoted, parameter)?;
            if promoted.is_none() {
                register_capture_slot(context, &mut state, slot, parameter)?;
            }
            state.storage.insert_with_token(
                function.parameters[index].clone(), (slot, parameter.clone()), token,
            );
            if matches!(parameter, ScalarType::RuntimeArray { .. }) {
                state
                    .runtime_array_owners
                    .insert(function.parameters[index].clone(), true);
                state
                    .runtime_array_allocations
                    .insert(function.parameters[index].clone(), false);
            }
        }
    }
    let outputs = match function.signature {
        ScalarType::Callable { outputs, .. } => outputs,
        _ => return Err("function has no callable signature".into()),
    };
    if let (None, None, Some(declaration)) = (lexical_frame, &state.capture_lifetimes, function.declaration) {
        if !aggregate_plan.is_some_and(|plan| plan.input.is_some() || plan.ordinary_result || !plan.ordinary_calls.is_empty()) && !value.get_type().get_return_type().is_some_and(|ty| ty.is_array_type()) && self_tail::eligible(context, &state, value, declaration, reference_cfg) {
                return self_tail::emit(
                    context,
                    &mut state,
                    value,
                    declaration,
                    Some(ProjectCallScope {
                        module: source_module,
                        modules,
                    }),
                );
            }
    }
    let relays = state.projected_callers.relay().is_some();
    let single_output = if state.capture_lifetimes.is_none() && function.body.items.len() == 1 && !relays {
        function.body.final_expressions().next()
    } else {
        None
    };
    let result = match single_output {
        Some((expression, _))
            if !aggregate_plan.is_some_and(|plan| plan.input.is_some() || plan.ordinary_result || !plan.ordinary_calls.is_empty()) && !value.get_type().get_return_type().is_some_and(|ty| ty.is_array_type()) && canonical_tail_if(function.body, BlockEmission::Return(outputs), false).is_none()
              && (outputs.outputs.len() == 1 || (function.body.tail_match().is_none() && function.body.tail_assignment().is_none())) =>
        {
            if outputs.outputs.len() == 1 {
                emit_project_typed_expression(
                    context,
                    &mut state,
                    expression,
                    &outputs.outputs[0].ty,
                    source_module,
                    modules,
                )?
            } else {
                let value = emit_project_expression(
                    context,
                    &mut state,
                    expression,
                    source_module,
                    modules,
                )?;
                if !matches!(value, EmitValue::Aggregate { .. }) && outputs
                    .outputs
                    .iter()
                    .all(|output| output.ty == outputs.outputs[0].ty)
                {
                    build_aggregate(
                        context,
                        &mut state,
                        outputs,
                        vec![value; outputs.outputs.len()],
                    )?
                } else {
                    value
                }
            }
        }
        _ => emit_project_block_at(
            context,
            &mut state,
            function.body,
            source_module,
            modules,
            BlockEmission::Return(outputs),
        )?,
    };
    if let Some((expression, _)) = single_output {
        if let [output] = outputs.outputs.as_slice() {
            transfer_runtime_array_return(&mut state, function.body, expression, &output.ty);
        }
        for output in state.return_owner_slots.keys().copied().collect::<Vec<_>>() {
            record_forwarded_return_owner(context, &mut state, expression, output)?;
        }
    }
    if let Some(lifetime) = &mut state.capture_lifetimes {
        lifetime.leave_external_scope(context, builder)?;
    }
    release_scope_runtime_array_owners(context, &mut state, &BTreeMap::new())?;
    release_automatic_return_result_owners(context, &mut state, &BTreeMap::new())?;
    if let Some(lifetime) = &mut state.capture_lifetimes {
        lifetime.leave_managed_scope(builder)?;
    }
    if let Some(returned) =
        aggregate_transfer::finish_return(&mut state)?
    {
        return Ok(returned);
    }
    {
        state.projected_callers.verify_consumed()?;
        if let Some(producer) = state.projected_producer.as_ref() {
            producer.verify_field_publications()?;
        }
    }
    emit_return(context, &mut state, result, outputs)
}

fn emit_project_main<'ctx, 'module>(
    prepared_render: bool,
    keep_exported_globals: bool,
    projected_startup: HashMap<wosy_syntax::SourceIdentity, Vec<owner_receipt::ProjectedCallerCase<'module>>>,
    runtime_exclusions: Option<&'module PreparedBodyViews>,
    capture_plan: Option<(&'module closure_cells::CapturePromotionIndex, &wosy_syntax::SourceIdentity)>,
    startup_entries: &[Option<&'module closure_cells::LexicalEntries<'ctx, 'module>>],
    scalar_value_startup: &'module HashMap<wosy_syntax::SourceIdentity, BTreeMap<usize, FunctionValue<'ctx>>>,
    aggregates: &'module crate::scalar::ClosedAggregates,
    context: &'ctx Context,
    builder: &'ctx Builder<'ctx>,
    functions: &'ctx BTreeMap<String, FunctionValue<'ctx>>,
    call_targets: &'ctx BTreeMap<String, String>,
    signatures: &'ctx BTreeMap<String, ScalarType>,
    runtime_array_results: &'ctx BTreeMap<String, RuntimeArrayResultProvenance>,
    dynamic_owner_outputs: &'ctx BTreeMap<String, ownership::CallableReturnOwners>,
    modules: &[&ScalarModule],
    regions: &[&ModuleInitializationRegion],
    names: &'module ProjectNames<'ctx, 'module>,
    initializer_nodes: Option<&'module [InitializerCallNodes<'module>]>,
    initializer_symbols: &'module InitializerSymbols,
    globals: &'module BTreeMap<String, GlobalStorage<'ctx>>,
    module: &'module Module<'ctx>,
    structs: &'module [&'module ScalarStruct],
    layouts: &'module crate::scalar::layout::ScalarLayoutIndex<'module>,
    target_layout: ScalarTargetLayout,
) -> Result<(), String> {
    let main = *functions
        .get("main")
        .ok_or_else(|| "missing main".to_owned())?;
    let entry = context.append_basic_block(main, "entry");
    builder.position_at_end(entry);
    let empty_globals = GlobalNames(BTreeMap::new(), Vec::new(), Vec::new());
    let empty_unit_values = BTreeSet::new();
    let mut capture_lifetimes = capture_plan.map(|(plan, source)| {
        closure_lifetimes::CaptureLifetimes::new(
            context, module, plan, source, wosy_syntax::ByteSpan::new(0, 0), "main",
        )
    }).transpose()?;
    if let Some(lifetimes) = &mut capture_lifetimes {
        lifetimes.enter_scope();
        lifetimes.keep_exported_globals = keep_exported_globals;
    }
    let mut state = EmitState {
        generic_substitutions: None,
        prepared_render,
        aggregate: None,
        initializer_aggregate: None,
        initializer_nodes: None,
        body_call_nodes: None,
        lexical_entries: None,
        scalar_value_entry: false,
        scalar_value_forward: None,
        scalar_value_startup: Some(scalar_value_startup),
        scalar_value_initializer: None,
        capture_lifetimes,

        initializer_symbols: Some(initializer_symbols),
        builder,
        module,
        functions,
        call_targets,
        signatures,
        runtime_array_results,
        dynamic_owner_outputs,
        values: BTreeMap::new(),
        storage: StorageBindings::default(),
        return_bindings: BTreeMap::new(),
        fresh_return_outputs: BTreeSet::new(),
        branch_return_outputs: BTreeMap::new(),
        joined_return_bindings: BTreeMap::new(),
        joined_assignment_owners: BTreeMap::new(),
        return_output_types: Vec::new(),
        checked_call_owners: BTreeMap::new(),
        indirect_checked_returns: BTreeSet::new(),
        checked_owner_flags: BTreeMap::new(),
        checked_release_receipts: BTreeMap::new(),
        call_owner_receipts: BTreeMap::new(),
        return_owner_flags: BTreeMap::new(),
        return_owner_slots: BTreeMap::new(),
        runtime_branches: None,
        projected_producer: None,
        projected_callers: owner_receipt::ProjectedBodyRoutes::empty(),
        selected_return_places: HashMap::new(),
        regional_receiving_pairs: &[],
        regional_borrowed_pairs: &[],
        runtime_array_owners: BTreeMap::new(),
        assignment_array_receipts: HashMap::new(),
        assignment_checked_receipts: HashMap::new(),
        projected_previous_borrowed: BTreeSet::new(),
        runtime_array_allocations: BTreeMap::new(),
        runtime_array_live: BTreeMap::new(),
        mutable_runtime_allocations: BTreeSet::new(),
        invalidations: BTreeMap::new(),
        automatic_return_result_owners: BTreeMap::new(),
        globals: &empty_globals,
        all_globals: globals,
        module_nominal_lifetimes: Vec::new(),
        unit_values: &empty_unit_values,
        project_names: Some(names),
        structs,
        layouts,
        target_layout,
        next_literal: 0,
        next_block: 0,
    };
    let mut initialized = vec![false; modules.len()];
    initialize_project_module(
        context,
        &mut state,
        aggregates,
        0,
        modules,
        regions,
        names,
        initializer_nodes,
        startup_entries,
        &mut initialized,
        &projected_startup,
        runtime_exclusions,
    )?;
    if projected_startup.keys().any(|source| names.positions.get(source).is_none_or(|&position| !initialized[position])) {
        return Err("an initializer ownership plan did not execute its prepared module".into());
    }
    if let Some(lifetime) = &mut state.capture_lifetimes {
        lifetime.leave_external_scope(context, builder)?;
    }
    release_scope_runtime_array_owners(context, &mut state, &BTreeMap::new())?;
    release_automatic_return_result_owners(context, &mut state, &BTreeMap::new())?;
    if !keep_exported_globals {
        for (anchor, ty, _) in std::mem::take(&mut state.module_nominal_lifetimes).into_iter().rev() {
            ownership::finish_module_nominal(context, &mut state, anchor, &ty)?;
        }
    }
    if let Some(lifetime) = &mut state.capture_lifetimes {
        lifetime.leave_managed_scope(builder)?;
    }
    builder
        .build_return(Some(&context.i32_type().const_zero()))
        .map_err(builder_error)?;
    Ok(())
}

fn initialize_runtime_array_global<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    binding: &crate::ScalarBinding,
    emit_length: impl FnOnce(
        &mut EmitState<'ctx, 'module>,
        &ScalarExpression,
    ) -> Result<EmitValue<'ctx>, String>,
) -> Result<(), String> {
    let receiver = binding
        .receivers
        .first()
        .ok_or_else(|| "runtime allocation has no receiver".to_owned())?;
    let ScalarType::RuntimeArray { element, .. } = &receiver.ty else {
        return Err("allocation binding requires a runtime array type".to_owned());
    };
    let length = receiver
        .allocation_length
        .as_ref()
        .ok_or_else(|| "runtime allocation has no length".to_owned())?;
    let length = take_basic(emit_length(state, length)?)?.into_int_value();
    let (_, descriptor) = ownership::emit_array_binding_backing(
        context, state, element, length, ownership::select_array_allocator(state, receiver.allocator.as_ref())?,
    )?;
    let (global, _) = state
        .globals
        .get(&receiver.name)
        .ok_or_else(|| format!("unknown LLVM global {}", receiver.name))?;
    let storage = global.as_pointer_value();
    state.builder.build_store(storage, descriptor).map_err(builder_error)?;
    state.storage.insert(receiver.name.clone(), (storage, receiver.ty.clone()));
    state.runtime_array_owners.insert(receiver.name.clone(), true);
    state.runtime_array_allocations.insert(receiver.name.clone(), false);
    ownership::associate_regional_storage(state, storage, &receiver.ty, receiver.allocator.as_ref())?;
    Ok(())
}

fn emit_nominal_module_binding<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>,
    binding: &crate::ScalarBinding, path: expression::ExpressionPath<'_>,
) -> Result<bool, String> {
    if !has_module_nominal_storage(binding) {
        return Ok(false);
    }
    let [receiver] = binding.receivers.as_slice() else { unreachable!() };
    let (global, _) = state.globals.get(&receiver.name).ok_or("materialized module binding lost storage")?;
    let anchor = global.as_pointer_value();
    let allocation = ownership::install_materialized_binding(context, state, receiver, &binding.value, path,
        binding.fallible_allocation_span.is_some())?.storage;
    state.builder.build_store(anchor, allocation.pointer).map_err(builder_error)?;
    if !state.storage.region_members.iter().any(|(member, _, _)| *member == allocation.pointer) {
        ownership::store_module_nominal_release(context, state, *global, allocation.release)?;
        state.module_nominal_lifetimes.push((*global, receiver.ty.clone(),
            binding.fallible_allocation_span.is_some()));
    }
    Ok(true)
}

fn initialize_project_module<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    aggregates: &'module crate::scalar::ClosedAggregates,
    position: usize,
    modules: &[&'module ScalarModule],
    regions: &[&ModuleInitializationRegion],
    names: &'module ProjectNames<'ctx, 'module>,
    initializer_nodes: Option<&'module [InitializerCallNodes<'module>]>,
    startup_entries: &[Option<&'module closure_cells::LexicalEntries<'ctx, 'module>>],
    initialized: &mut [bool],
    projected_startup: &HashMap<wosy_syntax::SourceIdentity, Vec<owner_receipt::ProjectedCallerCase<'module>>>,
    runtime_exclusions: Option<&'module PreparedBodyViews>,
) -> Result<(), String> {
    let module = modules[position];
    let region = regions[position];
    assert_eq!(region.source, module.source);
    if std::mem::replace(&mut initialized[position], true) {
        return Ok(());
    }

    aggregate_transfer::initializer_namespace_edge(state)?;
    let previous_projected = std::mem::replace(&mut state.projected_callers,
        owner_receipt::ProjectedBodyRoutes::bind(projected_startup.get(&module.source).into_iter().flatten().cloned())?);
    let previous_aggregate = std::mem::replace(&mut state.initializer_aggregate,
        aggregates.initializer(&module.source).map(aggregate_transfer::InitializerEmitter::new));
    let previous_nodes = state.initializer_nodes;
    let previous_runtime_branches = state.runtime_branches;
    state.runtime_branches = runtime_exclusions.and_then(|exclusions| exclusions.get(&(
        crate::SemanticExecutionAddress::ModuleInitialization((&module.source).into()), None,
    )));
    let previous_scalar_values = state.scalar_value_initializer;
    state.scalar_value_initializer = state.scalar_value_startup.and_then(|rules| rules.get(&module.source));
    state.initializer_nodes = initializer_nodes.map(|nodes| &nodes[position]);
    let previous_entries = std::mem::replace(&mut state.lexical_entries, startup_entries[position]);
    let previous_declaring = state.capture_lifetimes.as_mut()
        .map(|lifetime| lifetime.select_initializer(&module.source)).transpose()?;


    let values = std::mem::take(&mut state.values);
    let storage = std::mem::take(&mut state.storage);
    let runtime_array_owners = std::mem::take(&mut state.runtime_array_owners);
    let runtime_array_allocations = std::mem::take(&mut state.runtime_array_allocations);
    let runtime_array_live = std::mem::take(&mut state.runtime_array_live);
    let automatic_return_result_owners = std::mem::take(&mut state.automatic_return_result_owners);
    let checked_owner_flags = std::mem::take(&mut state.checked_owner_flags);
    let mut checked_release_receipts = std::mem::take(&mut state.checked_release_receipts);
    let current_globals = std::mem::replace(&mut state.globals, &names.scopes[position].globals);
    let current_unit_values =
        std::mem::replace(&mut state.unit_values, &names.scopes[position].unit_values);

    for step in &region.steps {
        match (&step.kind, &module.items[step.item]) {
            (
                ModuleInitializationStepKind::NamespaceDispatch {
                    binding,
                    binding_span,
                    target,
                },
                ScalarItem::Namespace(namespace),
            ) => {
                assert_eq!(binding, &namespace.binding);
                assert_eq!(*binding_span, namespace.binding_span);
                let NamespaceTarget::Bound(target) = target else {
                    return Err(format!("unknown namespace binding {binding}"));
                };
                let &position = names.positions
                    .get(target)
                    .ok_or_else(|| format!("missing namespace target {}", target.path))?;
                initialize_project_module(
                    context,
                    state,
                    aggregates,
                    position,
                    modules,
                    regions,
                    names,
                    initializer_nodes,
                    startup_entries,
                    initialized,
                    projected_startup,
                    runtime_exclusions,
                )?;
            }
            (ModuleInitializationStepKind::BindingInitialization, ScalarItem::Binding(binding)) => {
                if binding.is_raw_uninitialized() {
                    continue;
                }
                if emit_nominal_module_binding(context, state, binding, expression::ExpressionPath::Project { module, modules })? {
                    continue;
                }
                if aggregate_transfer::emit_initializer_binding(context, state, binding, Some((module, modules)))? {
                    continue;
                }
                if binding.is_allocation {
                    initialize_runtime_array_global(context, state, binding, |state, length| {
                        emit_project_typed_expression(
                            context, state, length, &ScalarType::U64, module, modules,
                        )
                    })?;
                    continue;
                }
                aggregate_transfer::prepare_ordinary_initializer_binding(state, binding, &module.source)?;
                let value = emit_project_binding_value(context, state, binding, module, modules)?;
                for (position, (name, ty)) in binding_receivers(binding).iter().enumerate() {
                    if *ty == ScalarType::Unit {
                        continue;
                    }
                    let value = extract_output(state, &value, position)?;
                    let (global, _) = state
                        .globals
                        .get(name)
                        .ok_or_else(|| format!("unknown LLVM global {name}"))?;
                    store_value(context, state, global.as_pointer_value(), ty, value)?;
                    register_global_capture_slot(
                        context, state, global.as_pointer_value(), ty, binding, position,
                    )?;
                    if matches!(ty, ScalarType::RuntimeArray { .. }) {
                        if binding.fallible_allocation_span.is_some() {
                            state.storage.fallible_slots.insert(global.as_pointer_value());
                        }
                        let receiver = binding.receivers.get(position).ok_or("startup array lost its declared receiver")?;
                        ownership::associate_regional_storage(state, global.as_pointer_value(), ty, receiver.allocator.as_ref())?;
                        state
                            .storage
                            .insert(name.clone(), (global.as_pointer_value(), ty.clone()));
                    }
                    transition_runtime_array_binding_initialization(
                        state,
                        name,
                        ty,
                        &binding.value,
                        position,
                    )?;
                }
                register_startup_region_receivers(state, binding)?;
                if let Some((nodes, site)) = state.initializer_nodes.and_then(|nodes| {
                    let install = nodes.semantic_binding_install(binding)?;
                    Some((nodes, state.projected_callers.installed_at(install)?))
                }) {
                    let caller = state.projected_callers.call_mut(site).ok_or("missing anchored startup transport")?;
                    caller.finish_startup_binding(context, state.builder, nodes, binding)?;
                }
            }
            (ModuleInitializationStepKind::ExecutableItem, ScalarItem::Executable(item)) => {
                emit_project_block_item(context, state, item, module, modules)?;
            }
            _ => panic!(
                "module initialization step disagrees with item {} in {:?}",
                step.item, module.source,
            ),
        }
    }

    aggregate_transfer::finish_initializer(state)?;
    state.initializer_aggregate = previous_aggregate;
    state.initializer_nodes = previous_nodes;
    state.runtime_branches = previous_runtime_branches;
    state.scalar_value_initializer = previous_scalar_values;
    state.lexical_entries = previous_entries;
    if let (Some(previous), Some(lifetime)) = (previous_declaring, state.capture_lifetimes.as_mut()) {
        lifetime.restore_initializer(previous);
    }

    state.globals = current_globals;
    state.unit_values = current_unit_values;
    state.values = values;
    let mut retained_storage = storage;
    retained_storage.entries.extend(
        std::mem::take(&mut state.storage.entries)
            .into_iter()
            .map(|(name, storage)| (project_runtime_array_name(&module.source, &name), storage)),
    );
    state.storage = retained_storage;
    let mut retained_owners = runtime_array_owners;
    retained_owners.extend(
        std::mem::take(&mut state.runtime_array_owners)
            .into_iter()
            .map(|(name, owner)| (project_runtime_array_name(&module.source, &name), owner)),
    );
    state.runtime_array_owners = retained_owners;
    let mut retained_allocations = runtime_array_allocations;
    retained_allocations.extend(
        std::mem::take(&mut state.runtime_array_allocations)
            .into_iter()
            .map(|(name, allocation)| {
                (
                    project_runtime_array_name(&module.source, &name),
                    allocation,
                )
            }),
    );
    state.runtime_array_allocations = retained_allocations;
    let mut retained_live = runtime_array_live;
    retained_live.extend(
        std::mem::take(&mut state.runtime_array_live)
            .into_iter()
            .map(|(name, slot)| (project_runtime_array_name(&module.source, &name), slot)),
    );
    state.runtime_array_live = retained_live;
    let mut retained_return_results = automatic_return_result_owners;
    retained_return_results.extend(std::mem::take(&mut state.automatic_return_result_owners));
    state.automatic_return_result_owners = retained_return_results;
    checked_release_receipts.extend(std::mem::take(&mut state.checked_release_receipts));
    state.checked_release_receipts = checked_release_receipts;
    state.checked_owner_flags = checked_owner_flags;
    {
        state.projected_callers.verify_consumed()?;
        state.projected_callers = previous_projected;
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum BlockEmission<'a, 'ctx> {
    Ordinary,
    ContextualNumeric(&'a ScalarType),
    ContextualAggregate(&'a ScalarType),
    QualifiedArray(&'a ScalarType, ownership::ArrayAllocatorSelection<'ctx>),
    Return(&'a crate::ScalarOutputSequence),
    TailArm(&'a crate::ScalarOutputSequence),
}

impl<'a, 'ctx> BlockEmission<'a, 'ctx> {
    fn contextual_value_type(self) -> Option<&'a ScalarType> {
        match self {
            Self::ContextualNumeric(ty) | Self::ContextualAggregate(ty) | Self::QualifiedArray(ty, _) => Some(ty),
            Self::Return(outputs) | Self::TailArm(outputs) => match outputs.outputs.as_slice() {
                [output]
                    if integer_width(&output.ty).is_some()
                        || matches!(output.ty, ScalarType::F32 | ScalarType::F64 | ScalarType::Struct(_)
                            | ScalarType::RuntimeArray { .. } | ScalarType::Callable { .. } | ScalarType::RawPointer(_)) =>
                {
                    Some(&output.ty)
                }
                _ => None,
            },
            Self::Ordinary => None,
        }
    }

    fn return_outputs(self) -> Option<&'a crate::ScalarOutputSequence> {
        match self {
            Self::Return(outputs) | Self::TailArm(outputs) => Some(outputs),
            _ => None,
        }
    }

    fn ordered_outputs(self) -> Option<&'a crate::ScalarOutputSequence> {
        match self {
            Self::Return(outputs) | Self::TailArm(outputs) if outputs.outputs.len() > 1 => {
                Some(outputs)
            }
            _ => None,
        }
    }

    fn explicit_ordered_outputs(
        self,
        block: &ScalarBlock,
    ) -> Result<Option<&'a crate::ScalarOutputSequence>, String> {
        let expression_count = block.final_output_values.len();
        // A forwarded call already produces the aggregate, rather than one
        // scalar member to insert for each written output expression.
        if expression_count == 1 && matches!(block.final_expressions().next(), Some((ScalarExpression::Call { .. }, _))) {
            return Ok(None);
        }
        let outputs = match self {
            Self::TailArm(outputs) if outputs.outputs.len() > 1 => outputs,
            Self::Return(outputs) if expression_count > 1 && outputs.outputs.len() > 1 => outputs,
            _ => return Ok(None),
        };
        Ok(Some(outputs))
    }
}

struct CanonicalTailIf<'syntax, 'signature> {
    condition: &'syntax ScalarExpression,
    then_branch: &'syntax ScalarBlock,
    else_branch: &'syntax ScalarBlock,
    outputs: &'signature crate::ScalarOutputSequence,
}

fn canonical_tail_if<'syntax, 'signature, 'ctx>(
    block: &'syntax ScalarBlock,
    emission: BlockEmission<'signature, 'ctx>,
    inline: bool,
) -> Option<CanonicalTailIf<'syntax, 'signature>> {
    let outputs = if inline { emission.return_outputs()? } else { emission.ordered_outputs()? };
    if block.final_output_values.len() != 1 {
        return None;
    }
    let (expression, _) = block.final_expressions().next()?;
    match expression {
        ScalarExpression::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => Some(CanonicalTailIf {
            condition,
            then_branch,
            else_branch,
            outputs,
        }),
        _ => None,
    }
}

fn emit_block<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    block: &ScalarBlock,
) -> Result<EmitValue<'ctx>, String> {
    emit_block_at(context, state, block, BlockEmission::Ordinary)
}

fn emit_block_at<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    block: &ScalarBlock,
    emission: BlockEmission<'_, 'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    if let Some(lifetimes) = &mut state.capture_lifetimes {
        lifetimes.enter_scope();
    }
    let storage_scope = state.storage.enter_scope();
    let values = state.values.clone();
    let runtime_array_owners = state.runtime_array_owners.clone();
    let runtime_array_allocations = state.runtime_array_allocations.clone();
    let runtime_array_live = state.runtime_array_live.clone();
    let automatic_return_result_owners = state.automatic_return_result_owners.clone();
    let checked_owner_flags = state.checked_owner_flags.clone();
    let checked_release_receipts = state.checked_release_receipts.clone();
    let final_start = block.items.len() - block.final_output_values.len();
    for item in &block.items[..final_start] {
        emit_block_item(context, state, item)?;
    }
    let result = if final_start < block.items.len() || matches!(emission, BlockEmission::TailArm(_)) {
        emit_final_outputs(context, state, block, emission)?
    } else {
        EmitValue::Unit
    };
    let result = finish_block_return(context, state, block, result, emission)?;
    if state.capture_lifetimes.is_some()
        && state.builder.get_insert_block().and_then(|b| b.get_terminator()).is_none()
        && !matches!(result, EmitValue::Unit)
    {
        if let Some(outputs) = emission.return_outputs() {
            capture_transport_return(context, state, block, &result, outputs)?;
        } else {
            let contextual = emission.contextual_value_type();
            let outputs = crate::ScalarOutputSequence {
                span: block.span,
                outputs: block.final_output_values.iter().map(|value| crate::ScalarOutput {
                    ty: contextual.unwrap_or(&value.ty).clone(), span: value.span,
                }).collect(),
            };
            capture_transport_return(context, state, block, &result, &outputs)?;
        }
    }
    if let BlockEmission::Return(outputs) = emission {
        aggregate_transfer::commit_return(context, state, &result, outputs)?;
    }
    if let Some(lifetime) = &mut state.capture_lifetimes {
        lifetime.leave_external_scope(context, state.builder)?;
    }
    aggregate_transfer::release_scope(context, state, block)?;
    release_scope_runtime_array_owners(context, state, &runtime_array_owners)?;
    ownership::release_scope_inline_array_owners(context, state, block, &storage_scope)?;
    // Retire a selected physical object separately from its nested values.
    ownership::release_scope_named_objects(context, state, &storage_scope, None)?;
    if matches!(emission, BlockEmission::Return(_)) {
        aggregate_transfer::release_checked_backing(context, state)?;
    }
    release_automatic_return_result_owners(context, state, &automatic_return_result_owners)?;
    if matches!(emission, BlockEmission::TailArm(_)) {
        aggregate_transfer::release_failure_allocation(context, state, block)?;
        aggregate_transfer::publish_checked_backing_arm(context, state, block)?;
    }
    if let Some(lifetimes) = &mut state.capture_lifetimes {
        lifetimes.leave_managed_scope(state.builder)?;
    }
    state.storage.leave_scope(storage_scope);
    state.values = values;
    state.runtime_array_owners = runtime_array_owners
        .into_iter()
        .map(|(name, owner)| {
            let updated = *state.runtime_array_owners.get(&name).unwrap_or(&owner);
            (name, updated)
        })
        .collect();
    state.runtime_array_allocations = runtime_array_allocations;
    state.runtime_array_live = runtime_array_live;
    state.automatic_return_result_owners = automatic_return_result_owners;
    state.checked_owner_flags = checked_owner_flags;
    state.checked_release_receipts = checked_release_receipts;
    Ok(result)
}

fn emit_project_block<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    block: &ScalarBlock,
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    emit_project_block_at(
        context,
        state,
        block,
        module,
        modules,
        BlockEmission::Ordinary,
    )
}

fn emit_project_block_at<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    block: &ScalarBlock,
    module: &ScalarModule,
    modules: &[&ScalarModule],
    emission: BlockEmission<'_, 'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    if let Some(lifetimes) = &mut state.capture_lifetimes {
        lifetimes.enter_scope();
    }
    let storage_scope = state.storage.enter_scope();
    let values = state.values.clone();
    let runtime_array_owners = state.runtime_array_owners.clone();
    let runtime_array_allocations = state.runtime_array_allocations.clone();
    let runtime_array_live = state.runtime_array_live.clone();
    let automatic_return_result_owners = state.automatic_return_result_owners.clone();
    let checked_owner_flags = state.checked_owner_flags.clone();
    let checked_release_receipts = state.checked_release_receipts.clone();
    let final_start = block.items.len() - block.final_output_values.len();
    for item in &block.items[..final_start] {
        match item {
        ScalarBlockItem::LocalFunction(declaration) => {
                closure_cells::emit_declaration(context, state, declaration)?;
            }
            ScalarBlockItem::LocalBinding(_) => {
                emit_project_block_item(context, state, item, module, modules)?;
            }
            ScalarBlockItem::Expression(expression) => {
                if expression::emit_projected_branch_outputs(context, state, expression, 0,
                    expression::ExpressionPath::Project { module, modules })?.is_none() {
                    emit_project_expression(context, state, expression, module, modules)?;
                }
            }
            ScalarBlockItem::Assignment(_) => {
                emit_project_block_item(context, state, item, module, modules)?;
            }
        }
    }
    let result = if final_start < block.items.len() || matches!(emission, BlockEmission::TailArm(_)) {
        emit_project_final_outputs(context, state, block, module, modules, emission)?
    } else {
        EmitValue::Unit
    };
    let result = finish_block_return(context, state, block, result, emission)?;
    if state.capture_lifetimes.is_some()
        && state.builder.get_insert_block().and_then(|b| b.get_terminator()).is_none()
        && !matches!(result, EmitValue::Unit)
    {
        if let Some(outputs) = emission.return_outputs() {
            capture_transport_return(context, state, block, &result, outputs)?;
        } else {
            let contextual = emission.contextual_value_type();
            let outputs = crate::ScalarOutputSequence {
                span: block.span,
                outputs: block.final_output_values.iter().map(|value| crate::ScalarOutput {
                    ty: contextual.unwrap_or(&value.ty).clone(), span: value.span,
                }).collect(),
            };
            capture_transport_return(context, state, block, &result, &outputs)?;
        }
    }
    if let BlockEmission::Return(outputs) = emission {
        aggregate_transfer::commit_return(context, state, &result, outputs)?;
    }
    if let Some(lifetime) = &mut state.capture_lifetimes {
        lifetime.leave_external_scope(context, state.builder)?;
    }
    aggregate_transfer::release_scope(context, state, block)?;
    release_scope_runtime_array_owners(context, state, &runtime_array_owners)?;
    ownership::release_scope_inline_array_owners(context, state, block, &storage_scope)?;
    // Retire a selected physical object separately from its nested values.
    if let Some((nodes, site)) = state.body_call_nodes.and_then(|nodes| {
        let endpoint = nodes.semantic_scope_exit(block)?;
        Some((nodes, state.projected_callers.leaving_at(endpoint)?))
    }) {
        let mut caller = state.projected_callers.remove(site).ok_or("missing anchored ownership route")?;
        caller.finish_scope(context, state, nodes, block)?;
        state.projected_callers.replace(caller);
    } else if state.body_call_nodes.is_none() {
        if let Some((leave, site)) = state.initializer_nodes.and_then(|nodes| {
            let leave = nodes.semantic_scope_exit(block)?;
            Some((leave, state.projected_callers.leaving_at(leave)?))
        }) {
            let caller = state.projected_callers.call_mut(site).ok_or("missing anchored startup scope route")?;
            caller.finish_retained_scope(context, state.builder, leave)?;
        }
    }
    let prepared_exit = state.body_call_nodes.and_then(|nodes| nodes.semantic_scope_exit(block))
        .or_else(|| state.initializer_nodes.and_then(|nodes| nodes.semantic_scope_exit(block)));
    ownership::release_scope_named_objects(context, state, &storage_scope, prepared_exit)?;
    if matches!(emission, BlockEmission::Return(_)) {
        aggregate_transfer::release_checked_backing(context, state)?;
    }
    release_automatic_return_result_owners(context, state, &automatic_return_result_owners)?;
    if matches!(emission, BlockEmission::TailArm(_)) {
        aggregate_transfer::release_failure_allocation(context, state, block)?;
        aggregate_transfer::publish_checked_backing_arm(context, state, block)?;
    }
    if let Some(lifetimes) = &mut state.capture_lifetimes {
        lifetimes.leave_managed_scope(state.builder)?;
    }
    state.storage.leave_scope(storage_scope);
    state.values = values;
    state.runtime_array_owners = runtime_array_owners
        .into_iter()
        .map(|(name, owner)| {
            let updated = *state.runtime_array_owners.get(&name).unwrap_or(&owner);
            (name, updated)
        })
        .collect();
    state.runtime_array_allocations = runtime_array_allocations;
    state.runtime_array_live = runtime_array_live;
    state.automatic_return_result_owners = automatic_return_result_owners;
    state.checked_owner_flags = checked_owner_flags;
    state.checked_release_receipts = checked_release_receipts;
    Ok(result)
}

fn final_output_expression(block: &ScalarBlock, position: usize) -> &ScalarExpression {
    let first_output = block.items.len() - block.final_output_values.len();
    let ScalarBlockItem::Expression(expression) = &block.items[first_output + position] else {
        unreachable!("canonical final output is an expression item")
    };
    expression
}

fn emit_final_outputs<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    block: &ScalarBlock,
    emission: BlockEmission<'_, 'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    if let (Some(expression), Some(outputs)) = (block.tail_assignment(), emission.ordered_outputs()) {
        let ScalarExpression::Assignment(assignment) = expression else { unreachable!() };
        let arity = outputs.outputs.len();
        let previous = emit_assignment(context, state, assignment, arity)?;
        let values = (0..arity).map(|position| {
            record_forwarded_return_owner(context, state, expression, position)?;
            extract_output(state, &previous, position)
        }).collect::<Result<Vec<_>, String>>()?;
        if let EmitValue::Aggregate { outputs: prior, .. } = &previous {
            for (position, ty) in prior.iter().enumerate().skip(arity) {
                let value = extract_output(state, &previous, position)?;
                release_discarded_assignment_output(context, state, expression, position, ty, value)?;
            }
        }
        return build_aggregate(context, state, outputs, values);
    }
    if let (Some(expression), Some(outputs)) = (block.tail_match(), emission.ordered_outputs()) {
        if let Some(result) = expression::emit_projected_branch_outputs(context, state, expression,
            outputs.outputs.len(), expression::ExpressionPath::Single)? {
            return Ok(result);
        }
        return expression::emit_ordered_branch_outputs(context, state, expression, outputs, expression::ExpressionPath::Single);
    }
    let inline = emission.return_outputs().is_some() && return_memory::inline_return_storage(state).is_some();
    if let Some(tail) = canonical_tail_if(block, emission, inline) {
        return expression::emit_authored_if(
            context,
            state,
            tail.condition,
            tail.then_branch,
            tail.else_branch,
            expression::ExpressionPath::Single,
            |state, branch| {
                emit_block_at(context, state, branch, BlockEmission::TailArm(tail.outputs))
            },
        );
    }
    if inline && block.final_output_values.len() == 1 {
        if let ScalarExpression::Block(nested) = final_output_expression(block, 0) {
            return emit_block_at(context, state, nested, BlockEmission::TailArm(emission.return_outputs().unwrap()));
        }
    }
    if let Some(outputs) = emission.explicit_ordered_outputs(block)? {
        return emit_ordered_final_outputs(context, state, block, outputs, None);
    }
    if block.final_output_values.len() == 1 {
        let output = &block.final_output_values[0];
        let expression = final_output_expression(block, 0);
        if matches!(expression, ScalarExpression::Call { .. }) {
            if !inline {
                transfer_runtime_array_return(state, block, expression, &output.ty);
            }
            transfer_automatic_return_result(state, expression);
            let value = emit_expression(context, state, expression)?;
            if !state
                .branch_return_outputs
                .contains_key(&(block.span.start, block.span.end))
            {
                record_forwarded_return_owner(context, state, expression, output.position)?;
            }
            return Ok(value);
        }
        let ty = if inline {
            let [declared] = emission.return_outputs().expect("inline result declaration").outputs.as_slice() else {
                return Err("invalid fixed copy return arity".into());
            };
            &declared.ty
        } else {
            emission.contextual_value_type().unwrap_or(&output.ty)
        };
        let snapshot = if matches!(expression, ScalarExpression::IndexedRead { .. }) {
            aggregate_transfer::emit_checked_ordinary_snapshot(context, state, expression, None)?
        } else {
            None
        };
        let value = match (snapshot, emission) {
            (Some(value), _) => value,
            (None, BlockEmission::QualifiedArray(_, allocator)) =>
                expression::emit_contextual_runtime_array_for(context, state, expression, ty,
                    expression::ExpressionPath::Single, Some(allocator))?,
            (None, _) => emit_typed_expression(context, state, expression, ty)?,
        };
        if !state
            .branch_return_outputs
            .contains_key(&(block.span.start, block.span.end))
        {
            record_forwarded_return_owner(context, state, expression, output.position)?;
        }
        // The authenticated inline result captures bytes, not a backing owner.
        // Keep local array cleanup live until finish_block_return takes the value.
        if !inline {
            if matches!(ty, ScalarType::RuntimeArray { .. }) {
                ownership::transfer_contextual_runtime_array_output(context, state, block, expression, None)?;
            } else {
                transfer_runtime_array_return(state, block, expression, &output.ty);
            }
        }
        transfer_automatic_return_result(state, expression);
        return Ok(value);
    }
    let outputs = crate::ScalarOutputSequence {
        outputs: block
            .final_output_values
            .iter()
            .map(|value| crate::ScalarOutput {
                ty: value.ty.clone(),
                span: value.span,
            })
            .collect(),
        span: block.span,
    };
    let values = block
        .final_output_values
        .iter()
        .enumerate()
        .map(|(position, output)| {
            let expression = final_output_expression(block, position);
            let value = emit_typed_expression(context, state, expression, &output.ty)?;
            stage_ordered_capture_return(context, state, expression, &output.ty, value)
        })
        .collect::<Result<Vec<_>, _>>()?;
    if !state
        .branch_return_outputs
        .contains_key(&(block.span.start, block.span.end))
    {
        for position in 0..block.final_output_values.len() {
            let expression = final_output_expression(block, position);
            record_forwarded_return_owner(context, state, expression, position)?;
        }
    }
    for (position, output) in block.final_output_values.iter().enumerate() {
        let expression = final_output_expression(block, position);
        transfer_runtime_array_return(state, block, expression, &output.ty);
        transfer_automatic_return_result(state, expression);
    }
    return_memory::capture_selected_aggregate_places(context, state, &outputs, values)
}

fn emit_project_final_outputs<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    block: &ScalarBlock,
    module: &ScalarModule,
    modules: &[&ScalarModule],
    emission: BlockEmission<'_, 'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    if let (Some(expression), Some(outputs)) = (block.tail_assignment(), emission.ordered_outputs()) {
        let ScalarExpression::Assignment(assignment) = expression else { unreachable!() };
        let arity = outputs.outputs.len();
        let previous = emit_project_assignment(context, state, assignment, module, modules, arity)?;
        let values = (0..arity).map(|position| {
            record_forwarded_return_owner(context, state, expression, position)?;
            extract_output(state, &previous, position)
        }).collect::<Result<Vec<_>, String>>()?;
        if let EmitValue::Aggregate { outputs: prior, .. } = &previous {
            for (position, ty) in prior.iter().enumerate().skip(arity) {
                let value = extract_output(state, &previous, position)?;
                release_discarded_assignment_output(context, state, expression, position, ty, value)?;
            }
        }
        return build_aggregate(context, state, outputs, values);
    }
    if let (Some(expression), Some(outputs)) = (block.tail_match(), emission.ordered_outputs()) {
        if let Some(result) = expression::emit_projected_branch_outputs(context, state, expression,
            outputs.outputs.len(), expression::ExpressionPath::Project { module, modules })? {
            return Ok(result);
        }
        return expression::emit_ordered_branch_outputs(context, state, expression, outputs, expression::ExpressionPath::Project { module, modules });
    }
    let inline = emission.return_outputs().is_some() && return_memory::inline_return_storage(state).is_some();
    if let Some(tail) = canonical_tail_if(block, emission, inline) {
        return expression::emit_authored_if(
            context,
            state,
            tail.condition,
            tail.then_branch,
            tail.else_branch,
            expression::ExpressionPath::Project { module, modules },
            |state, branch| {
                emit_project_block_at(
                    context,
                    state,
                    branch,
                    module,
                    modules,
                    BlockEmission::TailArm(tail.outputs),
                )
            },
        );
    }
    if inline && block.final_output_values.len() == 1 {
        if let ScalarExpression::Block(nested) = final_output_expression(block, 0) {
            return emit_project_block_at(context, state, nested, module, modules, BlockEmission::TailArm(emission.return_outputs().unwrap()));
        }
    }
    if let Some(outputs) = emission.explicit_ordered_outputs(block)? {
        return emit_ordered_final_outputs(context, state, block, outputs, Some((module, modules)));
    }
    if block.final_output_values.len() == 1 {
        let output = &block.final_output_values[0];
        let expression = final_output_expression(block, 0);
        if matches!(expression, ScalarExpression::Call { .. }) {
            if !inline {
                transfer_runtime_array_return(state, block, expression, &output.ty);
            }
            transfer_automatic_return_result(state, expression);
            let value = emit_project_expression(context, state, expression, module, modules)?;
            if !state
                .branch_return_outputs
                .contains_key(&(block.span.start, block.span.end))
            {
                record_forwarded_return_owner(context, state, expression, output.position)?;
            }
            return Ok(value);
        }
        let ty = if inline {
            let [declared] = emission.return_outputs().expect("inline result declaration").outputs.as_slice() else {
                return Err("invalid fixed copy return arity".into());
            };
            &declared.ty
        } else {
            emission.contextual_value_type().unwrap_or(&output.ty)
        };
        let value = match (aggregate_transfer::emit_checked_ordinary_snapshot(
            context, state, expression, Some(ProjectCallScope { module, modules }),
        )?, emission) {
            (Some(value), _) => value,
            (None, BlockEmission::QualifiedArray(_, allocator)) =>
                expression::emit_contextual_runtime_array_for(context, state, expression, ty,
                    expression::ExpressionPath::Project { module, modules }, Some(allocator))?,
            (None, _) => emit_project_typed_expression(context, state, expression, ty, module, modules)?,
        };
        if !state
            .branch_return_outputs
            .contains_key(&(block.span.start, block.span.end))
        {
            record_forwarded_return_owner(context, state, expression, output.position)?;
        }
        // The authenticated inline result captures bytes, not a backing owner.
        // Keep local array cleanup live until finish_block_return takes the value.
        if !inline {
            if matches!(ty, ScalarType::RuntimeArray { .. }) {
                ownership::transfer_contextual_runtime_array_output(context, state, block, expression, Some(ProjectCallScope { module, modules }))?;
            } else {
                transfer_runtime_array_return(state, block, expression, &output.ty);
            }
        }
        transfer_automatic_return_result(state, expression);
        return Ok(value);
    }
    let outputs = crate::ScalarOutputSequence {
        outputs: block
            .final_output_values
            .iter()
            .map(|value| crate::ScalarOutput {
                ty: value.ty.clone(),
                span: value.span,
            })
            .collect(),
        span: block.span,
    };
    let values = block
        .final_output_values
        .iter()
        .enumerate()
        .map(|(position, output)| {
            let expression = final_output_expression(block, position);
            let value = emit_project_typed_expression(context, state, expression, &output.ty, module, modules)?;
            stage_ordered_capture_return(context, state, expression, &output.ty, value)
        })
        .collect::<Result<Vec<_>, _>>()?;
    if !state
        .branch_return_outputs
        .contains_key(&(block.span.start, block.span.end))
    {
        for position in 0..block.final_output_values.len() {
            let expression = final_output_expression(block, position);
            record_forwarded_return_owner(context, state, expression, position)?;
        }
    }
    for (position, output) in block.final_output_values.iter().enumerate() {
        let expression = final_output_expression(block, position);
        transfer_runtime_array_return(state, block, expression, &output.ty);
        transfer_automatic_return_result(state, expression);
    }
    return_memory::capture_selected_aggregate_places(context, state, &outputs, values)
}

fn stage_ordered_capture_return<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    source: &ScalarExpression,
    ty: &ScalarType,
    mut value: EmitValue<'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    if state.capture_lifetimes.is_none() {
        return Ok(value);
    }
    let shape = closure_capture_layout::FootprintResolver {
        structs: state.structs, layouts: state.layouts, target: state.target_layout,
    }.describe(ty)?;
    if shape == closure_capture_layout::DescriptorFootprint::None {
        return Ok(value);
    }
    if memory::uses_address_value(ty, state.layouts) {
        let slot = entry_storage_alloca(context, state, ty, "ordered_output_capture_stage")?;
        store_value(context, state, slot, ty, value)?;
        value = EmitValue::Basic(slot.into());
    }
    if !expression_delivers_capture_root(source) {
        capture_transport_value(context, state, value.clone(), ty, CaptureTransport::Hold)?;
    }
    Ok(value)
}

fn emit_ordered_final_outputs<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    block: &ScalarBlock,
    outputs: &crate::ScalarOutputSequence,
    project: Option<(&ScalarModule, &[&ScalarModule])>,
) -> Result<EmitValue<'ctx>, String> {
    let path = match project {
        Some((module, modules)) => expression::ExpressionPath::Project { module, modules },
        None => expression::ExpressionPath::Single,
    };
    let mut values = Vec::with_capacity(outputs.outputs.len());
    let mut sources = Vec::with_capacity(outputs.outputs.len());
    let record_forwarded = !state.branch_return_outputs.contains_key(&(block.span.start, block.span.end));
    for (expression, _) in block.final_expressions() {
        let offset = values.len();
        let first = outputs.outputs.get(offset).ok_or("ordered branch produces too many results")?;
        let branch = state.body_call_nodes.and_then(|nodes| nodes.checked_branch_outputs(expression))
            .or_else(|| state.initializer_nodes.and_then(|nodes| nodes.checked_branch_outputs(expression)))
            .filter(|types| types.len() > 1 && matches!(expression,
                ScalarExpression::If { .. } | ScalarExpression::Match { .. }));
        let call = matches!(expression, ScalarExpression::Call { .. });
        let result = if let Some(types) = branch {
            let retained = (outputs.outputs.len() - offset).min(types.len());
            if retained < types.len() {
                // A preceding expression can fill part of this return
                // sequence. Evaluate the whole selected arm, retiring
                // unobserved outputs there, then keep only the remaining slots.
                expression::emit_projected_branch_outputs(context, state, expression, retained, path)?
                    .ok_or("missing checked branch output sequence")?
            } else {
                let destinations = &outputs.outputs[offset..offset + retained];
                let sequence = crate::ScalarOutputSequence { span: outputs.span, outputs: destinations.to_vec() };
                expression::emit_ordered_branch_outputs(context, state, expression, &sequence, path)?
            }
        } else if call {
            // The checked call owns its complete result sequence even when
            // another expression supplies the next segment of the arm.
            match project {
                Some((module, modules)) => emit_project_expression(context, state, expression, module, modules),
                None => emit_expression(context, state, expression),
            }?
        } else {
            match project {
                Some((module, modules)) => emit_project_typed_expression(
                    context, state, expression, &first.ty, module, modules,
                ),
                None => emit_typed_expression(context, state, expression, &first.ty),
            }?
        };
        let width = match &result { EmitValue::Aggregate { outputs, .. } => outputs.len(), _ => 1 };
        let destinations = outputs.outputs.get(offset..offset + width)
            .ok_or("ordered branch produces too many results")?;
        for (index, output) in destinations.iter().enumerate() {
            let value = extract_output(state, &result, index)?;
            values.push(stage_ordered_capture_return(context, state, expression, &output.ty, value)?);
            sources.push(expression);
            if record_forwarded {
                let destination = offset + index;
                let source_output = if call { index } else { destination };
                return_memory::record_forwarded_return_owner_at(context, state, expression, source_output, destination)?;
            }
        }
    }
    if values.len() != outputs.outputs.len() {
        return Err("ordered branch has the wrong number of LLVM outputs".into());
    }
    record_named_branch_return_owners(context, state, block)?;
    for (expression, output) in sources.into_iter().zip(&outputs.outputs) {
        if matches!(output.ty, ScalarType::RuntimeArray { .. }) {
            ownership::transfer_contextual_runtime_array_output(context, state, block, expression,
                project.map(|(module, modules)| ProjectCallScope { module, modules }))?;
        } else {
            transfer_runtime_array_return(state, block, expression, &output.ty);
        }
        transfer_automatic_return_result(state, expression);
    }
    return_memory::capture_selected_aggregate_places(context, state, outputs, values)
}

enum AssignmentDestination<'ctx> {
    Unit,
    Existing(PointerValue<'ctx>),
    NewStorage {
        name: String,
        slot: PointerValue<'ctx>,
        managed: Option<closure_runtime::CaptureNode<'ctx>>,
    },
}

struct JoinedAssignmentPrevious<'ctx> {
    owner_slot: PointerValue<'ctx>,
    storage: PointerValue<'ctx>,
    owner: inkwell::values::IntValue<'ctx>,
    address: PointerValue<'ctx>,
}

fn capture_joined_assignment_previous<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    target: &crate::scalar::ScalarAssignmentTarget,
    ty: &ScalarType,
    destination: &AssignmentDestination<'ctx>,
) -> Result<Option<JoinedAssignmentPrevious<'ctx>>, String> {
    if matches!(destination, AssignmentDestination::Unit) {
        return Ok(None);
    }
    let crate::ScalarPlace::Name { name, .. } = &target.place else {
        return Ok(None);
    };
    let Some((owner_slot, _)) = state.joined_return_bindings.get(name).cloned() else {
        return Ok(None);
    };
    if !matches!(ty, ScalarType::CheckedReference { .. }) {
        return Err(format!(
            "joined return binding {name} lacks checked-reference type"
        ));
    }
    let AssignmentDestination::Existing(destination) = destination else {
        unreachable!("joined destination has existing storage")
    };
    let owner = state
        .builder
        .build_load(context.bool_type(), owner_slot, "joined_previous_owner")
        .map_err(builder_error)?
        .into_int_value();
    let address = state
        .builder
        .build_load(
            basic_type(context, ty, state.target_layout)?,
            *destination,
            "joined_previous_address",
        )
        .map_err(builder_error)?
        .into_pointer_value();
    Ok(Some(JoinedAssignmentPrevious {
        owner_slot,
        storage: *destination,
        owner,
        address,
    }))
}

#[derive(Clone, Copy)]
struct JoinedAssignmentSource<'ctx> {
    owner_slot: PointerValue<'ctx>,
    storage: PointerValue<'ctx>,
    owned: inkwell::values::IntValue<'ctx>,
}

struct AssignmentValue<'ctx> {
    source_expression: usize,
    source_output: usize,
    value: EmitValue<'ctx>,
    ty: ScalarType,
    provenance: RuntimeArrayAssignmentProvenance,
    call_flag: Option<inkwell::values::IntValue<'ctx>>,
    joined_source: Option<JoinedAssignmentSource<'ctx>>,
    checked_replacement_owner: Option<inkwell::values::IntValue<'ctx>>,
    runtime_array_source: Option<PointerValue<'ctx>>,
    same_array_rebind: bool,
}

struct RuntimeArrayAssignment<'ctx> {
    owns: bool,
    previous: Option<ownership::RuntimeArrayRelease<'ctx>>,
    same_array_rebind: bool,
}

fn stage_runtime_array_assignments<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    assignment: &ScalarAssignment,
    values: &[AssignmentValue<'ctx>],
    destinations: &[AssignmentDestination<'ctx>],
    previous_count: usize,
) -> Result<Vec<Option<RuntimeArrayAssignment<'ctx>>>, String> {
    let mut owns = values
        .iter()
        .map(|value| value.provenance.result.owns())
        .collect::<Vec<_>>();
    let mut transferred = std::collections::HashSet::new();
    let mut sources = Vec::new();
    let mut self_replacements = Vec::new();
    for (position, ((target, value), destination)) in assignment
        .targets
        .iter()
        .zip(values)
        .zip(destinations)
        .enumerate()
    {
        if !matches!(value.ty, ScalarType::RuntimeArray { .. })
            || !matches!(target.place, crate::ScalarPlace::Name { .. } | crate::ScalarPlace::Field { .. })
        {
            continue;
        }
        let Some(source) = value.runtime_array_source else {
            continue;
        };
        if matches!(destination, AssignmentDestination::Existing(slot) if *slot == source) {
            self_replacements.push((position, source));
        } else {
            owns[position] = transferred.insert(source);
            if owns[position] {
                sources.push((
                    value
                        .provenance
                        .source_name
                        .as_ref()
                        .expect("runtime-array lexical source"),
                    source,
                ));
            }
        }
    }
    let mut retains_storage = vec![false; values.len()];
    for (position, source) in self_replacements {
        owns[position] = !transferred.contains(&source);
        retains_storage[position] = true;
    }
    let mut staged = Vec::with_capacity(values.len());
    let installed_array_data = values.iter()
        .filter(|value| matches!(value.ty, ScalarType::RuntimeArray { .. }))
        .map(|value| runtime_array::data(state.builder, take_basic(value.value.clone())?))
        .collect::<Result<Vec<_>, String>>()?;
    for (position, ((target, value), destination)) in assignment
        .targets
        .iter()
        .zip(values)
        .zip(destinations)
        .enumerate()
    {
        if matches!(target.place, crate::ScalarPlace::Field { .. })
            && matches!(value.ty, ScalarType::RuntimeArray { .. })
        {
            let AssignmentDestination::Existing(slot) = destination else {
                return Err("runtime array field assignment requires existing storage".into());
            };
            let previous = if position < previous_count || transferred.contains(slot) || retains_storage[position] {
                None
            } else {
                let mut previous = ownership::capture_runtime_array_slot_release(context, state, *slot)?;
                for installed in &installed_array_data {
                    let distinct = state.builder.build_int_compare(
                        IntPredicate::NE, previous.pointer.into_pointer_value(), *installed,
                        "field_previous_not_transferred",
                    ).map_err(builder_error)?;
                    previous.live = Some(state.builder.build_and(
                        previous.live.expect("field receipt liveness"), distinct,
                        "field_previous_eligible",
                    ).map_err(builder_error)?);
                }
                Some(previous)
            };
            staged.push(Some(RuntimeArrayAssignment { owns: owns[position], previous, same_array_rebind: false }));
            continue;
        }
        let crate::ScalarPlace::Name { name, .. } = &target.place else {
            staged.push(None);
            continue;
        };
        if !matches!(value.ty, ScalarType::RuntimeArray { .. }) {
            staged.push(None);
            continue;
        }
        if value.same_array_rebind {
            if !matches!(destination, AssignmentDestination::Existing(_))
                || state.runtime_array_allocations.get(name) != Some(&false)
            {
                return Err("proved runtime-array rebind has no existing pointer storage".into());
            }
            staged.push(Some(RuntimeArrayAssignment {
                owns: false,
                previous: None,
                same_array_rebind: true,
            }));
            continue;
        }
        let protected = retains_storage[position]
            || matches!(destination, AssignmentDestination::Existing(slot) if transferred.contains(slot));
        let previous = if position < previous_count || protected {
            None
        } else {
            if let Some((global, ScalarType::RuntimeArray { .. })) = state.globals.get(name) {
                let descriptor = state.builder.build_load(
                    runtime_array::descriptor_type(context), global.as_pointer_value(), "global_runtime_array_previous",
                ).map_err(builder_error)?;
                Some(ownership::RuntimeArrayRelease { pointer: runtime_array::data(state.builder, descriptor)?.into(), receipt: Some(descriptor.into_struct_value()), live: None })
            } else {
                ownership::capture_runtime_array_release(context, state, name)?
            }
        };
        staged.push(Some(RuntimeArrayAssignment {
            owns: owns[position],
            previous,
            same_array_rebind: false,
        }));
    }
    for (name, slot) in sources {
        if state.storage.get(name).map(|(storage, _)| *storage) == Some(slot) {
            state.runtime_array_owners.insert(name.clone(), false);
        }
    }
    for value in values {
        let expression = &assignment.values[value.source_expression];
        if !matches!(value.ty, ScalarType::RuntimeArray { .. }) {
            continue;
        }
        let ScalarExpression::Member { receiver, name, .. } = expression else { continue };
        let Some(place) = struct_member_place(state, receiver, name)? else { continue };
        let field = place_pointer(context, state, &place, None)?;
        if !destinations.iter().any(|destination|
            matches!(destination, AssignmentDestination::Existing(pointer) if *pointer == field))
        {
            state.builder.build_store(field, runtime_array::descriptor_type(context).const_zero()).map_err(builder_error)?;
        }
    }
    Ok(staged)
}

fn stage_joined_assignment_owners<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    assignment: &ScalarAssignment,
    values: &[AssignmentValue<'ctx>],
    previous: &mut [Option<JoinedAssignmentPrevious<'ctx>>],
    previous_count: usize,
) -> Result<Vec<Option<inkwell::values::IntValue<'ctx>>>, String> {
    let retained = previous.iter().take(previous_count).flatten()
        .map(|old| (old.owner_slot, old.storage)).collect::<std::collections::HashSet<_>>();
    let mut owners = vec![None; previous.len()];
    let mut transferred = HashMap::new();
    let mut sources = Vec::new();
    let mut self_replacements = Vec::new();
    for (position, ((target, value), previous)) in assignment
        .targets
        .iter()
        .zip(values)
        .zip(previous.iter())
        .enumerate()
    {
        let (Some(source), Some(previous)) = (value.joined_source, previous) else {
            continue;
        };
        let classification = state
            .joined_assignment_owners
            .get(&(target.target_span.start, target.target_span.end))
            .ok_or_else(|| {
                format!(
                    "missing validated assignment owner at {:?}",
                    target.target_span
                )
            })?;
        if matches!(classification, CheckedAssignmentOwner::Borrowed) {
            continue;
        }
        if retained.contains(&(source.owner_slot, source.storage)) {
            owners[position] = Some(context.bool_type().const_zero());
            continue;
        }
        if source.owner_slot == previous.owner_slot && source.storage == previous.storage {
            self_replacements.push((position, source));
            continue;
        }
        match transferred.entry((source.owner_slot, source.storage)) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(source.owned);
                owners[position] = Some(source.owned);
                sources.push(source);
            }
            std::collections::hash_map::Entry::Occupied(_) => {
                owners[position] = Some(context.bool_type().const_zero())
            }
        }
    }
    for (position, source) in self_replacements {
        owners[position] = Some(
            if transferred.contains_key(&(source.owner_slot, source.storage)) {
                context.bool_type().const_zero()
            } else {
                source.owned
            },
        );
    }
    for previous in previous.iter_mut().flatten() {
        if let Some(owned) = transferred.get(&(previous.owner_slot, previous.storage)) {
            let retained = state
                .builder
                .build_not(*owned, "joined_owner_not_transferred")
                .map_err(builder_error)?;
            previous.owner = state
                .builder
                .build_and(previous.owner, retained, "joined_previous_eligible")
                .map_err(builder_error)?;
        }
    }
    for source in sources {
        state
            .builder
            .build_store(source.owner_slot, context.bool_type().const_zero())
            .map_err(builder_error)?;
    }
    Ok(owners)
}

fn declare_inferred_global<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    symbol: &str,
    ty: &ScalarType,
    layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
    target_layout: ScalarTargetLayout,
) -> Result<Option<GlobalStorage<'ctx>>, String> {
    if *ty == ScalarType::Unit {
        return Ok(None);
    }
    let (llvm_ty, alignment) = storage_type_and_alignment(context, ty, layouts, target_layout)?;
    let global = module.add_global(llvm_ty, None, symbol);
    if let Some(alignment) = storage_alignment(alignment)? {
        global.set_alignment(alignment);
    }
    global.set_linkage(Linkage::Internal);
    global.set_initializer(&llvm_ty.const_zero());
    Ok(Some((global, ty.clone())))
}

fn retain_assignment_destination<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    target: &crate::scalar::ScalarAssignmentTarget,
    ty: &ScalarType,
    project: Option<ProjectCallScope<'_>>,
) -> Result<AssignmentDestination<'ctx>, String> {
    if *ty == ScalarType::Unit {
        return Ok(AssignmentDestination::Unit);
    }
    match &target.place {
        crate::ScalarPlace::Name { name, span } => {
            if state.initializer_nodes
                .and_then(|nodes| nodes.introduced_module_place(&target.place))
                .is_some()
            {
                if let Some((global, _)) = state.globals.get(name) {
                    return Ok(AssignmentDestination::NewStorage {
                        name: name.clone(),
                        slot: global.as_pointer_value(),
                        managed: None,
                    });
                }
            }
            let existing = match state.storage.get(name) {
                Some((slot, _)) => Some(*slot),
                None => state.globals.get(name).map(|(global, _)|
                    global_object_address(state, global.as_pointer_value())).transpose()?,
            };
            match existing {
                Some(destination) => Ok(AssignmentDestination::Existing(destination)),
                None => {
                    let managed = if state.initializer_nodes
                        .and_then(|nodes| nodes.introduced_module_place(&target.place))
                        .is_some()
                    {
                        None
                    } else {
                        reserve_declared_capture(context, state, Some(*span), ty)?
                    };
                    let slot = if let Some(node) = managed {
                        node.payload
                    } else if let Some(source) = state.initializer_nodes
                        .and_then(|nodes| nodes.introduced_module_place(&target.place))
                    {
                        let (llvm_ty, alignment) = storage_type_and_alignment(
                            context, ty, state.layouts, state.target_layout,
                        )?;
                        let global = state.module.add_global(
                            llvm_ty, None, &project_global_name(source, name),
                        );
                        if let Some(alignment) = storage_alignment(alignment)? {
                            global.set_alignment(alignment);
                        }
                        global.set_linkage(Linkage::Internal);
                        global.set_initializer(&llvm_ty.const_zero());
                        global.as_pointer_value()
                    } else {
                        entry_storage_alloca(context, state, ty, name)?
                    };
                    Ok(AssignmentDestination::NewStorage {
                        name: name.clone(),
                        slot,
                        managed,
                    })
                }
            }
        }
        crate::ScalarPlace::Index { base, index, .. }
            if matches!(ty, ScalarType::Struct(_) | ScalarType::Array { .. })
                && matches!(memory::qualified_projected_place_type(state, base, project)?, Some(ScalarType::Array { .. })) =>
        {
            Ok(AssignmentDestination::Existing(
                memory::checked_fixed_assignment_element_pointer(context, state, base, index, project)?,
            ))
        }
        place => Ok(AssignmentDestination::Existing(place_pointer(
            context, state, place, project,
        )?)),
    }
}

fn install_assignment_destination<'ctx>(
    state: &mut EmitState<'ctx, '_>,
    target: &crate::scalar::ScalarAssignmentTarget,
    ty: &ScalarType,
    destination: AssignmentDestination<'ctx>,
) -> Option<PointerValue<'ctx>> {
    match destination {
        AssignmentDestination::Unit => {
            state.values.insert(target.target.clone(), EmitValue::Unit);
            None
        }
        AssignmentDestination::Existing(pointer) => Some(pointer),
        AssignmentDestination::NewStorage { name, slot, .. } => {
            let token = match &target.place {
                crate::ScalarPlace::Name { span, .. } => Some(*span),
                _ => None,
            };
            state.storage.insert_with_token(name, (slot, ty.clone()), token);
            Some(slot)
        }
    }
}

fn projected_previous_borrowed(reference_cfg: &ScalarReferenceCfg) -> BTreeSet<(u32, u32)> {
    reference_cfg.points.iter().filter_map(|point| {
        if !matches!(point.kind, CfgPointKind::ReadPlace { reads_origin: true, .. }) {
            return None;
        }
        let origins = point.possible_origins.as_ref().filter(|origins| !origins.is_empty())?;
        let borrowed = origins.iter().all(|origin| match &reference_cfg.facts[origin.0] {
            ReferenceOrigin::BorrowedFrom { .. } | ReferenceOrigin::ModuleStorage { .. }
            | ReferenceOrigin::Null { .. } => true,
            ReferenceOrigin::Fresh { loan, .. } =>
                !matches!(loan.origin_place.binding.kind, ReferenceBindingKind::CallOutput { .. }),
            ReferenceOrigin::Invalid { .. } => false,
        });
        borrowed.then_some((point.source_span.range.start, point.source_span.range.end))
    }).collect()
}

fn capture_previous_assignment_outputs<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    assignment: &ScalarAssignment,
    values: &[AssignmentValue<'ctx>],
    destinations: &[AssignmentDestination<'ctx>],
    previous_count: usize,
) -> Result<Vec<(ScalarType, EmitValue<'ctx>)>, String> {
    let mut saved = Vec::new();
    {
        for ((target, staged), destination) in assignment.targets.iter().zip(values).zip(destinations).take(previous_count) {
            if matches!(staged.ty, ScalarType::RuntimeArray { .. })
                && matches!(destination, AssignmentDestination::Existing(_))
            {
                let owns = match &target.place {
                    crate::ScalarPlace::Name { name, .. } => state.runtime_array_owners.get(name).copied()
                        .or_else(|| state.globals.get(name).map(|_| true))
                        .ok_or_else(|| format!("missing previous array owner for {name}"))?,
                    crate::ScalarPlace::Field { .. } => true,
                    _ => return Err("previous array owner needs a resolved owning storage route".into()),
                };
                state.assignment_array_receipts.insert((assignment.span.start, assignment.span.end, saved.len()), owns);
            }
            if matches!(staged.ty, ScalarType::CheckedReference { .. })
                && matches!(destination, AssignmentDestination::Existing(_))
            {
                let owner = match &target.place {
                    crate::ScalarPlace::Name { name, .. } => {
                        if let Some((slot, _)) = state.joined_return_bindings.get(name) {
                            Some(state.builder.build_load(context.bool_type(), *slot, "assignment_previous_checked_owner")
                                .map_err(builder_error)?.into_int_value())
                        } else if state.automatic_return_result_owners.remove(name).is_some() {
                            Some(state.checked_owner_flags.remove(name)
                                .unwrap_or_else(|| context.bool_type().const_int(1, false)))
                        } else {
                            None
                        }
                    }
                    _ if state.projected_previous_borrowed.contains(&(target.target_span.start, target.target_span.end))
                        && staged.checked_replacement_owner.is_none() => None,
                    _ => return Err("previous checked field has no validated ownership receipt".into()),
                };
                state.assignment_checked_receipts.insert((assignment.span.start, assignment.span.end, saved.len()), owner);
            }
            let value = match destination {
                AssignmentDestination::Unit => EmitValue::Unit,
                AssignmentDestination::Existing(pointer) => {
                    if let Some(field) = packed_bits::PackedField::of_place(state, &target.place) {
                        field.load(context, state, *pointer)?
                    } else if memory::uses_address_value(&staged.ty, state.layouts) {
                        let snapshot = entry_storage_alloca(context, state, &staged.ty, "assignment_previous")?;
                        // A previous-value observation is a read. The old
                        // destination is still intact until every snapshot is saved.
                        memory::copy_fixed_aggregate(context, state, snapshot, *pointer, &staged.ty)?;
                        EmitValue::Basic(snapshot.into())
                    } else {
                        let ty = memory::basic_type(context, &staged.ty, state.target_layout)?;
                        EmitValue::Basic(state.builder.build_load(ty, *pointer, "assignment_previous").map_err(builder_error)?)
                    }
                }
                AssignmentDestination::NewStorage { .. } => continue,
            };
            saved.push((staged.ty.clone(), value));
        }
    }
    Ok(saved)
}

fn emit_compound_assignment<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    assignment: &ScalarAssignment,
    operator: &crate::scalar::BinaryOperator,
    project: Option<ProjectCallScope<'_>>,
    previous_count: usize,
) -> Result<EmitValue<'ctx>, String> {
    let ([target], [operand]) = (assignment.targets.as_slice(), assignment.values.as_slice()) else {
        return Err("compound assignment requires an existing place and one operand".into());
    };
    if previous_count > 1 {
        return Err("compound assignment returns one previous value".into());
    }
    let ty = memory::qualified_projected_place_type(state, &target.place, project)?
        .ok_or("compound assignment lacks its resolved existing place type")?;
    if integer_width(&ty).is_none() && !matches!(ty, ScalarType::F32 | ScalarType::F64) {
        return Err("compound arithmetic assignment requires a numeric place".into());
    }
    let right = match project {
        Some(ProjectCallScope { module, modules }) =>
            expression::emit_project_typed_expression(context, state, operand, &ty, module, modules)?,
        None => emit_typed_expression(context, state, operand, &ty)?,
    };
    if state.builder.get_insert_block().and_then(|block| block.get_terminator()).is_some() {
        return Ok(EmitValue::Unit);
    }
    // Use the same RHS-before-destination order as an ordinary assignment.
    // Hold the selected address across the old-value load and the store.
    let address = place_pointer(context, state, &target.place, project)?;
    let packed = packed_bits::PackedField::of_place(state, &target.place);
    let previous = match &packed {
        Some(field) => field.load(context, state, address)?,
        None => memory::load_place_value(context, state, address, &ty)?,
    };
    let old = memory::take_basic(previous)?;
    let unsigned = matches!(ty, ScalarType::U8 | ScalarType::U16 | ScalarType::U32 | ScalarType::U64 | ScalarType::U128);
    let new = expression::emit_binary_values(state, operator, EmitValue::Basic(old), right, unsigned)?;
    if let Some(field) = packed {
        field.store(context, state, address, new)?;
    } else {
        store_value(context, state, address, &ty, new)?;
    }
    if previous_count == 0 { Ok(EmitValue::Unit) } else { Ok(EmitValue::Basic(old)) }
}

enum CaptureAssignment<'ctx> {
    ExternalExisting,
    ExternalDirect(closure_capture_layout::DescriptorFootprint),
    ExternalNew(closure_capture_layout::DescriptorFootprint),
    ManagedExisting,
    ManagedNew(closure_runtime::CaptureNode<'ctx>),
}

fn checked_assignment_root<'ctx>(
    state: &EmitState<'ctx, '_>,
    target: &crate::ScalarPlace,
    physical: PointerValue<'ctx>,
) -> Result<bool, String> {
    let lifetime = state.capture_lifetimes.as_ref()
        .ok_or("capture assignment has no ownership scope")?;
    if lifetime.names_managed_slot(physical) { return Ok(true) }
    if lifetime.names_external_slot(physical) || state.all_globals.values()
        .any(|(global, _)| global.as_pointer_value() == physical)
    {
        return Ok(false);
    }
    let mut root = target;
    loop {
        match root {
            crate::ScalarPlace::Field { base, .. } | crate::ScalarPlace::Index { base, .. } => root = base,
            crate::ScalarPlace::Name { name, .. } => {
                if let Some((address, _)) = state.storage.get(name) {
                    if lifetime.names_managed_slot(*address) { return Ok(true) }
                    if lifetime.names_external_slot(*address) { return Ok(false) }
                }
                if state.globals.get(name).is_some() { return Ok(false) }
                break;
            }
            crate::ScalarPlace::Dereference { .. } => break,
        }
    }
    Err("no checked ownership class for a callable-valued assignment destination".into())
}

fn prepare_capture_assignment<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    assignment: &ScalarAssignment,
    values: &[AssignmentValue<'ctx>],
    destinations: &[AssignmentDestination<'ctx>],
    saved: &[(ScalarType, EmitValue<'ctx>)],
) -> Result<Vec<Option<CaptureAssignment<'ctx>>>, String> {
    if state.capture_lifetimes.is_none() {
        return Ok((0..destinations.len()).map(|_| None).collect());
    }
    for (ty, value) in saved {
        // A projected previous value owns an independent temporary root even
        // when the replaced place is the currently selected callee.
        capture_transport_value(context, state, value.clone(), ty, CaptureTransport::Hold)?;
    }
    let mut planned = Vec::with_capacity(destinations.len());
    for ((target, value), destination) in assignment.targets.iter().zip(values).zip(destinations) {
        if let AssignmentDestination::NewStorage { managed: Some(node), .. } = destination {
            planned.push(Some(CaptureAssignment::ManagedNew(*node)));
            continue;
        }
        let footprint = closure_capture_layout::FootprintResolver {
            structs: state.structs, layouts: state.layouts, target: state.target_layout,
        }.describe(&value.ty)?;
        if footprint == closure_capture_layout::DescriptorFootprint::None {
            planned.push(None);
            continue;
        }
        let plan = match destination {
            AssignmentDestination::Unit => None,
            AssignmentDestination::NewStorage { managed: None, .. } =>
                Some(CaptureAssignment::ExternalNew(footprint)),
            AssignmentDestination::NewStorage { managed: Some(_), .. } =>
                unreachable!("managed declarations are handled before the footprint"),
            AssignmentDestination::Existing(slot) => {
                if checked_assignment_root(state, &target.place, *slot)? {
                    Some(CaptureAssignment::ManagedExisting)
                } else if matches!(value.ty, ScalarType::Callable { .. }) {
                    // Distinct index expressions can resolve to the same slot.
                    // Each write retires what actually occupies that slot, not
                    // what occupied it before the entire assignment group.
                    Some(CaptureAssignment::ExternalDirect(footprint))
                } else {
                    let lifetime = state.capture_lifetimes.as_ref().expect("assigned capture");
                    let tx = closure_capture_layout::CaptureRootTransaction {
                        context, builder: state.builder, runtime: &lifetime.runtime,
                    };
                    // RHS values have exact staged roots; readers of previous
                    // outputs were protected above. Old roots can now be
                    // released while old aggregate backing still exists.
                    tx.release(*slot, &footprint)?;
                    Some(CaptureAssignment::ExternalExisting)
                }
            }
        };
        planned.push(plan);
    }
    Ok(planned)
}

fn commit_capture_assignment<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    slot: PointerValue<'ctx>,
    ty: &ScalarType,
    plan: Option<CaptureAssignment<'ctx>>,
) -> Result<bool, String> {
    let Some(plan) = plan else { return Ok(false) };
    match plan {
        CaptureAssignment::ExternalExisting | CaptureAssignment::ExternalDirect(_) =>
            Ok(false), // RHS root becomes the slot root.
        CaptureAssignment::ExternalNew(footprint) => {
            state.capture_lifetimes.as_mut().ok_or("new callable storage has no lifetime plan")?
                .adopt_external_slot(slot, footprint)?;
            Ok(false)
        }
        CaptureAssignment::ManagedNew(node) => {
            publish_declared_capture(context, state, Some(node), ty)?;
            release_consumed_capture_slot(context, state, slot, ty)?;
            Ok(true)
        }
        CaptureAssignment::ManagedExisting => {
            release_consumed_capture_slot(context, state, slot, ty)?;
            Ok(true)
        }
    }
}

fn emit_assignment<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    assignment: &ScalarAssignment,
    previous_count: usize,
) -> Result<EmitValue<'ctx>, String> {
    if let Some(compound) = &assignment.compound {
        return emit_compound_assignment(
            context, state, assignment, &compound.operator, None, previous_count,
        );
    }
    let expected = assignment
        .targets
        .iter()
        .map(|target| assignment_target_type(state, target))
        .collect::<Vec<_>>();
    let mut values = materialize_assignment_values(
        context,
        state,
        &assignment.values,
        assignment.targets.len(),
        |position| expected.get(position).and_then(Option::as_ref),
        |state, value, expected, remaining| match expected {
            _ if matches!(value, ScalarExpression::Match { .. } | ScalarExpression::If { .. }) => {
                if let Some(result) = expression::emit_projected_branch_outputs(context, state, value, remaining,
                    expression::ExpressionPath::Single)? {
                    return Ok(result);
                }
                let outputs = state.body_call_nodes.and_then(|nodes| nodes.checked_branch_outputs(value))
                    .or_else(|| state.initializer_nodes.and_then(|nodes| nodes.checked_branch_outputs(value)));
                if let Some(types) = outputs {
                    let (ScalarExpression::Match { span, .. } | ScalarExpression::If { span, .. }) = value else { unreachable!() };
                    let span = *span;
                    let sequence = crate::ScalarOutputSequence { span, outputs: types.iter().cloned()
                        .map(|ty| crate::scalar::ScalarOutput { ty, span }).collect() };
                    expression::emit_ordered_branch_outputs(context, state, value, &sequence, expression::ExpressionPath::Single)
                } else {
                    match expected {
                        Some(ty) => emit_typed_expression(context, state, value, ty),
                        None => emit_expression(context, state, value),
                    }
                }
            },
            _ if matches!(value, ScalarExpression::Assignment(_)) => {
                let ScalarExpression::Assignment(assignment) = value else { unreachable!() };
                emit_assignment(context, state, assignment, remaining)
            },
            Some(ty) => emit_typed_expression(context, state, value, ty),
            None => emit_expression(context, state, value),
        },
    )?;
    let destinations = assignment
        .targets
        .iter()
        .zip(&values)
        .map(|(target, value)| retain_assignment_destination(context, state, target, &value.ty, None))
        .collect::<Result<Vec<_>, String>>()?;
    let mut saved = capture_previous_assignment_outputs(
        context, state, assignment, &values, &destinations, previous_count,
    )?;
    let mut capture_writes = prepare_capture_assignment(
        context, state, assignment, &values, &destinations, &saved,
    )?.into_iter();
    let mut changed_capture_edges = false;

    let mut previous = assignment
        .targets
        .iter()
        .zip(&values)
        .zip(&destinations)
        .map(|((target, value), destination)| {
            capture_joined_assignment_previous(context, state, target, &value.ty, destination)
        })
        .collect::<Result<Vec<_>, String>>()?;
    let owners =
        stage_joined_assignment_owners(context, state, assignment, &values, &mut previous, previous_count)?;
    if previous_count > 0 {
        for previous in previous.iter_mut().take(previous_count).flatten() {
            previous.owner = context.bool_type().const_zero();
        }
    }
    let runtime_arrays =
        stage_runtime_array_assignments(context, state, assignment, &values, &destinations, previous_count)?;
    let discarded_checked = stage_discarded_checked_assignment_owners(
        context, state, assignment, &mut values, &destinations, previous_count,
    )?;
    let discarded = values.split_off(assignment.targets.len().min(values.len()));
    for (position, ((((((target, staged), destination), previous), joined_owner), runtime_array), released)) in
        assignment
            .targets
            .iter()
            .zip(values)
            .zip(destinations)
            .zip(previous)
            .zip(owners)
            .zip(runtime_arrays)
            .zip(discarded_checked)
            .enumerate()
    {
        let AssignmentValue {
            source_expression,
            source_output,
            value,
            ty,
            provenance: _,
            call_flag,
            joined_source: _,
            checked_replacement_owner,
            runtime_array_source: _,
            same_array_rebind: _,
        } = staged;
        let capture = capture_writes.next().flatten();
        let replaces_existing = matches!(destination, AssignmentDestination::Existing(_));
        let Some(destination) = install_assignment_destination(state, target, &ty, destination)
        else {
            continue;
        };
        if let Some(released) = released {
            ownership::consume_runtime_array_release(context, state, released)?;
        }
        if position >= previous_count && replaces_existing && memory::uses_address_value(&ty, state.layouts) {
            runtime_array::drop_inline_owners(context, state, destination, &ty)?;
        }
        let expression = &assignment.values[source_expression];
        let value = transition_joined_checked_assignment(
            context,
            state,
            target,
            expression,
            source_output,
            previous,
            &ty,
            value,
            call_flag,
            joined_owner,
        )?;
        transition_runtime_array_assignment(context, state, target, runtime_array)?;
        if previous_count > 0 {
            install_checked_replacement_for_previous_assignment(state, target, &ty, checked_replacement_owner);
        }
        if let Some(CaptureAssignment::ExternalDirect(footprint)) = &capture {
            let lifetime = state.capture_lifetimes.as_ref().ok_or("capture replacement lost its ownership scope")?;
            closure_capture_layout::CaptureRootTransaction {
                context, builder: state.builder, runtime: &lifetime.runtime,
            }.release(destination, footprint)?;
        }
        if let Some(field) = packed_bits::PackedField::of_place(state, &target.place) {
            field.store(context, state, destination, value)?;
        } else {
            store_value(context, state, destination, &ty, value)?;
        }
        changed_capture_edges |= commit_capture_assignment(context, state, destination, &ty, capture)?;
        aggregate_transfer::enroll_scalar_descriptor(state, target, expression, position, &ty, call_flag)?;
    }
    if changed_capture_edges {
        let lifetime = state.capture_lifetimes.as_ref().ok_or("capture edge update lost its ownership state")?;
        closure_capture_layout::CaptureRootTransaction {
            context, builder: state.builder, runtime: &lifetime.runtime,
        }.after_owned_cell_replacement()?;
    }
    for value in discarded {
        if !matches!(&assignment.values[value.source_expression], ScalarExpression::Assignment(_)) {
            capture_transport_value(context, state, value.value.clone(), &value.ty, CaptureTransport::Release)?;
        }
        release_discarded_assignment_output(context, state, &assignment.values[value.source_expression],
            value.source_output, &value.ty, value.value)?;
    }
    if saved.len() < 2 {
        return Ok(saved.pop().map_or(EmitValue::Unit, |(_, value)| value));
    }
    let (outputs, values): (Vec<_>, Vec<_>) = saved.into_iter().map(|(ty, value)| {
        (crate::ScalarOutput { ty, span: assignment.span }, value)
    }).unzip();
    memory::build_aggregate(context, state, &crate::ScalarOutputSequence { outputs, span: assignment.span }, values)
}
fn emit_project_assignment<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    assignment: &ScalarAssignment,
    module: &ScalarModule,
    modules: &[&ScalarModule],
    previous_count: usize,
) -> Result<EmitValue<'ctx>, String> {
    if let Some(compound) = &assignment.compound {
        return emit_compound_assignment(
            context, state, assignment, &compound.operator, Some(ProjectCallScope { module, modules }), previous_count,
        );
    }
    let installation = match state.body_call_nodes {
        Some(nodes) => nodes.semantic_assignment_install(assignment),
        None => state.initializer_nodes.and_then(|nodes| nodes.semantic_assignment_install(assignment)),
    };
    let projected_installation = installation.and_then(|install|
        state.projected_callers.installed_at(install).map(|site| (install, site)));
    let names = state.project_names.expect("project emission names");
    let scope = names.for_module(module);
    let expected = assignment
        .targets
        .iter()
        .map(|target| {
            if let Some(source) = target.receiver.as_ref().and_then(|receiver| {
                scope.namespaces.get(receiver.as_str())
            }) {
                let position = names.positions.get(*source)
                    .ok_or_else(|| format!("missing namespace target {}", source.path))?;
                let (global, ty) = project_member_global(&names.scopes[*position], &target.target)?;
                Ok((Some(ty.clone()), Some(global)))
            } else {
                Ok((memory::qualified_projected_place_type(state, &target.place, Some(ProjectCallScope { module, modules }))?, None))
            }
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut values = materialize_assignment_values(
        context,
        state,
        &assignment.values,
        assignment.targets.len(),
        |position| expected.get(position).and_then(|(ty, _)| ty.as_ref()),
        |state, value, expected, remaining| match expected {
            _ if matches!(value, ScalarExpression::Match { .. } | ScalarExpression::If { .. }) => {
                if let Some(result) = expression::emit_projected_branch_outputs(context, state, value, remaining,
                    expression::ExpressionPath::Project { module, modules })? {
                    return Ok(result);
                }
                let outputs = state.body_call_nodes.and_then(|nodes| nodes.checked_branch_outputs(value))
                    .or_else(|| state.initializer_nodes.and_then(|nodes| nodes.checked_branch_outputs(value)));
                if let Some(types) = outputs {
                    let (ScalarExpression::Match { span, .. } | ScalarExpression::If { span, .. }) = value else { unreachable!() };
                    let span = *span;
                    let sequence = crate::ScalarOutputSequence { span, outputs: types.iter().cloned()
                        .map(|ty| crate::scalar::ScalarOutput { ty, span }).collect() };
                    expression::emit_ordered_branch_outputs(context, state, value, &sequence, expression::ExpressionPath::Project { module, modules })
                } else {
                    match expected {
                        Some(ty) => emit_project_typed_expression(context, state, value, ty, module, modules),
                        None => emit_project_expression(context, state, value, module, modules),
                    }
                }
            },
            _ if matches!(value, ScalarExpression::Assignment(_)) => {
                let ScalarExpression::Assignment(assignment) = value else { unreachable!() };
                emit_project_assignment(context, state, assignment, module, modules, remaining)
            },
            Some(ty) => emit_project_typed_expression(context, state, value, ty, module, modules),
            None => emit_project_expression(context, state, value, module, modules),
        },
    )?;
    let destinations = assignment
        .targets
        .iter()
        .zip(&values)
        .zip(expected)
        .map(|((target, value), (_, global))| {
            let ty = &value.ty;
            if *ty == ScalarType::Unit {
                return Ok(AssignmentDestination::Unit);
            }
            if let Some(global) = global {
                let pointer = global
                    .ok_or_else(|| format!("unknown LLVM member storage {}", target.target))?
                    .as_pointer_value();
                Ok(AssignmentDestination::Existing(pointer))
            } else {
                retain_assignment_destination(context, state, target, ty, Some(ProjectCallScope { module, modules }))
            }
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut saved = capture_previous_assignment_outputs(
        context, state, assignment, &values, &destinations, previous_count,
    )?;
    let mut capture_writes = prepare_capture_assignment(
        context, state, assignment, &values, &destinations, &saved,
    )?.into_iter();
    let mut changed_capture_edges = false;

    let mut previous = assignment
        .targets
        .iter()
        .zip(&values)
        .zip(&destinations)
        .map(|((target, value), destination)| {
            capture_joined_assignment_previous(context, state, target, &value.ty, destination)
        })
        .collect::<Result<Vec<_>, String>>()?;
    let owners =
        stage_joined_assignment_owners(context, state, assignment, &values, &mut previous, previous_count)?;
    if previous_count > 0 {
        for previous in previous.iter_mut().take(previous_count).flatten() {
            previous.owner = context.bool_type().const_zero();
        }
    }
    let runtime_arrays =
        stage_runtime_array_assignments(context, state, assignment, &values, &destinations, previous_count)?;
    let discarded_checked = stage_discarded_checked_assignment_owners(
        context, state, assignment, &mut values, &destinations, previous_count,
    )?;
    let discarded = values.split_off(assignment.targets.len().min(values.len()));
    for (position, ((((((target, staged), destination), previous), joined_owner), runtime_array), released)) in
        assignment
            .targets
            .iter()
            .zip(values)
            .zip(destinations)
            .zip(previous)
            .zip(owners)
            .zip(runtime_arrays)
            .zip(discarded_checked)
            .enumerate()
    {
        let AssignmentValue {
            source_expression,
            source_output,
            value,
            ty,
            provenance: _,
            call_flag,
            joined_source: _,
            checked_replacement_owner,
            runtime_array_source: _,
            same_array_rebind: _,
        } = staged;
        let capture = capture_writes.next().flatten();
        let replaces_existing = matches!(destination, AssignmentDestination::Existing(_));
        let Some(destination) = install_assignment_destination(state, target, &ty, destination)
        else {
            continue;
        };
        if let Some(released) = released {
            ownership::consume_runtime_array_release(context, state, released)?;
        }
        if position >= previous_count && replaces_existing && memory::uses_address_value(&ty, state.layouts) {
            runtime_array::drop_inline_owners(context, state, destination, &ty)?;
        }
        let expression = &assignment.values[source_expression];
        let value = transition_joined_checked_assignment(
            context,
            state,
            target,
            expression,
            source_output,
            previous,
            &ty,
            value,
            call_flag,
            joined_owner,
        )?;
        transition_runtime_array_assignment(context, state, target, runtime_array)?;
        // The previous output and the new destination have independent
        // ownership. Its exact prepared receipt retires the new backing;
        // the old convention must not enroll the same lane a second time.
        let prepared_owner = projected_installation
            .and_then(|(install, site)| state.projected_callers.call(site).map(|caller| (install, caller)))
            .is_some_and(|(install, caller)| caller.owns_binding_receiver(install, position));
        if previous_count > 0 && !prepared_owner {
            install_checked_replacement_for_previous_assignment(state, target, &ty, checked_replacement_owner);
        }
        if let Some(CaptureAssignment::ExternalDirect(footprint)) = &capture {
            let lifetime = state.capture_lifetimes.as_ref().ok_or("capture replacement lost its ownership scope")?;
            closure_capture_layout::CaptureRootTransaction {
                context, builder: state.builder, runtime: &lifetime.runtime,
            }.release(destination, footprint)?;
        }
        if let Some(field) = packed_bits::PackedField::of_place(state, &target.place) {
            field.store(context, state, destination, value)?;
        } else {
            store_value(context, state, destination, &ty, value)?;
        }
        changed_capture_edges |= commit_capture_assignment(context, state, destination, &ty, capture)?;
        aggregate_transfer::enroll_scalar_descriptor(state, target, expression, position, &ty, call_flag)?;
    }
    if changed_capture_edges {
        let lifetime = state.capture_lifetimes.as_ref().ok_or("capture edge update lost its ownership state")?;
        closure_capture_layout::CaptureRootTransaction {
            context, builder: state.builder, runtime: &lifetime.runtime,
        }.after_owned_cell_replacement()?;
    }
    for value in discarded {
        if !matches!(&assignment.values[value.source_expression], ScalarExpression::Assignment(_)) {
            capture_transport_value(context, state, value.value.clone(), &value.ty, CaptureTransport::Release)?;
        }
        release_discarded_assignment_output(context, state, &assignment.values[value.source_expression],
            value.source_output, &value.ty, value.value)?;
    }
    if let Some((install, site)) = projected_installation {
        let caller = state.projected_callers.call_mut(site).ok_or("missing anchored projected assignment")?;
        caller.finish_binding(context, state.builder, install, assignment.targets.len())?;
    }
    if saved.len() < 2 {
        return Ok(saved.pop().map_or(EmitValue::Unit, |(_, value)| value));
    }
    let (outputs, values): (Vec<_>, Vec<_>) = saved.into_iter().map(|(ty, value)| {
        (crate::ScalarOutput { ty, span: assignment.span }, value)
    }).unzip();
    memory::build_aggregate(context, state, &crate::ScalarOutputSequence { outputs, span: assignment.span }, values)
}

fn stage_discarded_checked_assignment_owners<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    assignment: &ScalarAssignment,
    values: &mut [AssignmentValue<'ctx>],
    destinations: &[AssignmentDestination<'ctx>],
    previous_count: usize,
) -> Result<Vec<Option<ownership::RuntimeArrayRelease<'ctx>>>, String> {
    if previous_count == 0 {
        return Ok((0..destinations.len()).map(|_| None).collect());
    }
    let retained = assignment.targets.iter().take(previous_count).filter_map(|target| {
        match &target.place {
            crate::ScalarPlace::Name { name, .. } => Some(name.as_str()),
            _ => None,
        }
    }).collect::<BTreeSet<_>>();
    let mut transfers = BTreeSet::new();
    for value in values.iter_mut().take(destinations.len()) {
        if let ScalarExpression::Name { name, .. } = &assignment.values[value.source_expression] {
            if value.checked_replacement_owner.is_some()
                && (retained.contains(name.as_str()) || !transfers.insert(name.as_str()))
            {
                // The physical obligation goes to exactly one result. A
                // checked shared pointer may still be used as a borrowed value.
                value.checked_replacement_owner = None;
            }
        }
    }
    let mut releases = Vec::with_capacity(destinations.len());
    for (position, ((target, value), destination)) in assignment.targets.iter()
        .zip(values.iter()).zip(destinations).enumerate()
    {
        let release = match (&target.place, destination, &value.ty) {
            (crate::ScalarPlace::Name { name, .. }, AssignmentDestination::Existing(slot),
                ScalarType::CheckedReference { .. })
                if position >= previous_count && !state.joined_return_bindings.contains_key(name)
                && state.automatic_return_result_owners.remove(name).is_some() =>
            {
                let owner = state.checked_owner_flags.remove(name)
                    .unwrap_or_else(|| context.bool_type().const_int(1, false));
                if transfers.contains(name.as_str()) {
                    None
                } else {
                    declare_core_runtime(context, state.module);
                    let pointer = state.builder.build_load(context.ptr_type(AddressSpace::default()),
                        *slot, "discarded_previous_checked_address").map_err(builder_error)?.into_pointer_value();
                    let valid = state.builder.build_is_not_null(pointer, "discarded_previous_checked_valid")
                        .map_err(builder_error)?;
                    let live = state.builder.build_and(valid, owner, "discarded_previous_checked_live")
                        .map_err(builder_error)?;
                    Some(ownership::RuntimeArrayRelease { pointer: pointer.into(), receipt: None, live: Some(live) })
                }
            }
            _ => None,
        };
        releases.push(release);
    }
    for source in transfers {
        if let Some((owner, _)) = state.joined_return_bindings.get(source) {
            state.builder.build_store(*owner, context.bool_type().const_zero()).map_err(builder_error)?;
        }
        state.automatic_return_result_owners.remove(source);
        state.checked_owner_flags.remove(source);
    }
    Ok(releases)
}

fn install_checked_replacement_for_previous_assignment<'ctx>(
    state: &mut EmitState<'ctx, '_>,
    target: &crate::scalar::ScalarAssignmentTarget,
    ty: &ScalarType,
    owner: Option<inkwell::values::IntValue<'ctx>>,
) {
    let ScalarType::CheckedReference { inner, .. } = ty else { return; };
    let crate::ScalarPlace::Name { name, .. } = &target.place else { return; };
    if state.joined_return_bindings.contains_key(name) { return; }
    if let Some(owner) = owner {
        state.automatic_return_result_owners.insert(name.clone(), ScalarAutomaticReturnResult {
            aggregate_type: inner.as_ref().clone(),
            allocation_identity: ScalarAllocationIdentity { binding: name.clone() },
            state: ScalarAutomaticReturnResultState::Live,
        });
        state.checked_owner_flags.insert(name.clone(), owner);
    }
}

fn transition_joined_checked_assignment<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    target: &crate::scalar::ScalarAssignmentTarget,
    expression: &ScalarExpression,
    output: usize,
    previous: Option<JoinedAssignmentPrevious<'ctx>>,
    ty: &ScalarType,
    value: EmitValue<'ctx>,
    call_flag: Option<inkwell::values::IntValue<'ctx>>,
    joined_owner: Option<inkwell::values::IntValue<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    let Some(JoinedAssignmentPrevious {
        owner_slot,
        storage: _,
        owner: previous_owner,
        address: previous_address,
    }) = previous
    else {
        return Ok(value);
    };
    let crate::ScalarPlace::Name { name, .. } = &target.place else {
        unreachable!("joined destination is a name")
    };
    let classification = *state
        .joined_assignment_owners
        .get(&(target.target_span.start, target.target_span.end))
        .ok_or_else(|| {
            format!(
                "missing validated assignment owner at {:?}",
                target.target_span
            )
        })?;
    let ScalarType::CheckedReference { inner, .. } = ty else {
        return Err(format!(
            "joined return binding {name} lacks checked-reference type"
        ));
    };
    let (value, owned) = match classification {
        CheckedAssignmentOwner::Local => {
            if let ScalarExpression::Name { .. } = expression {
                if let Some(owned) = joined_owner {
                    (value, owned)
                } else {
                    let copied =
                        emit_automatic_return_result(context, state, take_basic(value)?, inner, None)?;
                    (
                        EmitValue::Basic(copied),
                        context.bool_type().const_int(1, false),
                    )
                }
            } else {
                let copied =
                    emit_automatic_return_result(context, state, take_basic(value)?, inner, None)?;
                (
                    EmitValue::Basic(copied),
                    context.bool_type().const_int(1, false),
                )
            }
        }
        CheckedAssignmentOwner::External => {
            let owned = match expression {
                ScalarExpression::Call { span, .. } => match state
                    .checked_call_owners
                    .get(&(span.start, span.end, output))
                    .ok_or_else(|| format!("missing validated checked-call owner at {span:?}"))?
                {
                    CheckedCallOwner::Fresh => context.bool_type().const_int(1, false),
                    CheckedCallOwner::Borrowed => context.bool_type().const_zero(),
                    CheckedCallOwner::Mixed => call_flag
                        .ok_or_else(|| format!("missing mixed-call owner flag at {span:?}"))?,
                },
                ScalarExpression::Name { name: source, .. } => {
                    if let Some(owned) = joined_owner {
                        owned
                    } else if let Some(flag) = state.checked_owner_flags.get(source) {
                        *flag
                    } else if state.automatic_return_result_owners.contains_key(source) {
                        context.bool_type().const_int(1, false)
                    } else {
                        return Err(format!("missing validated external owner for {source}"));
                    }
                }
                _ => {
                    return Err(format!(
                        "joined return assignment at {:?} has no typed owner source",
                        target.target_span
                    ))
                }
            };
            (value, owned)
        }
        CheckedAssignmentOwner::Borrowed => (value, context.bool_type().const_zero()),
    };
    let address = take_basic(value.clone())?.into_pointer_value();
    let different = state
        .builder
        .build_int_compare(
            IntPredicate::NE,
            previous_address,
            address,
            "joined_owner_replaced",
        )
        .map_err(builder_error)?;
    let live = state
        .builder
        .build_int_compare(
            IntPredicate::NE,
            previous_address,
            previous_address.get_type().const_null(),
            "joined_previous_live",
        )
        .map_err(builder_error)?;
    let release = state
        .builder
        .build_and(previous_owner, different, "joined_previous_owned")
        .map_err(builder_error)?;
    let release = state
        .builder
        .build_and(release, live, "joined_previous_release")
        .map_err(builder_error)?;
    let function = state
        .builder
        .get_insert_block()
        .ok_or_else(|| "missing joined assignment block".to_owned())?
        .get_parent()
        .ok_or_else(|| "missing joined assignment function".to_owned())?;
    let free = context.append_basic_block(function, "joined_previous_release.live");
    let next = context.append_basic_block(function, "joined_previous_release.next");
    state
        .builder
        .build_conditional_branch(release, free, next)
        .map_err(builder_error)?;
    state.builder.position_at_end(free);
    let pointer = previous_address;
    declare_core_runtime(context, state.module);
    let release = state
        .module
        .get_function(CORE_FREE_SYMBOL)
        .ok_or_else(|| "core free runtime declaration is missing".to_owned())?;
    state
        .builder
        .build_call(release, &[pointer.into()], "joined_previous_free")
        .map_err(builder_error)?;
    state
        .builder
        .build_unconditional_branch(next)
        .map_err(builder_error)?;
    state.builder.position_at_end(next);
    state
        .builder
        .build_store(owner_slot, owned)
        .map_err(builder_error)?;
    Ok(value)
}

fn transition_runtime_array_assignment<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    target: &crate::scalar::ScalarAssignmentTarget,
    staged: Option<RuntimeArrayAssignment<'ctx>>,
) -> Result<(), String> {
    let Some(staged) = staged else { return Ok(()) };
    if staged.same_array_rebind {
        // Passing the descriptor by value cleared its live flag. The
        // proved exact rebind republishes that same backing without freeing it.
        if let crate::ScalarPlace::Name { name, .. } = &target.place {
            if let Some(live) = state.runtime_array_live.get(name) {
                state.builder.build_store(*live, context.bool_type().const_int(1, false))
                    .map_err(builder_error)?;
            }
        }
        return Ok(());
    }
    if let Some(previous) = staged.previous {
        ownership::consume_runtime_array_release(context, state, previous)?;
    }
    let crate::ScalarPlace::Name { name, .. } = &target.place else {
        return Ok(());
    };
    if state.storage.get(name).is_some() {
        state.runtime_array_owners.insert(name.clone(), staged.owns);
        state.runtime_array_allocations.insert(name.clone(), false);
    }
    Ok(())
}

fn assignment_target_type<'ctx, 'module>(
    state: &EmitState<'ctx, 'module>,
    target: &crate::scalar::ScalarAssignmentTarget,
) -> Option<ScalarType> {
    assignment_place_type(state, &target.place)
}

fn assignment_place_type<'ctx, 'module>(
    state: &EmitState<'ctx, 'module>,
    place: &crate::ScalarPlace,
) -> Option<ScalarType> {
    match place {
        crate::ScalarPlace::Name { name, .. } => state
            .storage
            .get(name.as_str())
            .map(|(_, ty)| ty.clone())
            .or_else(|| state.globals.get(name.as_str()).map(|(_, ty)| ty.clone())),
        crate::ScalarPlace::Field { field, .. } => match field {
            ScalarFieldReference::Resolved(field) => {
                structure(state.structs, field.structure.clone())
                    .ok()?
                    .fields
                    .get(field.index)
                    .filter(|candidate| candidate.id == *field)
                    .map(|field| field.ty.clone())
            }
            ScalarFieldReference::Unresolved { .. } => None,
        },
        crate::ScalarPlace::Dereference { pointer, .. } => {
            pointer_target_type(state, pointer, None)
        }
        crate::ScalarPlace::Index { base, .. } => match assignment_place_type(state, base)? {
            ScalarType::Array { element, .. } | ScalarType::RuntimeArray { element, .. } | ScalarType::RawPointer(element) => {
                Some(*element)
            }
            _ => None,
        },
    }
}

fn core_pointer_cast_dereference_type(
    expression: &ScalarExpression,
) -> Option<(&ScalarType, bool)> {
    let ScalarExpression::Call {
        receiver: Some(receiver),
        name,
        type_arguments,
        ..
    } = expression
    else {
        return None;
    };
    if receiver != "core" || name != "pointer_cast" {
        return None;
    }
    match &type_arguments.first()?.ty {
        ScalarType::RawPointer(inner) => Some((inner, false)),
        ScalarType::CheckedReference { inner, .. } => Some((inner, true)),
        _ => None,
    }
}

fn pointer_target_type<'ctx, 'module>(
    state: &EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    project: Option<ProjectCallScope<'_>>,
) -> Option<ScalarType> {
    let checked = state.body_call_nodes
        .and_then(|nodes| nodes.checked_expression_type(expression));
    if let Some(ScalarType::RawPointer(inner) | ScalarType::CheckedReference { inner, .. }) = checked {
        return Some(inner.as_ref().clone());
    }
    match expression {
        ScalarExpression::Name { name, .. } => state
            .storage
            .get(name)
            .map(|(_, ty)| ty)
            .or_else(|| state.globals.get(name).map(|(_, ty)| ty))
            .and_then(|ty| match ty {
                ScalarType::RawPointer(inner) | ScalarType::CheckedReference { inner, .. } => {
                    Some(*inner.clone())
                }
                _ => None,
            }),
        ScalarExpression::Binary { operator: BinaryOperator::Add, left, .. } => {
            pointer_target_type(state, left, project)
        }
        ScalarExpression::Binary { operator: BinaryOperator::Subtract, left, right, .. } => {
            if pointer_target_type(state, right, project).is_some() {
                None
            } else {
                pointer_target_type(state, left, project)
            }
        }
        ScalarExpression::Member { receiver, name, .. } => {
            let place = struct_member_place(state, receiver, name).ok().flatten()?;
            match memory::qualified_projected_place_type(state, &place, project).ok().flatten()? {
                ScalarType::RawPointer(inner) | ScalarType::CheckedReference { inner, .. } => Some(*inner),
                _ => None,
            }
        }
        ScalarExpression::RawAddress { place, .. } | ScalarExpression::CheckedAddress { place, .. } => assignment_place_type(state, place),
        ScalarExpression::Call { .. } if state.has_prepared_calls() => {
            match state.prepared_call_output(expression).ok().flatten()? {
                ScalarType::RawPointer(inner) | ScalarType::CheckedReference { inner, .. } => {
                    Some(*inner)
                }
                _ => None,
            }
        }
        ScalarExpression::Call {
            receiver,
            name,
            type_arguments,
            ..
        } => {
            if let Some((inner, _)) = core_pointer_cast_dereference_type(expression) {
                return Some(inner.clone());
            }
            let qualified = project.map_or_else(
                || {
                    receiver
                        .as_ref()
                        .map_or_else(|| name.clone(), |receiver| format!("{receiver}.{name}"))
                },
                |project| {
                    let target = receiver
                        .as_ref()
                        .and_then(|binding| {
                            project
                                .module
                                .namespace_bindings
                                .iter()
                                .find(|namespace| namespace.binding == *binding)
                                .and_then(|namespace| {
                                    project
                                        .modules
                                        .iter()
                                        .find(|candidate| candidate.source == namespace.target)
                                        .copied()
                                })
                        })
                        .unwrap_or(project.module);
                    project_function_name(&target.source, name)
                },
            );
            state
                .raw_call_symbol(expression, &qualified, type_arguments)
                .ok()
                .flatten()
                .and_then(|target| state.signatures.get(target))
                .and_then(|signature| match signature {
                    ScalarType::Callable { outputs, .. } => outputs.outputs.first(),
                    _ => None,
                })
                .and_then(|output| match &output.ty {
                    ScalarType::CheckedReference { inner, .. } => Some(*inner.clone()),
                    ScalarType::RawPointer(inner) => Some(*inner.clone()),
                    _ => None,
                })
        }
        _ => None,
    }
}

fn dereference_requires_null_guard<'ctx, 'module>(
    state: &EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    project: Option<ProjectCallScope<'_>>,
) -> bool {
    match expression {
        ScalarExpression::Name { name, .. } => state
            .storage
            .get(name)
            .map(|(_, ty)| ty)
            .or_else(|| state.globals.get(name).map(|(_, ty)| ty))
            .is_some_and(|ty| matches!(ty, ScalarType::CheckedReference { .. })),
        ScalarExpression::Call { .. } if state.has_prepared_calls() => {
            matches!(
                state.prepared_call_output(expression),
                Ok(Some(ScalarType::CheckedReference { .. }))
            )
        }
        ScalarExpression::Call {
            receiver,
            name,
            type_arguments,
            ..
        } => {
            if let Some((_, checked)) = core_pointer_cast_dereference_type(expression) {
                return checked;
            }
            let qualified = project.map_or_else(
                || {
                    receiver
                        .as_ref()
                        .map_or_else(|| name.clone(), |receiver| format!("{receiver}.{name}"))
                },
                |project| {
                    let target = receiver
                        .as_ref()
                        .and_then(|binding| {
                            project
                                .module
                                .namespace_bindings
                                .iter()
                                .find(|namespace| namespace.binding == *binding)
                                .and_then(|namespace| {
                                    project
                                        .modules
                                        .iter()
                                        .find(|candidate| candidate.source == namespace.target)
                                        .copied()
                                })
                        })
                        .unwrap_or(project.module);
                    project_function_name(&target.source, name)
                },
            );
            state
                .raw_call_symbol(expression, &qualified, type_arguments)
                .ok()
                .flatten()
                .and_then(|target| state.signatures.get(target))
                .and_then(|signature| match signature {
                    ScalarType::Callable { outputs, .. } => outputs.outputs.first(),
                    _ => None,
                })
                .is_some_and(|output| matches!(&output.ty, ScalarType::CheckedReference { .. }))
        }
        _ => false,
    }
}

const CHECKED_NON_NULL: &str = "__wosy_std_check_non_null_address";
const CHECKED_IN_EXTENT: &str = "__wosy_std_check_index_in_extent";

fn emit_checked_access_call<'ctx>(
    state: &EmitState<'ctx, '_>,
    name: &str,
    arguments: &[BasicMetadataValueEnum<'ctx>],
    parameters: &[BasicMetadataTypeEnum<'ctx>],
) -> Result<(), String> {
    let ty = state.module.get_context().void_type().fn_type(parameters, false);
    let function = state.module.get_function(name)
        .unwrap_or_else(|| state.module.add_function(name, ty, None));
    if function.get_type() != ty || function.count_basic_blocks() != 0 {
        return Err(format!("reserved checked-access helper collision: {name}"));
    }
    state.builder.build_call(function, arguments, "").map_err(builder_error)?;
    Ok(())
}

// The authored guard module has tiny by-value parameters. Turn their local
// stack cells into SSA before linking so even unoptimized builds need not
// spill and reload them at every checked access.
fn promote_checked_access_parameters(module: &Module<'_>) -> Result<(), String> {
    use inkwell::llvm_sys::error::{LLVMDisposeErrorMessage, LLVMGetErrorMessage};
    use inkwell::llvm_sys::transforms::pass_builder::LLVMRunPasses;
    let options = inkwell::passes::PassBuilderOptions::create();
    let error = unsafe {
        // LLVM accepts an absent target machine for target-independent passes.
        LLVMRunPasses(module.as_mut_ptr(), c"function(mem2reg)".as_ptr(), std::ptr::null_mut(), options.as_mut_ptr())
    };
    if error.is_null() {
        return Ok(());
    }
    let message = unsafe { LLVMGetErrorMessage(error) };
    let text = unsafe { std::ffi::CStr::from_ptr(message) }.to_string_lossy().into_owned();
    unsafe { LLVMDisposeErrorMessage(message) };
    Err(format!("cannot promote checked-access parameters: {text}"))
}

fn link_checked_access_stdlib<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    target: ScalarTargetLayout,
    metadata: PartitionMetadata<'_>,
) -> Result<(), String> {
    let helpers = [
        (CHECKED_NON_NULL, "check_non_null_address"),
        (CHECKED_IN_EXTENT, "check_index_in_extent"),
    ];
    if !helpers.iter().any(|(symbol, _)| module.get_function(symbol).is_some()) {
        return Ok(());
    }
    let policy = metadata.checked_access().ok_or(
        "checked access requires checked_access.w in the project's resolved std package",
    )?;
    policy.used.store(true, std::sync::atomic::Ordering::Relaxed);
    let parsed = crate::parse_source(policy.identity.clone(), policy.text.clone(), &policy.comment_categories);
    if let Some(diagnostic) = parsed.diagnostics.first() {
        return Err(format!("{}: invalid checked-access policy: {diagnostic:?}", policy.identity.path));
    }
    let helper = crate::derive_scalar_program_with_layout(&parsed.result, target);
    let ir = emit_scalar_llvm_with_metadata(&helper, metadata.nested_text())?.into_text();
    let buffer = inkwell::memory_buffer::MemoryBuffer::create_from_memory_range_copy(
        ir.as_bytes(), "checked-access",
    );
    let compiled = context.create_module_from_ir(buffer).map_err(|error| error.to_string())?;
    let main = compiled.get_function("main").ok_or("missing checked-access module entry")?;
    // The stdlib source contains only functions and needs no program entry.
    unsafe { main.delete() };
    for (symbol, name) in helpers {
        let function = compiled.get_function(name)
            .ok_or_else(|| format!("missing stdlib checked-access function: {name}"))?;
        if module.get_function(symbol).is_some() {
            function.as_global_value().set_name(symbol);
        } else {
            unsafe { function.delete() };
        }
    }
    promote_checked_access_parameters(&compiled)?;
    module.link_in_module(compiled).map_err(|error| error.to_string())?;
    let panic = module.get_function(CORE_SYSTEM_PANIC_SYMBOL)
        .ok_or("missing checked-access panic runtime declaration")?;
    let noreturn = inkwell::attributes::Attribute::get_named_enum_kind_id("noreturn");
    panic.add_attribute(inkwell::attributes::AttributeLoc::Function, context.create_enum_attribute(noreturn, 0));
    let inline = inkwell::attributes::Attribute::get_named_enum_kind_id("alwaysinline");
    for (symbol, _) in helpers {
        if let Some(function) = module.get_function(symbol) {
            if function.count_basic_blocks() == 0 {
                return Err(format!("checked-access implementation did not link: {symbol}"));
            }
            function.set_linkage(Linkage::Internal);
            // Inline the existing guard, not an assumption: its comparison
            // and panic still execute except where LLVM proves them dead.
            function.add_attribute(inkwell::attributes::AttributeLoc::Function, context.create_enum_attribute(inline, 0));
        }
    }
    Ok(())
}

fn emit_checked_place_guard<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    invalid: inkwell::values::IntValue<'ctx>,
    panic_name: &str,
    continue_name: &str,
) -> Result<(), String> {
    declare_core_runtime(context, state.module);
    let function = state
        .builder
        .get_insert_block()
        .and_then(|block| block.get_parent())
        .ok_or_else(|| "checked place has no containing function".to_owned())?;
    let panic_block = context.append_basic_block(function, panic_name);
    let continue_block = context.append_basic_block(function, continue_name);
    state
        .builder
        .build_conditional_branch(invalid, panic_block, continue_block)
        .map_err(builder_error)?;
    state.builder.position_at_end(panic_block);
    let panic = state
        .module
        .get_function(CORE_SYSTEM_PANIC_SYMBOL)
        .ok_or_else(|| "core system-panic runtime declaration is missing".to_owned())?;
    state
        .builder
        .build_call(panic, &[], "system_panic")
        .map_err(builder_error)?;
    state.builder.build_unreachable().map_err(builder_error)?;
    state.builder.position_at_end(continue_block);
    Ok(())
}

fn materialize_assignment_values<'ctx, 'module, 'expected>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expressions: &[ScalarExpression],
    output_capacity: usize,
    expected: impl Fn(usize) -> Option<&'expected ScalarType>,
    emit: impl FnMut(
        &mut EmitState<'ctx, 'module>,
        &ScalarExpression,
        Option<&ScalarType>,
        usize,
    ) -> Result<EmitValue<'ctx>, String>,
) -> Result<Vec<AssignmentValue<'ctx>>, String> {
    let mut emit = emit;
    let mut position = 0;
    let mut values = Vec::new();
    for (source_expression, expression) in expressions.iter().enumerate() {
        let same_array_rebind = state.aggregate.as_ref().is_some_and(|aggregate| {
            state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(expression))
                .is_some_and(|ordinal| aggregate.same_array_rebind(ordinal))
        });
        let expected_type = expected(position);
        let value = emit(state, expression, expected_type, output_capacity.saturating_sub(position))?;
        let joined_source = if let ScalarExpression::Name { name, .. } = expression {
            if let Some((owner_slot, _)) = state.joined_return_bindings.get(name) {
                let storage = state
                    .storage
                    .get(name)
                    .expect("joined source has lexical storage")
                    .0;
                let owned = state
                    .builder
                    .build_load(context.bool_type(), *owner_slot, "joined_assignment_owned")
                    .map_err(builder_error)?
                    .into_int_value();
                Some(JoinedAssignmentSource {
                    owner_slot: *owner_slot,
                    storage,
                    owned,
                })
            } else {
                None
            }
        } else {
            None
        };
        let output_types = match &value {
            EmitValue::Aggregate { outputs, .. } => outputs.clone(),
            EmitValue::Unit => vec![ScalarType::Unit],
            EmitValue::Basic(value) => vec![expected_type
                .or_else(|| state.body_call_nodes.and_then(|nodes| nodes.checked_expression_type(expression)))
                .cloned()
                .unwrap_or_else(|| basic_value_type(*value))],
        };
        for (output_position, ty) in output_types.into_iter().enumerate() {
            let provenance = if matches!(ty, ScalarType::RuntimeArray { .. }) {
                runtime_array_assignment_provenance(state, expression, output_position)?
            } else {
                RuntimeArrayAssignmentProvenance { result: RuntimeArrayResultProvenance::FixedWidening, source_name: None }
            };
            let runtime_array_source = provenance.source_name.as_ref().filter(|_| provenance.result.owns())
                .and_then(|name| state.storage.get(name).map(|(storage, _)| *storage));
            let checked_replacement_owner = if matches!(ty, ScalarType::CheckedReference { .. }) {
                match expression {
                    ScalarExpression::Assignment(assignment) => state.assignment_checked_receipts
                        .get(&(assignment.span.start, assignment.span.end, output_position)).copied().flatten(),
                    ScalarExpression::Name { .. } if joined_source.is_some() =>
                        joined_source.map(|source| source.owned),
                    ScalarExpression::Name { name, .. } if state.automatic_return_result_owners.contains_key(name) =>
                        Some(state.checked_owner_flags.get(name).copied()
                            .unwrap_or_else(|| context.bool_type().const_int(1, false))),
                    ScalarExpression::Call { span, .. } => match state.checked_call_owners.get(&(span.start, span.end, output_position)) {
                        Some(CheckedCallOwner::Fresh) => Some(context.bool_type().const_int(1, false)),
                        Some(CheckedCallOwner::Mixed) => state.call_owner_receipts.get(&output_position).map(|receipt| receipt.owned()),
                        _ => None,
                    },
                    _ => None,
                }
            } else { None };
            let value = extract_output(state, &value, output_position)?;
            if ty == ScalarType::Unit {
                values.push(AssignmentValue {
                    source_expression,
                    source_output: output_position,
                    value: EmitValue::Unit,
                    ty,
                    provenance: provenance.clone(),
                    call_flag: None,
                    joined_source: None,
                    checked_replacement_owner: None,
                    runtime_array_source: None,
                    same_array_rebind: false,
                });
                position += 1;
                continue;
            }
            let temporary = entry_storage_alloca(context, state, &ty, "assignment_value")?;
            store_value(context, state, temporary, &ty, value)?;
            let value = if memory::uses_address_value(&ty, state.layouts) {
                EmitValue::Basic(temporary.into())
            } else {
                EmitValue::Basic(
                    state
                        .builder
                        .build_load(
                            basic_type(context, &ty, state.target_layout)?,
                            temporary,
                            "assignment_value",
                        )
                        .map_err(builder_error)?,
                )
            };
            if !expression_delivers_capture_root(expression) {
                capture_transport_value(context, state, value.clone(), &ty, CaptureTransport::Hold)?;
            }
            values.push(AssignmentValue {
                source_expression,
                source_output: output_position,
                value,
                ty,
                provenance: provenance.clone(),
                call_flag: state.call_owner_receipts.get(&output_position).map(|receipt| receipt.owned()),
                joined_source,
                checked_replacement_owner,
                runtime_array_source,
                same_array_rebind: same_array_rebind && output_position == 0,
            });
            position += 1;
        }
    }
    Ok(values)
}

fn basic_value_type(value: BasicValueEnum<'_>) -> ScalarType {
    match value {
        BasicValueEnum::IntValue(value) => match value.get_type().get_bit_width() {
            1 => ScalarType::Bool,
            8 => ScalarType::I8,
            16 => ScalarType::I16,
            32 => ScalarType::I32,
            64 => ScalarType::I64,
            128 => ScalarType::I128,
            width => panic!("unsupported LLVM integer width {width}"),
        },
        BasicValueEnum::FloatValue(value)
            if value.get_type() == value.get_type().get_context().f32_type() =>
        {
            ScalarType::F32
        }
        BasicValueEnum::FloatValue(_) => ScalarType::F64,
        BasicValueEnum::PointerValue(_) => ScalarType::RawPointer(Box::new(ScalarType::I8)),
        BasicValueEnum::ArrayValue(_)
        | BasicValueEnum::StructValue(_)
        | BasicValueEnum::VectorValue(_)
        | BasicValueEnum::ScalableVectorValue(_) => {
            panic!("unsupported inferred LLVM assignment value")
        }
    }
}

fn emit_block_item<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    item: &ScalarBlockItem,
) -> Result<EmitValue<'ctx>, String> {
    match item {
        ScalarBlockItem::LocalFunction(declaration) => closure_cells::emit_declaration(context, state, declaration),
        ScalarBlockItem::LocalBinding(binding) => {
            if binding.is_raw_uninitialized() {
                install_unwritten_raw_local(context, state, binding)?;
                return Ok(EmitValue::Unit);
            }
            if let [receiver] = binding.receivers.as_slice() {
                if matches!(receiver.ty, ScalarType::Struct(_) | ScalarType::Array { .. })
                    && (receiver.allocator.is_some() || binding.fallible_allocation_span.is_some())
                {
                    ownership::install_materialized_binding(context, state, receiver, &binding.value,
                        expression::ExpressionPath::Single, binding.fallible_allocation_span.is_some())?;
                    return Ok(EmitValue::Unit);
                }
            }
            let value = emit_binding_value(context, state, binding)?;
            store_binding_outputs(context, state, binding, value)?;
            Ok(EmitValue::Unit)
        }
        ScalarBlockItem::Expression(ScalarExpression::Assignment(assignment)) =>
            emit_assignment(context, state, assignment, 0),
        ScalarBlockItem::Expression(expression) => {
            if let Some(result) = expression::emit_projected_branch_outputs(context, state, expression, 0, expression::ExpressionPath::Single)? {
                return Ok(result);
            }
            emit_expression(context, state, expression)
        },
        ScalarBlockItem::Assignment(assignment) => emit_assignment(context, state, assignment, 0),
    }
}

fn projected_installation(
    state: &EmitState<'_, '_>, binding: &crate::ScalarBinding,
) -> Option<(crate::SemanticFlowPoint, crate::SemanticFlowPoint)> {
    let install = prepared_binding_installation(state, binding)?;
    Some((install, state.projected_callers.installed_at(install)?))
}

fn prepared_binding_installation(
    state: &EmitState<'_, '_>, binding: &crate::ScalarBinding,
) -> Option<crate::SemanticFlowPoint> {
    if let Some(nodes) = state.body_call_nodes {
        nodes.semantic_binding_install(binding)
    } else {
        state.initializer_nodes?.semantic_binding_install(binding)
    }
}

fn local_fixed_binding(
    state: &EmitState<'_, '_>, binding: &crate::ScalarBinding,
) -> Option<crate::scalar::PreparedLocalBacking> {
    let proof = state.runtime_branches?;
    proof.local_fixed.get(&prepared_binding_installation(state, binding)?).copied()
}

fn emit_project_block_item<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    item: &ScalarBlockItem,
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    match item {
        ScalarBlockItem::LocalFunction(_) => return Err("frontend-only closure test: LLVM emission is not enabled".into()),
        ScalarBlockItem::LocalBinding(binding) => {
            if binding.is_raw_uninitialized() {
                install_unwritten_raw_local(context, state, binding)?;
                return Ok(EmitValue::Unit);
            }
            if let [receiver] = binding.receivers.as_slice() {
                let explicit_projection = state.projected_producer.as_ref().zip(state.body_call_nodes)
                    .and_then(|(producer, nodes)| producer.request(nodes, binding, 0));
                let force_typed_materialization = explicit_projection.is_some();
                if !force_typed_materialization && receiver.allocator.is_some()
                    && binding.fallible_allocation_span.is_none() && !binding.is_allocation
                    && matches!(receiver.ty, ScalarType::Array { .. })
                    && local_fixed_binding(state, binding).is_some()
                {
                    // Evaluate exactly once via the unchanged typed
                    // initializer, without calling a physical allocator.
                    // A frame proof preserves the exact local slot for
                    // checked addresses rather than eliding its identity.
                    let value = emit_project_typed_expression(context, state, &binding.value, &receiver.ty, module, modules)?;
                    store_binding_outputs(context, state, binding, value)?;
                    return Ok(EmitValue::Unit);
                }
                if force_typed_materialization ||
                    (matches!(receiver.ty, ScalarType::Struct(_) | ScalarType::Array { .. })
                    && (receiver.allocator.is_some() || binding.fallible_allocation_span.is_some()))
                {
                    let materialized = ownership::install_materialized_binding(context, state, receiver, &binding.value,
                        expression::ExpressionPath::Project { module, modules }, binding.fallible_allocation_span.is_some())?;
                    if let Some(selected) = explicit_projection {
                        let nodes = state.body_call_nodes.ok_or("projected return lost its prepared binding nodes")?;
                        let producer = state.projected_producer.as_mut().ok_or("projected return lost its producer")?;
                        producer.install(nodes, binding, 0, selected, materialized)?;
                    } else if let Some(retirement) = state.runtime_branches.and_then(|body|
                        body.named_retirements.get(&prepared_binding_installation(state, binding)?)).copied()
                    {
                        if retirement.receiver != 0 {
                            return Err("named retirement does not match its materialized receiver".into());
                        }
                        state.storage.named_retirement_sites.insert(materialized.storage.pointer, retirement);
                    }
                    owner_receipt::capture_installed_field_binding(context, state, binding)?;
                    return Ok(EmitValue::Unit);
                }
            }
            if binding.is_allocation {
                let receiver = binding
                    .receivers
                    .first()
                    .ok_or_else(|| "runtime allocation has no receiver".to_owned())?;
                let ScalarType::RuntimeArray { element, .. } = &receiver.ty else {
                    return Err("allocation binding requires a runtime array type".to_owned());
                };
                let length = receiver
                    .allocation_length
                    .as_ref()
                    .ok_or_else(|| "runtime allocation has no length".to_owned())?;
                let length = take_basic(emit_project_typed_expression(
                    context,
                    state,
                    length,
                    &ScalarType::U64,
                    module,
                    modules,
                )?)?
                .into_int_value();
                install_local_runtime_array(context, state, binding, receiver, element, length)?;
                return Ok(EmitValue::Unit);
            }
            let value = emit_project_binding_value(context, state, binding, module, modules)?;
            store_binding_outputs(context, state, binding, value)?;
            if let Some((install, site)) = projected_installation(state, binding) {
                let mut caller = state.projected_callers.remove(site).ok_or("missing anchored ownership route")?;
                caller.finish_binding(context, state.builder, install, binding.receivers.len())?;
                state.projected_callers.replace(caller);
            }
            Ok(EmitValue::Unit)
        }
        ScalarBlockItem::Expression(ScalarExpression::Assignment(assignment)) =>
            emit_project_assignment(context, state, assignment, module, modules, 0),
        ScalarBlockItem::Expression(expression) => {
            if let Some(result) = expression::emit_projected_branch_outputs(context, state, expression, 0,
                expression::ExpressionPath::Project { module, modules })? {
                return Ok(result);
            }
            emit_project_expression(context, state, expression, module, modules)
        }
        ScalarBlockItem::Assignment(assignment) =>
            emit_project_assignment(context, state, assignment, module, modules, 0),
    }
}

mod integer_modes;
mod expression;
mod self_tail;
use expression::{
    emit_contextual_aggregate, emit_expression, emit_project_expression, emit_project_typed_expression,
};
mod return_memory;
use return_memory::{
    emit_automatic_return_result, emit_return, finish_block_return, record_forwarded_return_owner,
    record_named_branch_return_owners,
    transfer_automatic_return_result,
};
fn project_function_name(source: &wosy_syntax::SourceIdentity, name: &str) -> String {
    let mut symbol = String::from("wosy_fn");
    for component in [
        source.package.as_str(),
        source.path.as_str(),
        source.revision.as_str(),
        name,
    ] {
        symbol.push_str("__");
        for byte in component.as_bytes() {
            write!(symbol, "{byte:02x}").expect("writing to a String cannot fail");
        }
    }
    symbol
}

fn llvm_extern_identity(
    source: &wosy_syntax::SourceIdentity,
    binding: &str,
    import_module: &str,
    import_name: &str,
    signature: &ScalarType,
) -> LlvmExternIdentity {
    let internal_name = encoded_llvm_name(
        "wosy_extern",
        [
            source.package.as_str(),
            source.path.as_str(),
            source.revision.as_str(),
            binding,
            import_module,
            import_name,
        ],
    );
    LlvmExternIdentity {
        internal_name,
        import_module: import_module.to_owned(),
        import_name: match import_name.strip_prefix('_') {
            Some(private_name) => private_name.to_owned(),
            None => import_name.to_owned(),
        },
        signature: signature.clone(),
    }
}

fn project_extern_lookup_key(
    source: &wosy_syntax::SourceIdentity,
    binding: &str,
    import_module: &str,
    name: &str,
) -> String {
    encoded_llvm_name(
        "wosy_extern_lookup",
        [
            source.package.as_str(),
            source.path.as_str(),
            source.revision.as_str(),
            binding,
            import_module,
            name,
        ],
    )
}

fn encoded_llvm_name<'a>(prefix: &str, components: impl IntoIterator<Item = &'a str>) -> String {
    let mut symbol = prefix.to_owned();
    for component in components {
        symbol.push_str("__");
        for byte in component.as_bytes() {
            write!(symbol, "{byte:02x}").expect("writing to a String cannot fail");
        }
    }
    symbol
}

struct LlvmSpecialization<'a> {
    function: Cow<'a, ScalarFunction>,
    name: String,
    template: &'a ScalarFunction,
    item_ordinal: usize,
    arm_index: Option<usize>,
    substitutions: BTreeMap<String, ScalarType>,
}

enum EmissionPolicy {
    RawCompatibility,
    Prepared,
}

#[derive(Clone, Copy)]
enum GenericInitializerInput<'a> {
    RawStandalone(&'a crate::scalar::PreparedProgram),
    RawProject(&'a crate::PreparedScalarProject, &'a ScalarBuildValidation<'a>),
    PreparedRows(&'a crate::PreparedScalarProject, &'a ScalarBuildValidation<'a>),
}

impl GenericInitializerInput<'_> {
    fn prepared_render(self) -> bool {
        matches!(self, Self::PreparedRows(..))
    }

    fn visit_body_overloads(
        self,
        module: usize,
        item: usize,
        mut visitor: impl FnMut(&ResolvedCallTarget) -> Result<(), String>,
    ) -> Result<(), String> {
        let missing = || {
            format!("internal error: missing callable overload reservation rows (module {module}, item {item})")
        };
        match self {
            Self::RawStandalone(prepared) => prepared
                .body_overload_reservations(item)
                .ok_or_else(missing)?
                .try_for_each(&mut visitor),
            Self::RawProject(prepared, _) | Self::PreparedRows(prepared, _) => prepared
                .body_overload_reservations(module, item)
                .ok_or_else(missing)?
                .try_for_each(&mut visitor),
        }
    }

    fn bind_body<'a>(
        &'a self,
        module: usize,
        item: usize,
        arm: Option<usize>,
        body: &'a ScalarBlock,
    ) -> Result<Option<CallableBodyCallNodes<'a>>, String> {
        match self {
            Self::RawStandalone(prepared) => prepared.bind_body(item, arm, body).map(Some),
            Self::RawProject(prepared, _) | Self::PreparedRows(prepared, _) => prepared
                .bind_callable_body_call_nodes(module, item, arm, body)
                .map(Some),
        }
    }

    fn uses_owned_capture_runtime(self) -> bool {
        match self {
            Self::RawStandalone(prepared) => prepared.uses_owned_capture_runtime(),
            Self::RawProject(_, validation) | Self::PreparedRows(_, validation) =>
                validation.uses_owned_capture_runtime(),
        }
    }

    fn bind_initializer_lexical_for_emission<'a>(
        &'a self,
        module: usize,
        path: &[wosy_syntax::ByteSpan],
        body: &'a ScalarBlock,
    ) -> Result<(crate::scalar::BoundLexicalCallable<'a>, &'a ScalarReferenceCfg, bool), String> {
        match self {
            Self::RawStandalone(prepared) => prepared.bind_initializer_lexical_build_body(path, body),
            Self::RawProject(_, validation) | Self::PreparedRows(_, validation) =>
                validation.bind_initializer_lexical_build_body(module, path, body),
        }
    }

    fn bind_lexical_for_emission<'a>(
        &'a self,
        module: usize,
        item: usize,
        arm: Option<usize>,
        path: &[wosy_syntax::ByteSpan],
        body: &'a ScalarBlock,
    ) -> Result<(crate::scalar::BoundLexicalCallable<'a>, &'a ScalarReferenceCfg, bool), String> {
        match self {
            Self::RawStandalone(prepared) => prepared.bind_lexical_build_body(item, arm, path, body),
            Self::RawProject(_, validation) | Self::PreparedRows(_, validation) =>
                validation.bind_lexical_build_body(module, item, arm, path, body),
        }
    }

}

mod initializer_calls;
use initializer_calls::{
    collect_body_overload_reservations, prepared_initializer_overloads, InitializerSymbols,
    PreparedCall,
};

fn generic_specializations<'a>(
    modules: impl Iterator<
            Item = (
                usize,
                &'a wosy_syntax::SourceIdentity,
                &'a [ScalarItem],
                &'a ModuleInitializationRegion,
            ),
        > + Clone,
    symbol: impl Fn(&wosy_syntax::SourceIdentity, &str) -> String,
    prepared_render: bool,
) -> Result<BTreeMap<usize, BTreeMap<String, LlvmSpecialization<'a>>>, String> {
    let mut templates = HashMap::new();
    let mut specializations = BTreeMap::new();
    for (module_ordinal, source, items, _) in modules.clone() {
        specializations.insert(module_ordinal, BTreeMap::new());
        for (item_ordinal, item) in items.iter().enumerate() {
            if let ScalarItem::Function(function) = item {
                if !function.generic_parameters.is_empty() && function.overload_arms.is_empty() {
                    templates.insert(
                        (source, function.name_span),
                        (module_ordinal, item_ordinal, function),
                    );
                }
            }
        }
    }
    for (_, _, _, region) in modules {
        let mut reserve = |target: &ModuleInitializationCallTarget| -> Result<(), String> {
            let ModuleInitializationCallTarget::Generic {
                declaration,
                type_arguments,
            } = target
            else {
                return Ok(());
            };
            let &(module_ordinal, item_ordinal, function) = templates
                .get(&(&declaration.source, declaration.range))
                .ok_or_else(|| {
                    format!(
                        "internal error: missing initializer generic declaration {declaration:?}"
                    )
                })?;
            insert_generic_specialization(
                specializations
                    .get_mut(&module_ordinal)
                    .expect("initializer template belongs to an indexed module"),
                function,
                item_ordinal,
                type_arguments,
                &symbol(&declaration.source, &function.name),
            )
        };
        if prepared_render {
            for target in region.call_targets()? {
                reserve(target?)?;
            }
        } else {
            for (_, unqualified, target) in region.legacy_reservation_targets()? {
                if unqualified {
                    reserve(target)?;
                }
            }
        }
    }
    Ok(specializations)
}
mod generic_reservation;
use generic_reservation::reserve_checked_body_generics;

fn insert_generic_specialization<'a>(
    specializations: &mut BTreeMap<String, LlvmSpecialization<'a>>,
    function: &'a ScalarFunction,
    item_ordinal: usize,
    arguments: &[ScalarType],
    base: &str,
) -> Result<(), String> {
    if function.generic_parameters.len() != arguments.len() {
        return Err("validated generic call has invalid type argument arity".to_owned());
    }
    let lookup = generic_specialization_key(base, arguments);
    specializations.entry(lookup).or_insert_with(|| {
        let signature = substitute_generic_signature(function, arguments);
        let name = generic_specialization_name(base, arguments);
        let mut body = function.clone();
        body.signature = signature;
        body.generic_parameters.clear();
        LlvmSpecialization {
            function: Cow::Owned(body),
            name,
            template: function,
            item_ordinal,
            arm_index: None,
            substitutions: function.generic_parameters.iter().zip(arguments)
                .map(|(parameter, argument)| (parameter.name.clone(), argument.clone())).collect(),
        }
    });
    Ok(())
}

fn selected_overload_specializations(
    items: &[ScalarItem],
    symbol: impl Fn(&str) -> String,
    selections: impl IntoIterator<Item = (String, ScalarOverloadSelection)>,
) -> BTreeMap<String, LlvmSpecialization<'_>> {
    let overloads = items
        .iter()
        .enumerate()
        .filter_map(|(index, item)| match item {
            ScalarItem::Function(function) if !function.overload_arms.is_empty() => {
                Some((function.name.as_str(), (index, function)))
            }
            _ => None,
        })
        .collect::<BTreeMap<_, _>>();
    let mut selections = selections.into_iter().collect::<Vec<_>>();
    let mut specializations = BTreeMap::new();
    for (name, (_, overload)) in &overloads {
        for (arm_index, arm) in overload.overload_arms.iter().enumerate() {
            if arm.generic_parameters.is_empty() {
                selections.push((
                    (*name).to_owned(),
                    ScalarOverloadSelection {
                        arm_index,
                        substitutions: BTreeMap::new(),
                    },
                ));
            }
        }
    }
    for (name, selection) in selections {
        let Some(&(item_ordinal, overload)) = overloads.get(name.as_str()) else {
            continue;
        };
        let Some(arm) = overload.overload_arms.get(selection.arm_index) else {
            continue;
        };
        let base = symbol(&overload.name);
        let lookup = selected_overload_lookup_key(&base, &selection);
        specializations.entry(lookup).or_insert_with(||
            make_overload_specialization(arm, item_ordinal, &base, selection));
    }
    specializations
}

fn make_overload_specialization<'a>(
    arm: &'a ScalarFunction,
    item_ordinal: usize,
    base: &str,
    selection: ScalarOverloadSelection,
) -> LlvmSpecialization<'a> {
    let arguments = arm.generic_parameters.iter()
        .map(|parameter| selection.substitutions[&parameter.name].clone())
        .collect::<Vec<_>>();
    let name = generic_specialization_name(
        &encoded_llvm_name("wosy_overload", [base, &selection.arm_index.to_string()]),
        &arguments,
    );
    LlvmSpecialization {
        function: if arguments.is_empty() {
            Cow::Borrowed(arm)
        } else {
            let mut function = arm.clone();
            function.signature = substitute_generic_signature(arm, &arguments);
            function.generic_parameters.clear();
            Cow::Owned(function)
        },
        name,
        template: arm,
        item_ordinal,
        arm_index: Some(selection.arm_index),
        substitutions: selection.substitutions,
    }
}

fn selected_overload_lookup_key(name: &str, selection: &ScalarOverloadSelection) -> String {
    let substitutions = selection
        .substitutions
        .values()
        .map(generic_type_name)
        .collect::<Vec<_>>()
        .join(",");
    format!("{name}<arm:{},{}>", selection.arm_index, substitutions)
}

fn substitute_generic_signature(function: &ScalarFunction, arguments: &[ScalarType]) -> ScalarType {
    let substitutions = function
        .generic_parameters
        .iter()
        .zip(arguments)
        .map(|(parameter, argument)| (parameter.name.as_str(), argument))
        .collect::<BTreeMap<_, _>>();
    substitute_generic_type(&function.signature, &substitutions)
}

fn substitute_generic_type(
    ty: &ScalarType,
    substitutions: &BTreeMap<&str, &ScalarType>,
) -> ScalarType {
    let substitutions = substitutions.iter().map(|(name, ty)| (name.to_string(), (*ty).clone())).collect();
    crate::scalar::substitute_type(ty, &substitutions)
}

fn specialization_lookup_key(
    name: &str,
    arguments: &[crate::scalar::ScalarTypeArgument],
) -> String {
    if arguments.is_empty() {
        name.to_owned()
    } else {
        generic_specialization_key(
            name,
            &arguments
                .iter()
                .map(|argument| argument.ty.clone())
                .collect::<Vec<_>>(),
        )
    }
}

fn generic_specialization_key(name: &str, arguments: &[ScalarType]) -> String {
    let tuple = arguments
        .iter()
        .map(generic_type_name)
        .collect::<Vec<_>>()
        .join(",");
    format!("{name}<{tuple}>")
}

fn generic_specialization_name(name: &str, arguments: &[ScalarType]) -> String {
    let tuple = arguments
        .iter()
        .map(generic_type_name)
        .collect::<Vec<_>>()
        .join(",");
    encoded_llvm_name("wosy_generic", [name, tuple.as_str()])
}

fn generic_type_name(ty: &ScalarType) -> String {
    match ty {
        ScalarType::Unit => "unit".into(),
        ScalarType::Bool => "bool".into(),
        ScalarType::I8 => "i8".into(),
        ScalarType::I16 => "i16".into(),
        ScalarType::I32 => "i32".into(),
        ScalarType::I64 => "i64".into(),
        ScalarType::I128 => "i128".into(),
        ScalarType::U8 => "u8".into(),
        ScalarType::U16 => "u16".into(),
        ScalarType::U32 => "u32".into(),
        ScalarType::U64 => "u64".into(),
        ScalarType::U128 => "u128".into(),
        ScalarType::F32 => "f32".into(),
        ScalarType::F64 => "f64".into(),
        ScalarType::Char => "char".into(),
        ScalarType::ArtifactId => "artifact_id".into(),
        ScalarType::StorageRegion => "storage_region".into(),
        ScalarType::RawPointer(inner) => format!("ptr({})", generic_type_name(inner)),
        ScalarType::CheckedReference { mutability, inner } => format!(
            "checked_{}({})",
            match mutability {
                crate::scalar::ScalarReferenceMutability::Shared => "shared",
                crate::scalar::ScalarReferenceMutability::Mutable => "mutable",
            },
            generic_type_name(inner)
        ),
        ScalarType::Array {
            element, length, ..
        } => format!("array({};{length})", generic_type_name(element)),
        ScalarType::RuntimeArray { element, .. } => {
            format!("array({})", generic_type_name(element))
        }
        ScalarType::Callable {
            outputs,
            parameters,
        } => format!(
            "fn({})->({})",
            parameters
                .iter()
                .map(generic_type_name)
                .collect::<Vec<_>>()
                .join(","),
            outputs
                .outputs
                .iter()
                .map(|output| generic_type_name(&output.ty))
                .collect::<Vec<_>>()
                .join(",")
        ),
        ScalarType::Named { name, .. } => format!("named({name})"),
        ScalarType::Qualified {
            receiver, member, ..
        } => format!("qualified({receiver}.{member})"),
        ScalarType::Struct(id) => format!(
            "struct({}:{}:{}:{})",
            id.source.package, id.source.path, id.source.revision, id.index
        ),
        ScalarType::Enum(id) => format!(
            "enum({}:{}:{}:{})",
            id.source.package, id.source.path, id.source.revision, id.index
        ),
        ScalarType::Error => "error".into(),
    }
}

fn project_global_name(source: &wosy_syntax::SourceIdentity, name: &str) -> String {
    project_function_name(source, &format!("global_{name}"))
}

fn project_runtime_array_name(source: &wosy_syntax::SourceIdentity, name: &str) -> String {
    project_global_name(source, name)
}

fn project_namespace_target<'a, 'ctx, 'module>(
    names: &'a ProjectNames<'ctx, 'module>,
    module: &ScalarModule,
    receiver: &str,
) -> Result<&'a ModuleNames<'ctx, 'module>, String> {
    let source = names.for_module(module).namespaces
        .get(receiver)
        .ok_or_else(|| format!("unknown namespace binding {receiver}"))?;
    names.positions
        .get(*source)
        .map(|&position| &names.scopes[position])
        .ok_or_else(|| format!("missing namespace target {}", source.path))
}

fn project_member_global<'ctx, 'module>(
    target: &ModuleNames<'ctx, 'module>,
    name: &str,
) -> Result<(Option<GlobalValue<'ctx>>, &'module ScalarType), String> {
    let member = target.members.get(name).ok_or_else(|| format!("unknown LLVM member {name}"))?;
    let global = target.globals.get(name).map(|(global, _)| *global);
    if *member.ty != ScalarType::Unit && global.is_none() {
        return Err(format!("unknown LLVM member storage {name}"));
    }
    Ok((global, member.ty))
}

fn unit_values(items: &[ScalarItem]) -> BTreeSet<&str> {
    items
        .iter()
        .filter_map(|item| match item {
            ScalarItem::Binding(binding) if binding.declared_type == ScalarType::Unit => {
                Some(binding.name.as_str())
            }
            _ => None,
        })
        .collect()
}

fn project_module_names<'ctx, 'module>(
    module: &'module ScalarModule,
    globals: &'module BTreeMap<String, GlobalStorage<'ctx>>,
) -> ModuleNames<'ctx, 'module> {
    let mut names = ModuleNames {
        globals: GlobalNames(BTreeMap::new(), Vec::new(), Vec::new()),
        unit_values: BTreeSet::new(),
        members: BTreeMap::new(),
        namespaces: BTreeMap::new(),
        externs: BTreeMap::new(),
    };
    for namespace in &module.namespace_bindings {
        names.namespaces.entry(namespace.binding.as_str()).or_insert(&namespace.target);
    }
    for item in &module.items {
        let binding = match item {
            ScalarItem::Binding(binding) => binding,
            ScalarItem::Extern(declaration) => {
                names.externs.entry(declaration.binding.as_str()).or_insert(declaration);
                continue;
            }
            _ => continue,
        };
        let ty = &binding.declared_type;
        let unsigned = matches!(
            ty,
            ScalarType::U8 | ScalarType::U16 | ScalarType::U32 | ScalarType::U64 | ScalarType::U128
        );
        let member = names.members.entry(binding.name.as_str()).or_insert(MemberName {
            ty,
            unsigned: false,
        });
        member.unsigned |= unsigned;
        if *ty == ScalarType::Unit {
            names.unit_values.insert(binding.name.as_str());
        }
        for name in std::iter::once(binding.name.as_str())
            .chain(binding.receivers.iter().map(|receiver| receiver.name.as_str()))
        {
            if let Some(global) = globals.get(&project_global_name(&module.source, name)) {
                names.globals.0.insert(name, global);
            }
        }
    }
    for item in &module.items {
        if let ScalarItem::Binding(binding) = item {
            if let Some((global, _)) = names.globals.get(&binding.name) {
                let slot = global.as_pointer_value();
                if is_fallible_global_runtime_array(binding) {
                    names.globals.1.push(slot);
                }
                if has_module_nominal_storage(binding) {
                    names.globals.2.push(slot);
                }
            }
        }
    }
    for (name, (_, ty)) in &module.inferred_storage {
        if *ty == ScalarType::Unit {
            names.unit_values.insert(name);
        }
        if !name.starts_with('_') {
            names.members.insert(name, MemberName { ty, unsigned: matches!(
                ty, ScalarType::U8 | ScalarType::U16 | ScalarType::U32 | ScalarType::U64 | ScalarType::U128
            )});
        }
        if let Some(global) = globals.get(&project_global_name(&module.source, name)) {
            names.globals.0.insert(name, global);
        }
    }
    names
}

#[cfg(test)]
mod tests;
