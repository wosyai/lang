use super::*;
use crate::scalar::{PreparedCaptureCell, ReferenceBindingId};

fn lexical_entry_name(owner_symbol: &str, occurrence: &wosy_syntax::SourceSpan) -> String {
    let start = occurrence.range.start.to_string();
    let end = occurrence.range.end.to_string();
    let source = &occurrence.source;
    encoded_llvm_name(
        "wosy_lexical_entry",
        [owner_symbol, &source.project, &source.package, &source.path, &source.revision, &start, &end],
    )
}

fn declare_lexical_entry<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    owner_symbol: &str,
    occurrence: &wosy_syntax::SourceSpan,
    checked_shape: FunctionType<'ctx>,
) -> Result<FunctionValue<'ctx>, String> {
    let name = lexical_entry_name(owner_symbol, occurrence);
    let signature = super::callable_value::with_environment(context, checked_shape);
    if let Some(existing) = module.get_function(&name) {
        if existing.get_type() != signature {
            return Err(format!("lexical callable entry shape differs for {occurrence:?}"));
        }
        return Ok(existing);
    }
    Ok(module.add_function(&name, signature, Some(Linkage::Private)))
}

// Intended for the exact typed closure ABI path. This is a compile-time map
// of the already-materialized cells, not a runtime map or env allocator.
#[derive(Default)]
struct CapturedStorage<'ctx> {
    active: BTreeMap<ReferenceBindingId, (String, StorageBinding<'ctx>)>,
    scopes: Vec<Vec<ReferenceBindingId>>,
}

impl<'ctx> CapturedStorage<'ctx> {
    fn enter_scope(&mut self) {
        self.scopes.push(Vec::new());
    }

    fn install(
        &mut self,
        identity: ReferenceBindingId,
        declared_name: String,
        live: StorageBinding<'ctx>,
    ) -> Result<(), String> {
        let scope = self.scopes.last_mut()
            .ok_or_else(|| "capture storage has no active lexical scope".to_owned())?;
        if self.active.contains_key(&identity) {
            return Err("capture cell identity already has live storage".into());
        }
        scope.push(identity.clone());
        self.active.insert(identity, (declared_name, live));
        Ok(())
    }

    fn require(
        &self,
        identity: &ReferenceBindingId,
        declared_name: &str,
        ty: &ScalarType,
    ) -> Result<PointerValue<'ctx>, String> {
        let (name, (address, actual)) = self.active.get(identity)
            .ok_or_else(|| "missing resolved closure capture cell".to_owned())?;
        if name != declared_name || actual != ty {
            return Err("closure capture cell does not match its checked declaration".into());
        }
        Ok(*address)
    }

    fn leave_scope(&mut self) -> Result<(), String> {
        let scope = self.scopes.pop()
            .ok_or_else(|| "capture storage scope ended without an entry".to_owned())?;
        for binding in scope {
            if self.active.remove(&binding).is_none() {
                return Err("active capture cell disappeared before lexical scope exit".into());
            }
        }
        Ok(())
    }
}

// Captured view = pointers to the exact live cells, not clones of those values.
// The owning allocation/promotion/lifetime decisions are supplied by the
// completed checked body plan, never minted by this low-level ABI helper.
fn frame_view_type<'ctx>(context: &'ctx Context, cells: &[PreparedCaptureCell]) -> StructType<'ctx> {
    let pointer = context.ptr_type(AddressSpace::default());
    // Slot zero is the owning graph node, or null for a proven stack view.
    // Subsequent slots hold the exact value-cell payload addresses.
    context.struct_type(
        &std::iter::repeat_n(BasicTypeEnum::from(pointer), cells.len() + 1).collect::<Vec<_>>(),
        false,
    )
}

fn install_frame_view<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    destination: PointerValue<'ctx>,
    cells: &[PreparedCaptureCell],
    live_storage: &CapturedStorage<'ctx>,
    owner: PointerValue<'ctx>,
) -> Result<(), String> {
    let view = frame_view_type(context, cells);
    let owner_slot = builder.build_struct_gep(view, destination, 0, "capture_view_owner")
        .map_err(builder_error)?;
    builder.build_store(owner_slot, owner).map_err(builder_error)?;
    for (index, cell) in cells.iter().enumerate() {
        let address = live_storage.require(&cell.identity, &cell.declared_name, &cell.ty)?;
        let index = u32::try_from(index + 1).map_err(|_| "frame slot exceeds LLVM field index width")?;
        let slot = builder
            .build_struct_gep(view, destination, index, "captured_cell_slot")
            .map_err(builder_error)?;
        builder.build_store(slot, address).map_err(builder_error)?;
    }
    Ok(())
}

fn load_frame_view<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    frame: PointerValue<'ctx>,
    cells: &[PreparedCaptureCell],
    inherited: &mut CapturedStorage<'ctx>,
) -> Result<(), String> {
    let view = frame_view_type(context, cells);
    let pointer = context.ptr_type(AddressSpace::default());
    for (index, cell) in cells.iter().enumerate() {
        let index = u32::try_from(index + 1).map_err(|_| "frame slot exceeds LLVM field index width")?;
        let slot = builder
            .build_struct_gep(view, frame, index, "captured_cell_slot")
            .map_err(builder_error)?;
        let BasicValueEnum::PointerValue(address) = builder
            .build_load(pointer, slot, "captured_cell_address")
            .map_err(builder_error)?
        else {
            return Err("captured cell view is not represented as an LLVM pointer".into());
        };
        inherited.install(
            cell.identity.clone(),
            cell.declared_name.clone(),
            (address, cell.ty.clone()),
        )?;
    }
    Ok(())
}

// Populate the ordinary lexical storage used for reads/writes from this
// invocation's bound receipts. No copy or new backing address is created.
fn bind_inherited_storage<'ctx>(
    inherited: &CapturedStorage<'ctx>,
    cells: &[PreparedCaptureCell],
    storage: &mut StorageBindings<'ctx>,
) -> Result<(), String> {
    storage.track_capture_declarations(cells.iter().map(|c| c.identity.declaration_span));
    for cell in cells {
        if storage.get(&cell.declared_name).is_some() {
            return Err(format!("capture collides with entry storage {}", cell.declared_name));
        }
        let address = inherited.require(&cell.identity, &cell.declared_name, &cell.ty)?;
        storage.insert_with_token(
            cell.declared_name.clone(),
            (address, cell.ty.clone()),
            Some(cell.identity.declaration_span),
        );
    }
    Ok(())
}

// This consumes storage already selected by local/owned placement. It
// materializes no cell, merely binds each view slot to the known live one.
fn bind_lexical_frame_storage<'ctx>(
    enclosing: &StorageBindings<'ctx>,
    cells: &[PreparedCaptureCell],
) -> Result<CapturedStorage<'ctx>, String> {
    let mut frame = CapturedStorage::default();
    frame.enter_scope();
    for cell in cells {
        let slot = enclosing
            .checked_get(&cell.declared_name, cell.identity.declaration_span)
            .filter(|(_, ty)| *ty == cell.ty)
            .ok_or_else(|| format!(
                "missing live declaration for capture {} at {:?}",
                cell.declared_name, cell.identity.declaration_span,
            ))?;
        frame.install(cell.identity.clone(), cell.declared_name.clone(), slot.clone())?;
    }
    Ok(frame)
}

#[derive(Clone)]
pub(super) struct LexicalFrameInput<'ctx, 'body> {
    pub(super) entry: FunctionValue<'ctx>,
    pub(super) cells: std::borrow::Cow<'body, [PreparedCaptureCell]>,
    view_confined: bool,
}

impl<'ctx> LexicalFrameInput<'ctx, '_> {
    pub(super) fn forward_promoted_cells(
        &self,
        context: &'ctx Context,
        builder: &Builder<'ctx>,
        captures: &mut closure_runtime::ActiveCaptureCells<'ctx>,
        promotions: &CapturePromotionIndex,
        storage: &StorageBindings<'ctx>,
    ) -> Result<(), String> {
        if self.cells.iter().all(|cell| !promotions.requires_managed_cell(&cell.identity)) {
            return Ok(());
        }
        let frame = self.entry.get_last_param().ok_or("missing lexical frame parameter")?
            .into_pointer_value();
        let spec = managed_frame_storage_type(context, &self.cells);
        let pointer = context.ptr_type(AddressSpace::default());
        let parent_addresses = bind_lexical_frame_storage(storage, &self.cells)?;
        for (index, cell) in self.cells.iter().enumerate() {
            if !promotions.requires_managed_cell(&cell.identity) {
                continue;
            }
            let edge = frame_owner_index(self.cells.len(), index)?;
            let address = builder.build_struct_gep(spec, frame, edge, "inherited_capture_node")
                .map_err(builder_error)?;
            let node = builder.build_load(pointer, address, "inherited_cell_source")
                .map_err(builder_error)?.into_pointer_value();
            let payload = parent_addresses.require(&cell.identity, &cell.declared_name, &cell.ty)?;
            captures.record(cell.identity.clone(), closure_runtime::CaptureNode {
                identity: node, payload,
            }, false)?;
        }
        Ok(())
    }

    // Entry receivers share the published outer binding cells. There is no
    // synthetic value parameter, name guess, or copy of the cell's contents.
    pub(super) fn install(
        &self,
        context: &'ctx Context,
        builder: &Builder<'ctx>,
        storage: &mut StorageBindings<'ctx>,
    ) -> Result<(), String> {
        if !builder.get_insert_block().and_then(|block| block.get_parent())
            .is_some_and(|function| function == self.entry)
        {
            return Err("capture receipts do not belong to this lexical entry".into());
        }
        let Some(frame) = self.entry.get_last_param() else {
            return Err("lexical callable has no published frame".into());
        };
        let BasicValueEnum::PointerValue(frame) = frame else {
            return Err("lexical callable frame is not a pointer".into());
        };
        let mut captures = CapturedStorage::default();
        captures.enter_scope();
        load_frame_view(context, builder, frame, &self.cells, &mut captures)?;
        bind_inherited_storage(&captures, &self.cells, storage)
    }
}

// The storage passed here is already placed by the compiler's whole-binding
// ownership plan. A view is only a set of addresses. Its caller decides the
// dynamic allocation and disposal of the view and its captured cells.
pub(super) fn construct_lexical_descriptor<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    destination: Option<(PointerValue<'ctx>, PointerValue<'ctx>)>,
    lexical: &LexicalFrameInput<'ctx, '_>,
    storage: &StorageBindings<'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    if lexical.cells.is_empty() {
        if destination.is_some() {
            return Err("capture-free lexical callable does not allocate a view".into());
        }
        return Ok(super::callable_value::capture_free_descriptor(context, lexical.entry));
    }
    let Some((destination, owner)) = destination else {
        return Err("captured lexical callable has no planned frame view".into());
    };
    let bound = bind_lexical_frame_storage(storage, &lexical.cells)?;
    install_frame_view(context, builder, destination, &lexical.cells, &bound, owner)?;
    super::callable_value::captured_descriptor(context, builder, lexical.entry, destination)
}

// One table per concrete enclosing callable. The ordinal identifies the
// exact prepared declaration under the owner; the public constructor still
// checks the same borrowed AST node, not merely an equal source offset.
/// The payload and node are two views of the same promoted declaration.
/// Callers cannot derive a graph edge from the presence of a raw value.
fn emit_owned_frame<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    target: ScalarTargetLayout,
    frame: &LexicalFrameInput<'ctx, '_>,
    storage: &StorageBindings<'ctx>,
    managed_cells: &BTreeMap<ReferenceBindingId, closure_runtime::CaptureNode<'ctx>>,
) -> Result<(EmitValue<'ctx>, closure_runtime::CaptureNode<'ctx>), String> {
    if frame.cells.is_empty() || frame.view_confined {
        return Err("owned lexical frame must be backed by a non-local captured view".into());
    }
    let exact = bind_lexical_frame_storage(storage, &frame.cells)?;
    let captures = frame.cells.iter().map(|cell| {
        let known = managed_cells.get(&cell.identity)
            .ok_or("owned frame refers to a capture without a managed declaring cell")?;
        if known.payload != exact.require(&cell.identity, &cell.declared_name, &cell.ty)? {
            return Err("owned capture graph node does not match the live binding cell".into());
        }
        Ok(*known)
    }).collect::<Result<Vec<_>, String>>()?;
    let count = u64::try_from(captures.len()).map_err(|_| "capture frame exceeds target layout")?;
    let root_slots = count.checked_mul(2).and_then(|x| x.checked_add(1))
        .ok_or("capture frame width overflow")?;
    let bytes = root_slots.checked_mul(target.pointer_size)
        .ok_or("capture frame byte count overflow")?;
    let runtime = closure_runtime::CaptureRuntime::link(context, module)?;
    let view = runtime.reserve_storage(context, builder, (bytes, target.pointer_alignment))?;
    let ordinary_view = frame_view_type(context, &frame.cells);
    let tail = managed_frame_storage_type(context, &frame.cells);
    let pointer_type = context.ptr_type(AddressSpace::default());
    let first_edge = u32::try_from(count + 1).map_err(|_| "capture graph offsets exceed LLVM field index width")?;
    for (ordinal, cell) in captures.iter().enumerate() {
        let field = u32::try_from(ordinal).ok().and_then(|ordinal| first_edge.checked_add(ordinal))
            .ok_or("capture graph offsets exceed LLVM field index width")?;
        let slot = builder.build_struct_gep(tail, view.payload, field, "captured_node_edge")
            .map_err(builder_error)?;
        builder.build_store(slot, cell.identity).map_err(builder_error)?;
    }
    // Layout of the first (N+1) fields is identical to a proven local view.
    debug_assert_eq!(ordinary_view.count_fields() + first_edge - 1, tail.count_fields());
    let descriptor = construct_lexical_descriptor(
        context, builder, Some((view.payload, view.identity)), frame, storage,
    )?;
    let callback = frame_trace_callback(context, module, &runtime, tail, pointer_type, first_edge)?;
    runtime.publish_storage(context, builder, view, Some(callback), None)?;
    // Caller owns this temporary root until it transfers or discards the
    // descriptor. Emitting a view establishes no implicit destination root.
    Ok((descriptor, view))
}

fn frame_owner_index(cells: usize, ordinal: usize) -> Result<u32, String> {
    let offset = cells.checked_add(1)
        .and_then(|base| base.checked_add(ordinal))
        .ok_or("capture graph offsets exceed LLVM field index width")?;
    u32::try_from(offset).map_err(|_| "capture graph offsets exceed LLVM field index width".into())
}

fn emit_confined_view_with_managed_cells<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    frame: &LexicalFrameInput<'ctx, '_>,
    storage: &StorageBindings<'ctx>,
    captures: &closure_runtime::ActiveCaptureCells<'ctx>,
    promotions: &CapturePromotionIndex,
) -> Result<EmitValue<'ctx>, String> {
    if !frame.view_confined || frame.cells.is_empty() {
        return Err("forwarding a managed owner through a local frame requires an exact confinement proof".into());
    }
    let view_type = managed_frame_storage_type(context, &frame.cells);
    let view = builder.build_alloca(view_type, "borrowed_capture_view").map_err(builder_error)?;
    let no_owner = context.ptr_type(AddressSpace::default()).const_null();
    let live = bind_lexical_frame_storage(storage, &frame.cells)?;
    for (index, cell) in frame.cells.iter().enumerate() {
        let owner = if promotions.requires_managed_cell(&cell.identity) {
            let cell_node = captures.nodes().get(&cell.identity)
                .ok_or("local frame cannot forward a missing promoted cell node")?;
            if cell_node.payload != live.require(&cell.identity, &cell.declared_name, &cell.ty)? {
                return Err("local frame node is not the checked captured storage".into());
            }
            cell_node.identity
        } else {
            no_owner
        };
        let slot = builder.build_struct_gep(view_type, view, frame_owner_index(frame.cells.len(), index)?, "forwarded_capture_owner")
            .map_err(builder_error)?;
        builder.build_store(slot, owner).map_err(builder_error)?;
    }
    // The local frame itself has no external root and no tracing callback.
    construct_lexical_descriptor(context, builder, Some((view, no_owner)), frame, storage)
}

fn managed_frame_storage_type<'ctx>(context: &'ctx Context, cells: &[PreparedCaptureCell]) -> StructType<'ctx> {
    let pointer = BasicTypeEnum::from(context.ptr_type(AddressSpace::default()));
    context.struct_type(&vec![pointer; 1 + 2 * cells.len()], false)
}

fn frame_trace_callback<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    runtime: &closure_runtime::CaptureRuntime<'ctx>,
    view: StructType<'ctx>,
    pointer: inkwell::types::PointerType<'ctx>,
    first_edge: u32,
) -> Result<FunctionValue<'ctx>, String> {
    let symbol = format!("__wosy_capture_frame_trace_{}", view.count_fields());
    let ty = context.void_type().fn_type(&[pointer.into()], false);
    if let Some(existing) = module.get_function(&symbol) {
        if existing.get_type() != ty || existing.get_linkage() != Linkage::Private {
            return Err("capture frame trace entry collides with a different definition".into());
        }
        return Ok(existing);
    }
    let callback = module.add_function(&symbol, ty, Some(Linkage::Private));
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(callback, "entry"));
    let payload = callback.get_first_param().expect("frame trace payload").into_pointer_value();
    for index in first_edge..view.count_fields() {
        let slot = builder.build_struct_gep(view, payload, index, "graph_edge_slot")
            .map_err(builder_error)?;
        let edge = builder.build_load(pointer, slot, "graph_edge").map_err(builder_error)?;
        builder.build_call(runtime.mark_edge, &[edge.into()], "").map_err(builder_error)?;
    }
    builder.build_return(None).map_err(builder_error)?;
    Ok(callback)
}

pub(super) struct LexicalEntries<'ctx, 'body> {
    owner: String,
    entries: BTreeMap<(u32, u32), LexicalEntry<'ctx, 'body>>,
}

struct LexicalEntry<'ctx, 'body> {
    occurrence: crate::scalar::control::AuthoredLexicalOccurrence<'body>,
    frame: LexicalFrameInput<'ctx, 'body>,
    descriptor_code: FunctionValue<'ctx>,
}

impl<'ctx, 'body> LexicalEntries<'ctx, 'body> {
    fn new(owner: &str) -> Self {
        Self { owner: owner.to_owned(), entries: BTreeMap::new() }
    }

    pub(super) fn track_storage(&self, storage: &mut StorageBindings<'ctx>) {
        storage.track_capture_declarations(
            self.entries.values().flat_map(|record|
                record.frame.cells.iter().map(|cell| cell.identity.declaration_span)),
        );
    }

    fn declare(
        &mut self,
        context: &'ctx Context,
        llvm: &Module<'ctx>,
        source: &wosy_syntax::SourceIdentity,
        occurrence: crate::scalar::control::AuthoredLexicalOccurrence<'body>,
        cfg: &ScalarReferenceCfg,
        cells: std::borrow::Cow<'body, [PreparedCaptureCell]>,
        signature: &ScalarType,
        view_confined: bool,
        structs: &[&ScalarStruct],
        layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
        target: ScalarTargetLayout,
        projected: Option<&[(usize, crate::scalar::OwnerResultSlot)]>,
    ) -> Result<LexicalFrameInput<'ctx, 'body>, String> {
        let span = occurrence.span();
        let key = (span.start, span.end);
        if self.entries.contains_key(&key) {
            return Err("prepared lexical callable was reserved more than once".into());
        }
        let declaration = wosy_syntax::SourceSpan::new(source.clone(), span);
        let authorities = ownership::callable_return_owners(span, cfg);
        let ScalarType::Callable { outputs, .. } = signature else {
            return Err("lexical callable has no checked signature".into());
        };
        let inline = InlineResultShapes::new(structs).result_type(context, signature, layouts, target)?;
        if inline.is_some() && !authorities.dynamic.is_empty() {
            return Err("fixed copy callable result cannot have an ownership sidecar".into());
        }
        let ordinary = || authored_function_type(context, signature, target, layouts, inline, authorities.dynamic.len());
        let bare = match projected {
            Some(lanes) if inline.is_none() => authored_function_type_with_owner_slots(
                context, signature, target, layouts, None, lanes.iter().map(|lane| lane.1),
            )?,
            Some(_) => return Err("projected lexical provider cannot use a fixed inline result".into()),
            None => ordinary()?,
        };
        let entry = declare_lexical_entry(context, llvm, &self.owner, &declaration, bare)?;
        let checked = super::callable_value::checked_lanes(outputs);
        let ordinary_descriptor = || -> Result<FunctionValue<'ctx>, String> { Ok(if checked.is_empty() {
            entry
        } else {
            let normalized = authored_function_type(context, signature, target, layouts, inline, checked.len())?;
            let symbol = lexical_entry_name(&self.owner, &declaration);
            let descriptor_name = encoded_llvm_name("wosy_lexical_descriptor", [symbol.as_str()]);
            super::callable_value::owner_adapter(
                context, llvm, &descriptor_name, signature, normalized, bare, entry, Some(&authorities), true,
            )?
        }) };
        let descriptor_code = match projected {
            Some(lanes) => {
                let ScalarType::Callable { parameters, .. } = signature else { unreachable!() };
                super::callable_value::projected_descriptor_entry(
                    context, llvm, "", entry, bare, parameters.len(), lanes, true,
                )?
            }
            None => ordinary_descriptor()?,
        };
        let frame = LexicalFrameInput { entry, cells, view_confined };
        self.entries.insert(key, LexicalEntry { occurrence, frame: frame.clone(), descriptor_code });
        Ok(frame)
    }

    fn literal(
        &self,
        literal: &crate::scalar::ScalarCallableLiteral,
    ) -> Result<LexicalFrameInput<'ctx, 'body>, String> {
        use crate::scalar::control::AuthoredLexicalOccurrence as Kind;
        let span = literal.span;
        let record = self.entries.get(&(span.start, span.end))
            .ok_or_else(|| format!("no prepared LLVM lexical literal at {span:?}"))?;
        let Kind::Literal(_, checked_signature) = record.occurrence else {
            return Err("prepared lexical entry is not a callable literal".into());
        };
        self.at(Kind::Literal(literal, checked_signature))
    }

    fn at(
        &self,
        occurrence: crate::scalar::control::AuthoredLexicalOccurrence<'_>,
    ) -> Result<LexicalFrameInput<'ctx, 'body>, String> {
        use crate::scalar::control::AuthoredLexicalOccurrence as Kind;
        let span = occurrence.span();
        let record = self.entries.get(&(span.start, span.end))
            .ok_or_else(|| format!("no prepared LLVM lexical entry at {span:?}"))?;
        let matches = match (occurrence, record.occurrence) {
            (Kind::Declaration(authored), Kind::Declaration(prepared)) => std::ptr::eq(authored, prepared),
            (Kind::Literal(authored, authored_ty), Kind::Literal(prepared, prepared_ty)) =>
                std::ptr::eq(authored, prepared) && authored_ty == prepared_ty,
            _ => false,
        };
        if !matches {
            return Err("lexical entry did not originate from this authored construction".into());
        }
        Ok(LexicalFrameInput { entry: record.descriptor_code, ..record.frame.clone() })
    }
}

pub(super) struct CheckedLexicalBody<'ctx, 'body> {
    pub(super) projected_producer: Option<&'body owner_receipt::ProjectedProducerDefinition<'body>>,
    pub(super) runtime_branches: Option<&'body PreparedBodyView>,
    pub(super) occurrence: crate::scalar::control::AuthoredLexicalOccurrence<'body>,
    pub(super) nodes: CallableBodyCallNodes<'body>,
    pub(super) cfg: &'body ScalarReferenceCfg,
    pub(super) input: LexicalFrameInput<'ctx, 'body>,
    pub(super) entries: LexicalEntries<'ctx, 'body>,
}

#[derive(Default)]
pub(super) struct CapturePromotionIndex {
    cells: BTreeMap<ReferenceBindingId, ScalarType>,
}

impl CapturePromotionIndex {
    pub(super) fn merge(&mut self, other: &Self) -> Result<(), String> {
        for (identity, ty) in &other.cells {
            if let Some(previous) = self.cells.insert(identity.clone(), ty.clone()) {
                if &previous != ty {
                    return Err("initializer promotion identity changed type".into());
                }
            }
        }
        Ok(())
    }

    pub(super) fn is_empty(&self) -> bool {
        self.cells.is_empty()
    }

    pub(super) fn requires_managed_cell(&self, identity: &ReferenceBindingId) -> bool {
        self.cells.contains_key(identity)
    }

    fn record(&mut self, capture: &PreparedCaptureCell) -> Result<(), String> {
        if let Some(ty) = self.cells.get(&capture.identity) {
            if ty != &capture.ty {
                return Err("one promoted binding cannot have two storage types".into());
            }
        } else {
            self.cells.insert(capture.identity.clone(), capture.ty.clone());
        }
        Ok(())
    }

    pub(super) fn for_body(
        &self,
        source: &wosy_syntax::SourceIdentity,
        function: wosy_syntax::ByteSpan,
    ) -> Result<BTreeMap<(u32, u32), (ReferenceBindingId, ScalarType)>, String> {
        let mut declarations = BTreeMap::new();
        for (identity, ty) in &self.cells {
            if identity.source != *source || identity.function_span != function {
                continue;
            }
            let span = identity.declaration_span;
            if declarations.insert((span.start, span.end), (identity.clone(), ty.clone())).is_some() {
                return Err("two promoted declarations occupy one authored binding occurrence".into());
            }
        }
        Ok(declarations)
    }

}

pub(super) struct PreparedLexicalEmission<'ctx, 'body> {
    pub(super) entries: LexicalEntries<'ctx, 'body>,
    pub(super) bodies: Vec<CheckedLexicalBody<'ctx, 'body>>,
    pub(super) promotions: CapturePromotionIndex,
}

pub(super) struct LexicalReservation<'ctx, 'body, 'outer> {
    pub(super) context: &'ctx Context,
    pub(super) llvm: &'outer Module<'ctx>,
    pub(super) source: &'outer wosy_syntax::SourceIdentity,
    pub(super) generic_input: &'body GenericInitializerInput<'body>,
    pub(super) module: usize,
    pub(super) owner: LexicalReservationOwner,
    pub(super) structs: &'outer [&'outer ScalarStruct],
    pub(super) layouts: &'outer crate::scalar::layout::ScalarLayoutIndex<'outer>,
    pub(super) target: ScalarTargetLayout,
    pub(super) substitutions: Option<&'outer BTreeMap<String, ScalarType>>,
}

#[derive(Clone, Copy)]
pub(super) enum LexicalReservationOwner {
    Body { item: usize, arm: Option<usize> },
    Initializer,
}

type RuntimeLexicalBinding<'query, 'body> = (
    &'query dyn Fn(crate::scalar::control::AuthoredLexicalOccurrence<'body>) -> Option<crate::SemanticClosureSite>,
    &'query dyn Fn(&[crate::SemanticClosureSite]) -> Option<&'body PreparedBodyView>,
    &'query dyn Fn(&[crate::SemanticClosureSite]) -> Option<&'body owner_receipt::ProjectedProducerDefinition<'body>>,
);

impl<'ctx, 'body> LexicalReservation<'ctx, 'body, '_> {
    pub(super) fn reserve(
        &self,
        name: &str,
        occurrences: &[crate::scalar::control::AuthoredLexicalOccurrence<'body>],
    ) -> Result<PreparedLexicalEmission<'ctx, 'body>, String> {
        self.reserve_with_runtime(name, occurrences, None)
    }

    pub(super) fn reserve_with_runtime(
        &self, name: &str, occurrences: &[crate::scalar::control::AuthoredLexicalOccurrence<'body>],
        runtime: Option<RuntimeLexicalBinding<'_, 'body>>,
    ) -> Result<PreparedLexicalEmission<'ctx, 'body>, String> {
        let mut bodies = Vec::new();
        let mut promotions = CapturePromotionIndex::default();
        let entries = self.reserve_inner(name, occurrences, &mut Vec::new(), &mut bodies, &mut promotions,
            runtime, &mut Vec::new())?;
        Ok(PreparedLexicalEmission { entries, bodies, promotions })
    }

    fn reserve_inner(
        &self,
        name: &str,
        occurrences: &[crate::scalar::control::AuthoredLexicalOccurrence<'body>],
        path: &mut Vec<wosy_syntax::ByteSpan>,
        bodies: &mut Vec<CheckedLexicalBody<'ctx, 'body>>,
        promotions: &mut CapturePromotionIndex,
        runtime: Option<RuntimeLexicalBinding<'_, 'body>>,
        semantic_path: &mut Vec<crate::SemanticClosureSite>,
    ) -> Result<LexicalEntries<'ctx, 'body>, String> {
        let mut entries = LexicalEntries::new(name);
        for &occurrence in occurrences {
            path.push(occurrence.span());
            let (bound, cfg, view_confined) = match self.owner {
                LexicalReservationOwner::Body { item, arm } => self.generic_input.bind_lexical_for_emission(
                    self.module, item, arm, path, occurrence.body(),
                ),
                LexicalReservationOwner::Initializer => self.generic_input.bind_initializer_lexical_for_emission(
                    self.module, path, occurrence.body(),
                ),
            }?;
            // Reserve each LLVM entry from the checked, concrete shape of this
            // enclosing instantiation. The authored occurrence and capture IDs
            // still identify the same body and exact declaration slots.
            let (signature, cells) = match self.substitutions {
                Some(substitutions) => (
                    Cow::Owned(crate::scalar::substitute_type(occurrence.signature(), substitutions)),
                    Cow::Owned(bound.cells.iter().map(|cell| {
                        let mut cell = cell.clone();
                        cell.ty = crate::scalar::substitute_type(&cell.ty, substitutions);
                        cell
                    }).collect::<Vec<_>>()),
                ),
                None => (Cow::Borrowed(occurrence.signature()), Cow::Borrowed(bound.cells)),
            };
            if !view_confined {
                for cell in cells.iter() {
                    promotions.record(cell)?;
                }
            }
            let semantic_site = runtime.and_then(|(site, _, _)| site(occurrence));
            if let Some(site) = semantic_site { semantic_path.push(site); }
            let projected_producer = semantic_site.and_then(|_| runtime.and_then(|(_, _, provider)| provider(semantic_path)));
            let input = entries.declare(
                self.context, self.llvm, self.source, occurrence, cfg, cells, &signature, view_confined,
                self.structs, self.layouts, self.target, projected_producer.map(|plan| plan.lanes.as_slice()),
            )?;
            let child_name = input.entry.get_name().to_str().map_err(|error| error.to_string())?;
            let child_site = |child| bound.nodes.semantic_closure_site(child);
            let nested_runtime: Option<RuntimeLexicalBinding<'_, 'body>> = runtime.and_then(|(_, query, provider)|
                semantic_site.map(|_| (&child_site as &dyn Fn(_) -> _, query, provider)));
            let runtime_branches = nested_runtime.and_then(|(_, query, _)| query(semantic_path));
            let children = self.reserve_inner(child_name, bound.nodes.lexical_constructions(), path, bodies, promotions,
                nested_runtime, semantic_path)?;
            if semantic_site.is_some() { semantic_path.pop(); }
            bodies.push(CheckedLexicalBody {
                projected_producer,
                runtime_branches,
                occurrence,
                nodes: bound.nodes,
                cfg,
                input,
                entries: children,
            });
            path.pop();
        }
        Ok(entries)
    }
}

#[derive(Clone, Copy)]
enum AcknowledgedFramePlacement {
    Empty,
    // This option is generated only by a whole-use proof. Do not silently
    // choose stack placement simply because the captures resolve.
    Local,
}

fn emit_bound_construction<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    frame: &LexicalFrameInput<'ctx, '_>,
    placement: AcknowledgedFramePlacement,
    bindings: &StorageBindings<'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    let view = match placement {
        AcknowledgedFramePlacement::Empty => None,
        AcknowledgedFramePlacement::Local => Some((
            builder.build_alloca(frame_view_type(context, &frame.cells), "lexical_frame")
                .map_err(builder_error)?,
            context.ptr_type(AddressSpace::default()).const_null(),
        )),
    };
    construct_lexical_descriptor(context, builder, view, frame, bindings)
}

fn capture_constructed_value<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    frame: &LexicalFrameInput<'ctx, '_>,
    span: wosy_syntax::ByteSpan,
) -> Result<(EmitValue<'ctx>, Option<closure_runtime::CaptureNode<'ctx>>), String> {
    if frame.cells.is_empty() {
        return Ok((
            emit_bound_construction(context, state.builder, frame, AcknowledgedFramePlacement::Empty, &state.storage)?,
            None,
        ));
    }
    let Some(lifetime) = &state.capture_lifetimes else {
        if frame.view_confined {
            return Ok((
                emit_bound_construction(context, state.builder, frame, AcknowledgedFramePlacement::Local, &state.storage)?,
                None,
            ));
        }
        return Err(format!("managed closure at {span:?} is missing its prepared placement scope"));
    };
    if frame.view_confined {
        let descriptor = if frame.cells.iter().any(|cell| lifetime.plan.requires_managed_cell(&cell.identity)) {
            emit_confined_view_with_managed_cells(
                context, state.builder, frame, &state.storage, &lifetime.live, lifetime.plan,
            )?
        } else {
            emit_bound_construction(context, state.builder, frame, AcknowledgedFramePlacement::Local, &state.storage)?
        };
        return Ok((descriptor, None));
    }

    let (descriptor, node) = emit_owned_frame(
        context, state.module, state.builder, state.target_layout, frame, &state.storage, lifetime.live.nodes(),
    )?;
    Ok((descriptor, Some(node)))
}

pub(super) fn emit_literal<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    literal: &crate::scalar::ScalarCallableLiteral,
) -> Result<EmitValue<'ctx>, String> {
    let frame = state.lexical_entries.ok_or("missing lexical callable inventory")?.literal(literal)?;
    // An owned literal expression starts with one temporary root. It is
    // transferred or released by the same consumer as a callable result.
    capture_constructed_value(context, state, &frame, literal.span).map(|(value, _)| value)
}

pub(super) fn emit_declaration<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    declaration: &ScalarFunction,
) -> Result<EmitValue<'ctx>, String> {
    use crate::scalar::control::AuthoredLexicalOccurrence as Kind;
    let frame = state.lexical_entries.ok_or("missing lexical callable inventory")?.at(Kind::Declaration(declaration))?;
    let signature = match state.generic_substitutions {
        Some(substitutions) => Cow::Owned(crate::scalar::substitute_type(&declaration.signature, substitutions)),
        None => Cow::Borrowed(&declaration.signature),
    };
    let managed_binding = reserve_declared_capture(context, state, Some(declaration.name_span), &signature)?;
    let destination = match managed_binding {
        Some(node) => node.payload,
        None => entry_storage_alloca(context, state, &signature, &declaration.name)?,
    };
    // Recursive references can already identify the exact backing cell.
    state.storage.insert_with_token(
        declaration.name.clone(), (destination, signature.as_ref().clone()), Some(declaration.name_span),
    );
    let (value, temporary) = capture_constructed_value(context, state, &frame, declaration.span)?;
    store_value(context, state, destination, &signature, value)?;
    publish_declared_capture(context, state, managed_binding, &signature)?;
    if managed_binding.is_none() {
        register_capture_slot(context, state, destination, &signature)?;
    }
    if let Some(node) = temporary {
        let lifetime = state.capture_lifetimes.as_ref().ok_or("named closure lost its declaration scope")?;
        // Its binding is now either an external root or a typed managed edge.
        lifetime.runtime.release_storage(state.builder, node)?;
    }
    Ok(EmitValue::Unit)
}

#[cfg(test)]
mod tests {
    use super::*;
    use wosy_syntax::{ByteSpan, SourceIdentity};

    #[test]
    fn lexical_entry_reservation_preserves_exact_source_owner_and_hidden_parameter() {
        let context = Context::create();
        let module = context.create_module("lexical_entries");
        let source = SourceIdentity::new("project".into(), "package".into(), "frame.w".into(), "r1".into());
        let location = wosy_syntax::SourceSpan::new(source, ByteSpan::new(2, 25));
        let formal = context.i8_type();
        let shape = context.i32_type().fn_type(&[formal.into()], false);
        let entry = declare_lexical_entry(&context, &module, "factory_one", &location, shape).unwrap();
        assert_eq!(entry, declare_lexical_entry(&context, &module, "factory_one", &location, shape).unwrap());
        assert_ne!(entry, declare_lexical_entry(&context, &module, "factory_two", &location, shape).unwrap());
        let expected = [formal.into(), context.ptr_type(AddressSpace::default()).into()];
        assert_eq!(entry.get_type().get_param_types(), expected);
        let wrong_return = context.i64_type().fn_type(&[formal.into()], false);
        assert!(declare_lexical_entry(&context, &module, "factory_one", &location, wrong_return).is_err());
    }

    #[test]
    fn frame_view_stores_addresses_and_loads_one_shared_capture_cell() {
        let context = Context::create();
        let module = context.create_module("capture_frame_view");
        let builder = context.create_builder();
        let function = module.add_function("test_entry", context.i32_type().fn_type(&[], false), None);
        builder.position_at_end(context.append_basic_block(function, "entry"));
        let identity = ReferenceBindingId {
            source: SourceIdentity::new("project".into(), "package".into(), "frame.w".into(), "r1".into()),
            function_span: ByteSpan::new(2, 25),
            block_span: ByteSpan::new(5, 24),
            declaration_span: ByteSpan::new(8, 12),
            kind: ReferenceBindingKind::Declared,
        };
        let cell = PreparedCaptureCell::frame_fixture(identity.clone(), "counter".into(), ScalarType::I32);
        let cells = [cell];
        let frame = builder.build_alloca(frame_view_type(&context, &cells), "frame_view").unwrap();
        let backing = builder.build_alloca(context.i32_type(), "backing").unwrap();
        let mut outer = StorageBindings::default();
        let sibling = ByteSpan::new(13, 15);
        outer.track_capture_declarations([identity.declaration_span, sibling]);
        outer.insert_with_token("counter".into(), (backing, ScalarType::I32), Some(sibling));
        assert!(bind_lexical_frame_storage(&outer, &cells).is_err());
        outer.insert_with_token("counter".into(), (backing, ScalarType::I32), Some(identity.declaration_span));
        let declaring_storage = bind_lexical_frame_storage(&outer, &cells).unwrap();
        assert!(declaring_storage.require(&identity, "another", &ScalarType::I32).is_err());
        assert!(declaring_storage.require(&identity, "counter", &ScalarType::U32).is_err());
        install_frame_view(&context, &builder, frame, &cells, &declaring_storage,
            context.ptr_type(AddressSpace::default()).const_null()).unwrap();
        let mut child_storage = CapturedStorage::default();
        child_storage.enter_scope();
        load_frame_view(&context, &builder, frame, &cells, &mut child_storage).unwrap();
        let mut lexical = StorageBindings::default();
        bind_inherited_storage(&child_storage, &cells, &mut lexical).unwrap();
        let (address, ty) = lexical.checked_get("counter", identity.declaration_span).unwrap();
        assert_eq!(*ty, ScalarType::I32);
        builder.build_store(*address, context.i32_type().const_int(19, false)).unwrap();
        let observed = builder.build_load(context.i32_type(), backing, "observed").unwrap();
        builder.build_return(Some(&observed)).unwrap();
        child_storage.leave_scope().unwrap();
        assert!(child_storage.require(&identity, "counter", &ScalarType::I32).is_err());
        assert!(declaring_storage.require(&identity, "counter", &ScalarType::I32).is_ok());
        module.verify().unwrap();
        let ir = module.print_to_string().to_string();
        assert!(ir.contains("store ptr %backing"), "{ir}");
        assert!(ir.contains("store i32 19, ptr %captured_cell_address"), "{ir}");
        assert!(ir.contains("load i32, ptr %backing"), "{ir}");
    }
    #[test]
    fn call_adapter_passes_the_live_frame_through_the_hidden_argument() {
        let context = Context::create();
        let module = context.create_module("lexical_frame_consumer");
        let builder = context.create_builder();
        let source = SourceIdentity::new("p".into(), "pkg".into(), "frame.w".into(), "r1".into());
        let identity = ReferenceBindingId {
            source: source.clone(),
            function_span: ByteSpan::new(1, 90),
            block_span: ByteSpan::new(5, 89),
            declaration_span: ByteSpan::new(7, 14),
            kind: ReferenceBindingKind::Declared,
        };
        let child_span = wosy_syntax::SourceSpan::new(source, ByteSpan::new(20, 66));
        let cells = [PreparedCaptureCell::frame_fixture(identity.clone(), "shared".into(), ScalarType::I32)];
        let signature = context.i32_type().fn_type(&[], false);
        let child = declare_lexical_entry(&context, &module, "caller", &child_span, signature).unwrap();
        let frame = LexicalFrameInput { entry: child, cells: Cow::Borrowed(&cells), view_confined: true };

        let parent = module.add_function("caller", signature, None);
        builder.position_at_end(context.append_basic_block(parent, "entry"));
        let shared = builder.build_alloca(context.i32_type(), "shared_cell").unwrap();
        let storage = builder.build_alloca(frame_view_type(&context, &cells), "live_frame").unwrap();
        let mut parent_bindings = StorageBindings::default();
        parent_bindings.track_capture_declarations([identity.declaration_span]);
        parent_bindings.insert_with_token("shared".into(), (shared, ScalarType::I32), Some(identity.declaration_span));
        builder.build_store(shared, context.i32_type().const_int(5, false)).unwrap();
        let descriptor = take_basic(construct_lexical_descriptor(&context, &builder, Some((storage, context.ptr_type(AddressSpace::default()).const_null())), &frame, &parent_bindings).unwrap())
            .unwrap().into_struct_value();
        let descriptor_type = crate::llvm::memory::callable_descriptor_type(&context);
        let descriptor_slot = builder.build_alloca(descriptor_type, "descriptor").unwrap();
        builder.build_store(descriptor_slot, descriptor).unwrap();
        builder.build_store(shared, context.i32_type().const_int(79, false)).unwrap();
        let descriptor = builder.build_load(descriptor_type, descriptor_slot, "selected_descriptor").unwrap().into_struct_value();
        let code = builder.build_extract_value(descriptor, 0, "code").unwrap().into_pointer_value();
        let environment = builder.build_extract_value(descriptor, 1, "environment").unwrap().into_pointer_value();
        let call = builder.build_indirect_call(child.get_type(), code, &[environment.into()], "");
        let result = call.unwrap().try_as_basic_value().basic().unwrap();
        builder.build_return(Some(&result)).unwrap();

        builder.position_at_end(context.append_basic_block(child, "entry"));
        let mut child_bindings = StorageBindings::default();
        frame.install(&context, &builder, &mut child_bindings).unwrap();
        let &(address, _) = child_bindings.checked_get("shared", identity.declaration_span).unwrap();
        let value = builder.build_load(context.i32_type(), address, "dynamic_capture").unwrap();
        builder.build_return(Some(&value)).unwrap();
        module.verify().unwrap();
        let ir = module.print_to_string().to_string();
        assert!(ir.contains("store ptr %shared_cell"), "{ir}");
        assert!(ir.contains("call i32 %code(ptr %environment)"), "{ir}");
        assert!(ir.contains("load i32, ptr %captured_cell_address"), "{ir}");
        assert!(ir.find("store i32 79, ptr %shared_cell").unwrap() < ir.find("call i32 %code").unwrap(), "{ir}");
    }

    #[test]
    fn lexical_result_adapter_normalizes_owner_slot_and_retains_frame() {
        let context = Context::create();
        let module = context.create_module("lexical_checked_owner_lane");
        let builder = context.create_builder();
        let ptr = context.ptr_type(AddressSpace::default());
        let spot = ByteSpan::new(2, 3);
        let checked = ScalarType::CheckedReference {
            mutability: crate::scalar::ScalarReferenceMutability::Shared,
            inner: Box::new(ScalarType::I32),
        };
        let signature = ScalarType::Callable {
            outputs: crate::ScalarOutputSequence {
                outputs: vec![crate::ScalarOutput { ty: checked.clone(), span: spot }],
                span: spot,
            },
            parameters: vec![checked],
        };
        let actual_bare = ptr.fn_type(&[ptr.into()], false);
        let callable_bare = ptr.fn_type(&[ptr.into(), ptr.into()], false);
        let child = module.add_function("child_checked_body",
            super::super::callable_value::with_environment(&context, actual_bare),
            Some(Linkage::Private));
        builder.position_at_end(context.append_basic_block(child, "entry"));
        let source = child.get_first_param().unwrap();
        builder.build_return(Some(&source)).unwrap();
        let owners = ownership::CallableReturnOwners {
            regional_pairs: Vec::new(),
            regional_borrowed_returns: Vec::new(),
            dynamic: BTreeSet::new(),
            checked: BTreeMap::from([(0, ownership::CallableOutputOwner::Borrowed)]),
        };
        let adapter = super::super::callable_value::owner_adapter(
            &context, &module, "child_checked_value", &signature,
            callable_bare, actual_bare, child, Some(&owners), true,
        ).unwrap();
        assert_eq!(adapter.count_params(), 3);
        module.verify().unwrap();
        let text = module.print_to_string().to_string();
        assert!(text.contains("call ptr @child_checked_body(ptr %0, ptr %2)"), "{text}");
        assert!(text.contains("store i1 false, ptr %1"), "{text}");
    }


    #[test]
    fn vertex_promotion_uses_one_exact_declaring_invocation_not_a_name() {
        let source = SourceIdentity::new("p".into(), "pkg".into(), "frame.w".into(), "r1".into());
        let owner = ByteSpan::new(1, 80);
        let lookalike = ByteSpan::new(102, 150);
        let first = ReferenceBindingId {
            source: source.clone(),
            function_span: owner,
            block_span: ByteSpan::new(5, 70),
            declaration_span: ByteSpan::new(12, 16),
            kind: ReferenceBindingKind::Declared,
        };
        let mut other = first.clone();
        other.function_span = lookalike;
        let mut promotions = CapturePromotionIndex::default();
        let exact = PreparedCaptureCell::frame_fixture(first.clone(), "value".into(), ScalarType::I32);
        promotions.record(&exact).unwrap();
        promotions.record(&exact).unwrap();
        promotions.record(&PreparedCaptureCell::frame_fixture(other.clone(), "value".into(), ScalarType::I64)).unwrap();
        let cells = promotions.for_body(&source, owner).unwrap();
        assert_eq!(cells.values().cloned().collect::<Vec<_>>(), [(first, ScalarType::I32)]);
        let cells = promotions.for_body(&source, lookalike).unwrap();
        assert_eq!(cells.values().cloned().collect::<Vec<_>>(), [(other, ScalarType::I64)]);
    }


    #[test]
    fn managed_declaration_publishes_only_its_exact_slot_and_releases_at_scope_exit() {
        let context = Context::create();
        let module = context.create_module("promoted_declaration_cells");
        configure_pointer_layout(&module, ScalarTargetLayout::NATIVE64).unwrap();
        let builder = context.create_builder();
        let source = SourceIdentity::new("p".into(), "pkg".into(), "frame.w".into(), "r1".into());
        let location = ByteSpan::new(1, 88);
        let declaration = ByteSpan::new(12, 18);
        let identity = ReferenceBindingId {
            source: source.clone(),
            function_span: location,
            block_span: ByteSpan::new(3, 80),
            declaration_span: declaration,
            kind: ReferenceBindingKind::Declared,
        };
        let mut promotion = CapturePromotionIndex::default();
        let cell = PreparedCaptureCell::frame_fixture(identity.clone(), "value".into(), ScalarType::I32);
        promotion.record(&cell).unwrap();
        let signature = context.void_type().fn_type(&[], false);
        let entry = module.add_function("fixture", signature, None);
        builder.position_at_end(context.append_basic_block(entry, "entry"));
        let layout = ScalarTargetLayouts::new(ScalarTargetLayout::NATIVE64);
        let layouts = crate::scalar::layout::ScalarLayoutIndex::program(&layout);
        let mut lifetime = closure_lifetimes::CaptureLifetimes::new(
            &context, &module, &promotion, &source, location, "fixture",
        ).unwrap();
        lifetime.enter_scope();
        assert!(lifetime.if_promoted(
            &context, &builder, &module, ByteSpan::new(19, 26), &ScalarType::I32,
            &layouts, ScalarTargetLayout::NATIVE64,
        ).unwrap().is_none());
        let node = lifetime.if_promoted(
            &context, &builder, &module, declaration, &ScalarType::I32,
            &layouts, ScalarTargetLayout::NATIVE64,
        ).unwrap().unwrap();
        builder.build_store(node.payload, context.i32_type().const_int(55, false)).unwrap();
        lifetime.publish_declared(&context, &builder, node, None, None).unwrap();
        assert_eq!(lifetime.live.nodes()[&identity].payload, node.payload);
        lifetime.leave_scope(&context, &builder).unwrap();
        assert!(lifetime.live.nodes().is_empty());
        builder.build_return(None).unwrap();
        module.verify().unwrap();
        let text = module.print_to_string().to_string();
        let fixture = text.split("define void @fixture()").nth(1).unwrap().split("
}").next().unwrap();
        let store = fixture.find("store i32 55").unwrap();
        let initialize = fixture.find("call void @__wosy_capture_initialize(").unwrap();
        let release = fixture.find("call void @__wosy_capture_release(").unwrap();
        assert!(store < initialize && initialize < release, "{fixture}");
    }

}
