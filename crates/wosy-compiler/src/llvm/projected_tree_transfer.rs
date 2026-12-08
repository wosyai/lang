//! Hidden, compile-time-described sidecar for a whole indexed owner move.
use super::*;
use inkwell::values::{BasicValue, IntValue, StructValue};

fn record_type(context: &Context, conditional: bool) -> inkwell::types::StructType<'_> {
    let fields = [context.ptr_type(AddressSpace::default()).into(), context.i64_type().into(), context.bool_type().into()];
    context.struct_type(&fields[..2 + usize::from(conditional)], false)
}

fn record_storage_type<'ctx>(
    context: &'ctx Context, target: ScalarTargetLayout, conditional: bool, count: usize,
) -> Result<inkwell::types::ArrayType<'ctx>, String> {
    let count = u64::try_from(count).map_err(|_| "indexed tree descriptor count is unrepresentable")?;
    // On both supported targets the i64 aligns to 8. The pointer plus
    // padding occupies the first 8 bytes; an optional presence bit adds
    // one byte and tail padding to the same alignment.
    let record_bytes = match target {
        ScalarTargetLayout::NATIVE64 | ScalarTargetLayout::WASM32 => if conditional { 24 } else { 16 },
        _ => return Err("unknown indexed tree descriptor target layout".into()),
    };
    let bytes = count.checked_mul(record_bytes).ok_or("indexed tree descriptor byte size overflows")?;
    if bytes > super::memory::signed_array_max_bytes(target.pointer_size)
        .ok_or("unknown indexed tree descriptor address width")?
    { return Err("indexed tree descriptor exceeds the target signed address range".into()); }
    super::memory::llvm_array_storage(record_type(context, conditional).into(), count, bytes)
}

fn slot<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, storage: PointerValue<'ctx>,
    record: inkwell::types::StructType<'ctx>, index: usize,
) -> Result<PointerValue<'ctx>, String> {
    let index = u64::try_from(index).map_err(|_| "indexed tree descriptor offset is not representable")?;
    unsafe {
        state.builder.build_in_bounds_gep(record, storage,
            &[context.i64_type().const_int(index, false)], "tree_receipt")
    }.map_err(builder_error)
}

pub(super) fn emit_return<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, storage: PointerValue<'ctx>,
    block: &ScalarBlock, result: &EmitValue<'ctx>, outputs: &crate::ScalarOutputSequence,
) -> Result<(), String> {
    let conditional = super::projected_owner::tree_output_has_conditional_children(state)
        .ok_or("indexed tree result has no exact sidecar shape")?;
    let pairs = super::projected_owner::move_indexed_tree_out(state, block, result, outputs, context)?;
    let Some(family) = super::projected_owner::inline_tree_output_abi(state) else {
        return write_tree_records(context, state, storage, conditional, pairs);
    };
    write_mapped_tree_records(context, state, storage, conditional, family, &pairs)
}

fn write_mapped_tree_records<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, storage: PointerValue<'ctx>,
    conditional: bool, projection: &crate::scalar::control::projected_tree::IndexedTreeAbiProjection,
    pairs: &[super::projected_owner::IndexedTreeRecord<'ctx>],
) -> Result<(), String> {
    if projection.slots.first() != Some(&Some(0)) || (conditional && !projection.conditional) {
        return Err("mapped indexed tree family changed its root or liveness ABI".into());
    }
    let mut seen = std::collections::BTreeSet::new();
    let records = projection.slots.iter().map(|actual| {
        let Some(actual) = *actual else {
            if !projection.conditional { return Err("mapped indexed tree omitted an unconditional child".into()); }
            return Ok((context.ptr_type(AddressSpace::default()).const_null(),
                context.i64_type().const_zero(), context.bool_type().const_zero()));
        };
        if !seen.insert(actual) { return Err("mapped indexed tree duplicated a physical receipt".into()); }
        let row = pairs.get(actual).ok_or("mapped indexed tree synthesized a physical receipt")?;
        Ok((row.pair.backing(), row.pair.extent(), row.live))
    });
    // Build rejects malformed mappings without publishing IR. Stream
    // records instead of staging a second host-side descriptor.
    write_tree_raw_records(context, state, storage, projection.conditional, records)?;
    if seen.len() != pairs.len() { return Err("mapped indexed tree discarded a physical receipt".into()); }
    Ok(())
}

fn write_tree_records<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, storage: PointerValue<'ctx>,
    conditional: bool, pairs: Vec<super::projected_owner::IndexedTreeRecord<'ctx>>,
) -> Result<(), String> {
    write_tree_raw_records(context, state, storage, conditional,
        pairs.into_iter().map(|row| Ok((row.pair.backing(), row.pair.extent(), row.live))))
}

fn write_tree_raw_records<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, storage: PointerValue<'ctx>,
    conditional: bool,
    pairs: impl IntoIterator<Item = Result<(PointerValue<'ctx>, IntValue<'ctx>, IntValue<'ctx>), String>>,
) -> Result<(), String> {
    let element = record_type(context, conditional);
    for (index, pair) in pairs.into_iter().enumerate() {
        let (backing, extent, live) = pair?;
        let record = state.builder.build_insert_value(element.get_undef(), backing, 0, "tree_backing")
            .map_err(builder_error)?.into_struct_value();
        let record = state.builder.build_insert_value(record, extent, 1, "tree_extent")
            .map_err(builder_error)?.into_struct_value();
        let record = if conditional {
            state.builder.build_insert_value(record, live, 2, "tree_live").map_err(builder_error)?.into_struct_value()
        } else { record };
        state.builder.build_store(slot(context, state, storage, element, index)?, record).map_err(builder_error)?;
    }
    Ok(())
}

pub(super) fn emit_forward<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression, arguments: &[ScalarExpression],
    project: Option<(&ScalarModule, &[&ScalarModule])>, sidecar: PointerValue<'ctx>, element: &ScalarType,
    remap: Option<&crate::scalar::control::projected_tree::IndexedTreeForwardAbi>,
) -> Result<PointerValue<'ctx>, String> {
    let symbol = state.direct_aggregate_symbol(expression, None)?;
    let callee = *state.functions.get(symbol).ok_or("missing indexed tree relay target")?;
    let Some(ScalarType::Callable { parameters, outputs }) = state.signatures.get(symbol) else {
        return Err("missing indexed tree relay target signature".into());
    };
    if arguments.len() != parameters.len() || callee.count_params() as usize != arguments.len() + 1
        || !state.dynamic_owner_outputs.get(symbol).is_some_and(|flags| flags.is_empty())
        || !matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
            ScalarType::RuntimeArray { element: actual, .. } if actual.as_ref() == element))
    { return Err("indexed tree relay changed its exact ownership ABI".into()); }
    let mut operands = Vec::with_capacity(arguments.len() + 1);
    for (argument, parameter) in arguments.iter().zip(parameters) {
        let value = match project {
            Some((module, modules)) => emit_project_typed_expression(context, state, argument, parameter, module, modules)?,
            None => emit_typed_expression(context, state, argument, parameter)?,
        };
        operands.push(BasicMetadataValueEnum::from(take_basic(value)?));
    }
    let upstream = if let Some(remap) = remap {
        let storage = record_storage_type(context, state.target_layout,
            remap.input_conditional, remap.input_width)?;
        entry_alloca(state, storage.into(), "tree_forwarded_receipts")?
    } else { sidecar };
    operands.push(upstream.into());
    let result = state.builder.build_call(callee, &operands, "tree_forwarded_root").map_err(builder_error)?
        .try_as_basic_value().basic().ok_or("indexed tree relay omitted its original root")?;
    let BasicValueEnum::PointerValue(backing) = result else { return Err("indexed tree relay changed root representation".into()); };
    if let Some(remap) = remap {
        let source_ty = record_type(context, remap.input_conditional);
        let records = remap.output.slots.iter().map(|source| {
            let Some(source) = *source else {
                return Ok((context.ptr_type(AddressSpace::default()).const_null(),
                    context.i64_type().const_zero(), context.bool_type().const_zero()));
            };
            let record = state.builder.build_load(
                source_ty, slot(context, state, upstream, source_ty, source)?, "tree_forwarded_record",
            ).map_err(builder_error)?.into_struct_value();
            let base = state.builder.build_extract_value(record, 0, "tree_forwarded_backing")
                .map_err(builder_error)?.into_pointer_value();
            let extent = state.builder.build_extract_value(record, 1, "tree_forwarded_extent")
                .map_err(builder_error)?.into_int_value();
            let live = if remap.input_conditional {
                state.builder.build_extract_value(record, 2, "tree_forwarded_live")
                    .map_err(builder_error)?.into_int_value()
            } else { context.bool_type().const_all_ones() };
            Ok((base, extent, live))
        });
        write_tree_raw_records(context, state, sidecar, remap.output.conditional, records)?;
    }
    Ok(backing)
}

pub(super) fn inline_tree_abi<'ctx>(
    context: &'ctx Context, target: ScalarTargetLayout, parameters: &[ScalarType],
) -> Result<FunctionType<'ctx>, String> {
    let mut inputs = parameters.iter().map(|ty| basic_type(context, ty, target).map(Into::into))
        .collect::<Result<Vec<BasicMetadataTypeEnum<'ctx>>, _>>()?;
    let pointer = context.ptr_type(AddressSpace::default());
    inputs.push(pointer.into());
    Ok(pointer.fn_type(&inputs, false))
}

pub(super) fn emit_call<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression, arguments: &[ScalarExpression],
    project: Option<(&ScalarModule, &[&ScalarModule])>, occurrence: usize,
) -> Result<EmitValue<'ctx>, String> {
    let input = super::projected_owner::expected_tree_input(state, occurrence)?;
    enum Target<'ctx> { Direct(FunctionValue<'ctx>), Inline(PointerValue<'ctx>) }
    let module_alias = if let (Some((module, _)), Some(nodes), ScalarExpression::Call { receiver: None, name, .. }) =
        (project, state.body_call_nodes, expression)
    {
        match nodes.target(expression)? {
            ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete: crate::scalar::ConcreteCallSelection::Declaration }
                if source == &module.source => {
                let alias = wosy_syntax::SourceSpan::new(source.clone(), *declaration_span);
                state.module_scalar_alias_targets(&alias).map(|targets| (name, targets))
            }
            _ => None,
        }
    } else { None };
    let (callee, parameters) = if let Some((name, targets)) = module_alias {
        let (storage, ScalarType::Callable { parameters, outputs }) =
            state.globals.get(name).ok_or("missing indexed tree module callable storage")?
        else { return Err("indexed tree module alias lost its checked signature".into()); };
        if !matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
            ScalarType::RuntimeArray { element, .. } if element.as_ref() == &input.shape.root_element))
        { return Err("indexed tree module alias changed its checked result".into()); }
        let abi = inline_tree_abi(context, state.target_layout, parameters)?;
        for declaration in targets {
            let symbol = state.module_array_constructor_symbol(declaration)?;
            if state.functions.get(symbol).is_none_or(|function| function.get_type() != abi)
                || !state.dynamic_owner_outputs.get(symbol).is_some_and(|flags| flags.is_empty())
            { return Err("indexed tree module target changed its closed ABI".into()); }
        }
        let pointer = state.builder.build_load(context.ptr_type(AddressSpace::default()),
            storage.as_pointer_value(), "module_tree_target").map_err(builder_error)?.into_pointer_value();
        let absent = state.builder.build_is_null(pointer, "module_tree_target_uninitialized").map_err(builder_error)?;
        super::emit_checked_place_guard(context, state, absent, "module_tree_call_panic", "module_tree_call_continue")?;
        (Target::Inline(pointer), parameters.clone())
    } else if let Some((pointer, parameters, outputs)) =
        super::local_callable::tree_target(context, state, expression)?
    {
        if !matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
            ScalarType::RuntimeArray { element, .. } if element.as_ref() == &input.shape.root_element))
        { return Err("inline indexed tree call changed its exact result".into()); }
        (Target::Inline(pointer), parameters)
    } else {
        let symbol = state.direct_aggregate_symbol(expression, None)?;
        let callee = *state.functions.get(symbol).ok_or("missing indexed tree result function")?;
        let Some(ScalarType::Callable { parameters, outputs }) = state.signatures.get(symbol) else {
            return Err("missing indexed tree result signature".into());
        };
        if callee.count_params() as usize != parameters.len() + 1
            || !state.dynamic_owner_outputs.get(symbol).is_some_and(|flags| flags.is_empty())
            || !matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
                ScalarType::RuntimeArray { element, .. } if element.as_ref() == &input.shape.root_element))
        { return Err("indexed tree result changed its closed ABI".into()); }
        (Target::Direct(callee), parameters.clone())
    };
    if arguments.len() != parameters.len() { return Err("indexed tree changed its argument count".into()); }
    let mut operands = Vec::with_capacity(arguments.len() + 1);
    for (argument, parameter) in arguments.iter().zip(&parameters) {
        let value = match project {
            Some((module, modules)) => emit_project_typed_expression(context, state, argument, parameter, module, modules)?,
            None => emit_typed_expression(context, state, argument, parameter)?,
        };
        operands.push(BasicMetadataValueEnum::from(take_basic(value)?));
    }
    let width = input.shape.nodes.len().checked_add(1).ok_or("indexed tree descriptor length overflow")?;
    let conditional = input.shape.has_conditional_children();
    let storage = entry_alloca(state, record_storage_type(context, state.target_layout, conditional, width)?.into(),
        "tree_result_receipts")?;
    operands.push(storage.into());
    match callee {
        Target::Direct(callee) => state.builder.build_call(callee, &operands, "tree_owner_result"),
        Target::Inline(pointer) => state.builder.build_indirect_call(
            inline_tree_abi(context, state.target_layout, &parameters)?, pointer, &operands, "inline_tree_owner_result"),
    }.map_err(builder_error)?;
    let result = read_tree_records(context, state, storage, &input.shape, None)?;
    let backing = result.first().ok_or("indexed result omitted its root record")?.pair.backing();
    super::projected_owner::stage_tree_input(state, occurrence, storage, result)?;
    Ok(EmitValue::Basic(backing.as_basic_value_enum()))
}

fn read_tree_records<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, storage: PointerValue<'ctx>,
    shape: &crate::scalar::control::projected_tree::IndexedTreeShape, formal_root: Option<PointerValue<'ctx>>,
) -> Result<Vec<super::projected_owner::IndexedTreeRecord<'ctx>>, String> {
    let conditional = shape.has_conditional_children();
    let record_ty = record_type(context, conditional);
    let mut result = Vec::with_capacity(shape.nodes.len() + 1);
    for (index, element) in std::iter::once(&shape.root_element)
        .chain(shape.nodes.iter().map(|node| &node.element)).enumerate() {
        let record: StructValue<'ctx> = state.builder.build_load(record_ty, slot(context, state, storage, record_ty, index)?,
            "tree_received_record").map_err(builder_error)?.into_struct_value();
        let backing = match formal_root.filter(|_| index == 0) {
            Some(pointer) => pointer,
            None => state.builder.build_extract_value(record, 0, "tree_received_backing")
                .map_err(builder_error)?.into_pointer_value(),
        };
        let extent = state.builder.build_extract_value(record, 1, "tree_received_extent")
            .map_err(builder_error)?.into_int_value();
        let live = if conditional {
            state.builder.build_extract_value(record, 2, "tree_received_live").map_err(builder_error)?.into_int_value()
        } else { context.bool_type().const_all_ones() };
        let pair = super::projected_owner::ProjectedArrayPair::from_closed_call(state, element, backing, extent)?;
        result.push(super::projected_owner::IndexedTreeRecord { pair, live });
    }
    Ok(result)
}

pub(super) fn bind_formal<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, formal: usize, name: &str, ty: &ScalarType,
    argument: BasicValueEnum<'ctx>, storage: PointerValue<'ctx>,
) -> Result<(), String> {
    let input = super::projected_owner::expected_tree_formal(state, formal)?;
    let BasicValueEnum::PointerValue(backing) = argument else { return Err("indexed tree input is not an owning array".into()); };
    // Every emitter for this private symbol proves the actual argument is
    // exactly the root paired with this same sidecar; no runtime comparison
    // or duplicate allocation is needed in the callee.
    let pairs = read_tree_records(context, state, storage, &input.shape, Some(backing))?;
    super::projected_owner::bind_tree_formal(context, state, formal, name, ty, backing, storage, input, pairs)
}

pub(super) fn repack_retired_children<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, original: PointerValue<'ctx>,
    lane: &crate::scalar::control::projected_tree::IndexedTreeHandoffLane,
    flags: &BTreeMap<usize, PointerValue<'ctx>>,
) -> Result<PointerValue<'ctx>, String> {
    let output = lane.forwarded_shape();
    let conditional = lane.cohort_projection.as_ref().map_or_else(|| output.has_conditional_children(), |plan| plan.conditional);
    if (!conditional && lane.cohort_projection.is_none()) || flags.len() != lane.retired.len() {
        return Err("no exact child retirement state for the indexed handoff".into());
    }
    let mut records = read_tree_records(context, state, original, &lane.input.shape, None)?;
    for (slot, node) in output.nodes.iter().enumerate() {
        let parent = node.parent.map(|parent| records[parent + 1].live);
        let present = &mut records[slot + 1].live;
        if let Some(flag) = flags.get(&slot) {
            *present = state.builder.build_load(context.bool_type(), *flag, "tree_handoff_retained_child")
                .map_err(builder_error)?.into_int_value();
        }
        if let Some(parent) = parent {
            if node.presence == crate::scalar::control::IndexedChildPresence::Conditional {
                *present = state.builder.build_and(*present, parent, "tree_handoff_live_path").map_err(builder_error)?;
            }
        }
    }
    let width = lane.cohort_projection.as_ref().map_or(records.len(), |plan| plan.slots.len());
    let storage = entry_alloca(state, record_storage_type(context, state.target_layout, conditional, width)?.into(),
        "tree_handoff_liveness")?;
    if let Some(projection) = &lane.cohort_projection {
        write_mapped_tree_records(context, state, storage, output.has_conditional_children(), projection, &records)?;
    } else {
        write_tree_records(context, state, storage, conditional, records)?;
    }
    Ok(storage)
}

pub(super) fn emit_handoff<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression, arguments: &[ScalarExpression],
    project: Option<(&ScalarModule, &[&ScalarModule])>,
    handoff: &crate::scalar::control::projected_tree::IndexedTreeHandoff,
) -> Result<EmitValue<'ctx>, String> {
    let nodes = state.body_call_nodes.ok_or("indexed tree handoff lost its typed call")?;
    let symbol = state.direct_aggregate_symbol(expression, None)?;
    let callee = *state.functions.get(symbol).ok_or("missing indexed tree handoff target")?;
    let Some(ScalarType::Callable { parameters, outputs }) = state.signatures.get(symbol) else {
        return Err("missing indexed tree handoff signature".into());
    };
    if arguments.len() != parameters.len() || callee.count_params() as usize != arguments.len() + handoff.lanes.len()
        || callee.get_linkage() != Linkage::Internal
        || !state.dynamic_owner_outputs.get(symbol).is_some_and(|flags| flags.is_empty())
    { return Err("indexed tree handoff changed its exact ABI".into()); }
    for (&index, lane) in &handoff.lanes {
        if !matches!(parameters.get(index), Some(ScalarType::RuntimeArray { element, .. })
            if element.as_ref() == &lane.input.shape.root_element)
            || arguments.get(index).and_then(|actual| nodes.lexical_expression_binding(actual)) != Some(&lane.owner)
        { return Err("indexed tree handoff changed its typed originating argument".into()); }
    }
    let mut operands = Vec::with_capacity(arguments.len() + handoff.lanes.len());
    for (argument, parameter) in arguments.iter().zip(parameters) {
        let value = match project {
            Some((module, modules)) => emit_project_typed_expression(context, state, argument, parameter, module, modules)?,
            None => emit_typed_expression(context, state, argument, parameter)?,
        };
        operands.push(BasicMetadataValueEnum::from(take_basic(value)?));
    }
    operands.extend(super::projected_owner::take_tree_handoff(context, state, handoff, &operands)?
        .into_iter().map(BasicMetadataValueEnum::from));
    let result = state.builder.build_call(callee, &operands, "tree_consumer").map_err(builder_error)?;
    super::expression::ordinary_call_result(result.try_as_basic_value(), outputs)
}

// The ordinary If emitter joins the real call pointers. Do not allow
// a conditional relay to advertise a different or fabricated root.
pub(super) fn exact_forwarded_roots<'ctx>(
    result: PointerValue<'ctx>,
    enrolled: impl Iterator<Item = PointerValue<'ctx>>,
) -> bool {
    let mut expected: std::collections::HashSet<_> = enrolled.collect();
    let mut pending = vec![result];
    let mut seen = std::collections::HashSet::new();
    while let Some(value) = pending.pop() {
        if !seen.insert(value) { return false; }
        if expected.remove(&value) { continue; }
        let Some(instruction) = value.as_instruction_value() else { return false; };
        let Ok(phi) = inkwell::values::PhiValue::try_from(instruction) else { return false; };
        if phi.count_incoming() != 2 { return false; }
        for index in 0..2 {
            let Some((BasicValueEnum::PointerValue(value), _)) = phi.get_incoming(index) else { return false; };
            pending.push(value);
        }
    }
    expected.is_empty()
}

#[cfg(test)]
mod layout_tests {
    use super::*;

    #[test]
    fn indexed_tree_sidecars_use_the_actual_target_domain_not_u32_count() {
        let Ok(wide) = usize::try_from(u64::from(u32::MAX) + 1) else { return; };
        let context = Context::create();
        let ty = record_storage_type(&context, ScalarTargetLayout::NATIVE64, false, wide).unwrap();
        assert!(ty.print_to_string().to_string().starts_with("[4294967296 x "));
        assert!(record_storage_type(&context, ScalarTargetLayout::WASM32, false, wide)
            .unwrap_err().contains("target signed address range"));
        let last = i32::MAX as usize / 24;
        assert!(record_storage_type(&context, ScalarTargetLayout::WASM32, true, last).is_ok());
        assert!(record_storage_type(&context, ScalarTargetLayout::WASM32, true, last + 1).is_err());
    }
}
