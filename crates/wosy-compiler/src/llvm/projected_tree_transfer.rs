//! Hidden, compile-time-described sidecar for a whole indexed owner move.
use super::*;
use inkwell::values::{BasicValue, StructValue};

fn record_type(context: &Context, conditional: bool) -> inkwell::types::StructType<'_> {
    let fields = [context.ptr_type(AddressSpace::default()).into(), context.i64_type().into(), context.bool_type().into()];
    context.struct_type(&fields[..2 + usize::from(conditional)], false)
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
    let element = record_type(context, conditional);
    let pairs = super::projected_owner::move_indexed_tree_out(state, block, result, outputs, context)?;
    for (index, super::projected_owner::IndexedTreeRecord { pair, live }) in pairs.into_iter().enumerate() {
        let record = state.builder.build_insert_value(element.get_undef(), pair.backing(), 0, "tree_backing")
            .map_err(builder_error)?.into_struct_value();
        let record = state.builder.build_insert_value(record, pair.extent(), 1, "tree_extent")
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
    operands.push(sidecar.into());
    let result = state.builder.build_call(callee, &operands, "tree_forwarded_root").map_err(builder_error)?
        .try_as_basic_value().basic().ok_or("indexed tree relay omitted its original root")?;
    let BasicValueEnum::PointerValue(backing) = result else { return Err("indexed tree relay changed root representation".into()); };
    Ok(backing)
}

pub(super) fn emit_call<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression, arguments: &[ScalarExpression],
    project: Option<(&ScalarModule, &[&ScalarModule])>, occurrence: usize,
) -> Result<EmitValue<'ctx>, String> {
    let input = super::projected_owner::expected_tree_input(state, occurrence)?;
    let symbol = state.direct_aggregate_symbol(expression, None)?;
    let callee = *state.functions.get(symbol).ok_or("missing indexed tree result function")?;
    let Some(ScalarType::Callable { parameters, outputs }) = state.signatures.get(symbol) else {
        return Err("missing indexed tree result signature".into());
    };
    if arguments.len() != parameters.len() || callee.count_params() as usize != arguments.len() + 1
        || !state.dynamic_owner_outputs.get(symbol).is_some_and(|flags| flags.is_empty())
        || !matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
            ScalarType::RuntimeArray { element, .. } if element.as_ref() == &input.shape.root_element))
    { return Err("indexed tree result changed its closed ABI".into()); }
    let mut operands = Vec::with_capacity(arguments.len() + 1);
    for (argument, parameter) in arguments.iter().zip(parameters) {
        let value = match project {
            Some((module, modules)) => emit_project_typed_expression(context, state, argument, parameter, module, modules)?,
            None => emit_typed_expression(context, state, argument, parameter)?,
        };
        operands.push(BasicMetadataValueEnum::from(take_basic(value)?));
    }
    let width = u32::try_from(input.shape.nodes.len().checked_add(1).ok_or("indexed tree descriptor length overflow")?)
        .map_err(|_| "indexed tree descriptor cannot be represented in this LLVM stack object")?;
    let conditional = input.shape.has_conditional_children();
    let record_ty = record_type(context, conditional);
    let storage = entry_alloca(state, record_ty.array_type(width).into(), "tree_result_receipts")?;
    operands.push(storage.into());
    state.builder.build_call(callee, &operands, "tree_owner_result").map_err(builder_error)?;
    let mut result = Vec::with_capacity(width as usize);
    for (index, element) in std::iter::once(&input.shape.root_element)
        .chain(input.shape.nodes.iter().map(|node| &node.element)).enumerate() {
        let record: StructValue<'ctx> = state.builder.build_load(record_ty, slot(context, state, storage, record_ty, index)?,
            "tree_received_record").map_err(builder_error)?.into_struct_value();
        let backing = state.builder.build_extract_value(record, 0, "tree_received_backing")
            .map_err(builder_error)?.into_pointer_value();
        let extent = state.builder.build_extract_value(record, 1, "tree_received_extent")
            .map_err(builder_error)?.into_int_value();
        let live = if conditional {
            state.builder.build_extract_value(record, 2, "tree_received_live").map_err(builder_error)?.into_int_value()
        } else { context.bool_type().const_all_ones() };
        let pair = super::projected_owner::ProjectedArrayPair::from_closed_call(state, element, backing, extent)?;
        result.push(super::projected_owner::IndexedTreeRecord { pair, live });
    }
    let backing = result.first().ok_or("indexed result omitted its root record")?.pair.backing();
    super::projected_owner::stage_tree_input(state, occurrence, result)?;
    Ok(EmitValue::Basic(backing.as_basic_value_enum()))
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
