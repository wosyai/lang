//! Internal, target-layout-aware representation of an erased array value.
//! This descriptor moves independently of the allocation its data pointer owns.
use super::*;

pub(super) fn descriptor_type(context: &Context) -> StructType<'_> {
    context.struct_type(
        &[context.ptr_type(AddressSpace::default()).into(), context.i64_type().into()],
        false,
    )
}

pub(super) fn descriptor<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    data: PointerValue<'ctx>,
    extent: inkwell::values::IntValue<'ctx>,
) -> Result<StructValue<'ctx>, String> {
    let value = builder
        .build_insert_value(descriptor_type(context).const_zero(), data, 0, "array_data")
        .map_err(builder_error)?
        .into_struct_value();
    builder.build_insert_value(value, extent, 1, "array_extent")
        .map_err(builder_error)
        .map(|value| value.into_struct_value())
}

pub(super) fn data<'ctx>(
    builder: &Builder<'ctx>,
    descriptor: BasicValueEnum<'ctx>,
) -> Result<PointerValue<'ctx>, String> {
    data_named(builder, descriptor, "array_data")
}

pub(super) fn data_named<'ctx>(
    builder: &Builder<'ctx>,
    descriptor: BasicValueEnum<'ctx>,
    name: &str,
) -> Result<PointerValue<'ctx>, String> {
    let BasicValueEnum::StructValue(descriptor) = descriptor else {
        return Err("runtime array value has no descriptor".to_owned());
    };
    builder.build_extract_value(descriptor, 0, name)
        .map_err(builder_error)
        .map(BasicValueEnum::into_pointer_value)
}

pub(super) fn extent<'ctx>(
    builder: &Builder<'ctx>,
    descriptor: BasicValueEnum<'ctx>,
) -> Result<inkwell::values::IntValue<'ctx>, String> {
    let BasicValueEnum::StructValue(descriptor) = descriptor else {
        return Err("runtime array value has no descriptor".to_owned());
    };
    builder.build_extract_value(descriptor, 1, "array_extent")
        .map_err(builder_error)
        .map(BasicValueEnum::into_int_value)
}

pub(super) fn has_inline_owner(state: &EmitState<'_, '_>, ty: &ScalarType) -> Result<bool, String> {
    Ok(match ty {
        ScalarType::RuntimeArray { .. } => true,
        ScalarType::Array { element, length, .. } => *length > 0 && has_inline_owner(state, element)?,
        ScalarType::Struct(id) => {
            let mut contains = false;
            for field in &structure(state.structs, id.clone())?.fields {
                if has_inline_owner(state, &field.ty)? {
                    contains = true;
                    break;
                }
            }
            contains
        }
        _ => false,
    })
}

// Visit lexical owning descriptors, not descriptor storage behind references.
// Use the target's byte layout rather than relying on Rust's host layout.
pub(super) fn clear_inline_owners<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    ptr: PointerValue<'ctx>,
    ty: &ScalarType,
) -> Result<(), String> {
    let mut clear = |state: &mut EmitState<'ctx, 'module>, slot, _ty: &ScalarType| {
        state.builder.build_store(slot, descriptor_type(context).const_zero())
            .map_err(builder_error)?;
        Ok(())
    };
    visit_inline_owners(context, state, ptr, ty, &mut clear)
}

fn visit_inline_owners<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    ptr: PointerValue<'ctx>,
    ty: &ScalarType,
    visit: &mut impl FnMut(&mut EmitState<'ctx, 'module>, PointerValue<'ctx>, &ScalarType) -> Result<(), String>,
) -> Result<(), String> {
    if !has_inline_owner(state, ty)? {
        return Ok(());
    }
    match ty {
        ScalarType::RuntimeArray { .. } => visit(state, ptr, ty),
        ScalarType::Struct(id) => {
            let fields = structure(state.structs, id.clone())?.fields.clone();
            for field in &fields {
                let slot = memory::resolved_field_pointer(context, state, ptr, &field.id)?;
                visit_inline_owners(context, state, slot, &field.ty, visit)?;
            }
            Ok(())
        }
        ScalarType::Array { element, length, .. } => {
            let extent = context.i64_type().const_int(*length, false);
            for_elements(context, state, ptr, extent, element, |state, slot| {
                visit_inline_owners(context, state, slot, element, visit)
            })
        }
        _ => Err("missing inline runtime-array ownership layout".to_owned()),
    }
}

fn for_elements<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    base: PointerValue<'ctx>,
    extent: inkwell::values::IntValue<'ctx>,
    element: &ScalarType,
    mut visit: impl FnMut(&mut EmitState<'ctx, 'module>, PointerValue<'ctx>) -> Result<(), String>,
) -> Result<(), String> {
    let previous = state.builder.get_insert_block().ok_or("array element traversal without block")?;
    let function = previous.get_parent().ok_or("array element traversal without function")?;
    let test = context.append_basic_block(function, "array.owner.test");
    let body = context.append_basic_block(function, "array.owner.element");
    let end = context.append_basic_block(function, "array.owner.end");
    state.builder.build_unconditional_branch(test).map_err(builder_error)?;
    state.builder.position_at_end(test);
    let index = state.builder.build_phi(context.i64_type(), "array.owner.index").map_err(builder_error)?;
    index.add_incoming(&[(&context.i64_type().const_zero(), previous)]);
    let current = index.as_basic_value().into_int_value();
    let live = state.builder.build_int_compare(IntPredicate::ULT, current, extent, "array.owner.has_element").map_err(builder_error)?;
    state.builder.build_conditional_branch(live, body, end).map_err(builder_error)?;
    state.builder.position_at_end(body);
    let storage = storage_type(context, element, state.layouts, state.target_layout)?;
    // Current is strictly below the instance's extent on entry to this block.
    let slot = unsafe {
        state.builder.build_in_bounds_gep(storage, base, &[current], "array.owner.place")
    }.map_err(builder_error)?;
    visit(state, slot)?;
    let next = state.builder.build_int_add(current, context.i64_type().const_int(1, false), "array.owner.next").map_err(builder_error)?;
    let backedge = state.builder.get_insert_block().ok_or("array owner body has no backedge")?;
    state.builder.build_unconditional_branch(test).map_err(builder_error)?;
    index.add_incoming(&[(&next, backedge)]);
    state.builder.position_at_end(end);
    Ok(())
}
