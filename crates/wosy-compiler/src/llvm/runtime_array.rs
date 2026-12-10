//! Internal, target-layout-aware representation of an erased array value.
//! This descriptor moves independently of the allocation its data pointer owns.
use super::*;

pub(super) fn descriptor_type(context: &Context) -> StructType<'_> {
    let pointer = context.ptr_type(AddressSpace::default());
    context.struct_type(
        &[pointer.into(), context.i64_type().into(), pointer.into(), pointer.into(), pointer.into()],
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

/// Selected release policy is stored beside the backing and extent. It moves
/// with the descriptor, retaining the exact closure selected at allocation.
#[derive(Clone, Copy)]
pub(super) struct AllocatorRelease<'ctx> {
    pub(super) code: PointerValue<'ctx>,
    pub(super) environment: PointerValue<'ctx>,
    pub(super) drop_view: PointerValue<'ctx>,
}

pub(super) fn with_release<'ctx>(
    builder: &Builder<'ctx>,
    descriptor: StructValue<'ctx>,
    release: AllocatorRelease<'ctx>,
) -> Result<StructValue<'ctx>, String> {
    [(2, release.code), (3, release.environment), (4, release.drop_view)]
        .into_iter().try_fold(descriptor, |value, (field, pointer)| {
            builder.build_insert_value(value, pointer, field, "array_owner")
                .map_err(builder_error).map(|result| result.into_struct_value())
        })
}

/// Move one complete descriptor only after its precise installed owner has
/// been selected. Extent and captured callback survive; the old inline
/// descriptor is cleared before the enclosing object can be destroyed.
#[cfg(test)]
pub(super) fn take_installed_descriptor<'ctx>(
    context: &'ctx Context, builder: &Builder<'ctx>, source: PointerValue<'ctx>,
) -> Result<StructValue<'ctx>, String> {
    let ty = descriptor_type(context);
    let receipt = builder.build_load(ty, source, "exported_field_descriptor")
        .map_err(builder_error)?.into_struct_value();
    builder.build_store(source, ty.const_zero()).map_err(builder_error)?;
    Ok(receipt)
}

pub(super) fn release_backing<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    backing: PointerValue<'ctx>,
    receipt: Option<StructValue<'ctx>>,
) -> Result<(), String> {
    declare_core_runtime(context, state.module);
    let standard = state.module.get_function(CORE_FREE_SYMBOL)
        .ok_or("missing standard allocation release operation")?;
    let Some(receipt) = receipt else {
        state.builder.build_call(standard, &[backing.into()], "array_standard_free")
            .map_err(builder_error)?;
        return Ok(());
    };
    let code = state.builder.build_extract_value(receipt, 2, "array_release_code")
        .map_err(builder_error)?.into_pointer_value();
    let current = state.builder.get_insert_block().and_then(|block| block.get_parent())
        .ok_or("array release outside function")?;
    let standard_block = context.append_basic_block(current, "array.release.standard");
    let instance_block = context.append_basic_block(current, "array.release.instance");
    let resume = context.append_basic_block(current, "array.release.done");
    let drop_view = state.builder.build_extract_value(receipt, 4, "array_drop_view")
        .map_err(builder_error)?.into_pointer_value();
    let custom = state.builder.build_is_not_null(drop_view, "array_owns_instance")
        .map_err(builder_error)?;
    state.builder.build_conditional_branch(custom, instance_block, standard_block)
        .map_err(builder_error)?;
    state.builder.position_at_end(standard_block);
    state.builder.build_call(standard, &[backing.into()], "array_standard_free")
        .map_err(builder_error)?;
    state.builder.build_unconditional_branch(resume).map_err(builder_error)?;
    state.builder.position_at_end(instance_block);
    let environment = state.builder.build_extract_value(receipt, 3, "array_release_env")
        .map_err(builder_error)?.into_pointer_value();
    call_captured_release(context, state, backing, AllocatorRelease { code, environment, drop_view })?;
    state.builder.build_unconditional_branch(resume).map_err(builder_error)?;
    state.builder.position_at_end(resume);
    Ok(())
}

#[cfg(test)]
pub(super) fn read_descriptor_release<'ctx>(
    builder: &Builder<'ctx>, receipt: StructValue<'ctx>,
) -> Result<AllocatorRelease<'ctx>, String> {
    let field = |index, name| builder.build_extract_value(receipt, index, name)
        .map_err(builder_error).map(BasicValueEnum::into_pointer_value);
    Ok(AllocatorRelease { code: field(2, "array_release_code")?,
        environment: field(3, "array_release_env")?, drop_view: field(4, "array_drop_view")? })
}

fn invoke_individual_release<'ctx>(
    context: &'ctx Context, builder: &Builder<'ctx>, backing: PointerValue<'ctx>,
    release: AllocatorRelease<'ctx>,
) -> Result<(), String> {
    let pointer = context.ptr_type(AddressSpace::default());
    let signature = context.void_type().fn_type(&[pointer.into(), pointer.into()], false);
    builder.build_indirect_call(signature, release.code, &[backing.into(), release.environment.into()], "")
        .map_err(builder_error)?;
    Ok(())
}

fn invoke_release_view<'ctx>(
    context: &'ctx Context, builder: &Builder<'ctx>, release: AllocatorRelease<'ctx>,
) -> Result<(), String> {
    let pointer = context.ptr_type(AddressSpace::default());
    let drop = context.void_type().fn_type(&[pointer.into()], false);
    builder.build_indirect_call(drop, release.drop_view, &[release.environment.into()], "")
        .map_err(builder_error)?;
    Ok(())
}

/// The exact field plan required one individual allocator callback and
/// excluded region-owned backing. Its teardown needs no presence or
/// callback-type check once the transport was proved live.
#[cfg(test)]
pub(super) fn call_proven_individual_release<'ctx>(
    context: &'ctx Context, builder: &Builder<'ctx>, backing: PointerValue<'ctx>,
    release: AllocatorRelease<'ctx>,
) -> Result<(), String> {
    invoke_individual_release(context, builder, backing, release)?;
    invoke_release_view(context, builder, release)
}

/// Execute the deallocation operation captured when physical storage was
/// materialized. Neither the source allocator binding nor an array layout is
/// needed at release; callers have already proved ownership and liveness.
pub(super) fn call_captured_release<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    backing: PointerValue<'ctx>,
    release: AllocatorRelease<'ctx>,
) -> Result<(), String> {
    let function = state.builder.get_insert_block().and_then(|block| block.get_parent())
        .ok_or("captured release outside a function")?;
    let retire_backing = context.append_basic_block(function, "storage_release_backing");
    let retire_view = context.append_basic_block(function, "storage_release_view");
    let individual = state.builder.build_is_not_null(release.code, "owns_individual_release")
        .map_err(builder_error)?;
    state.builder.build_conditional_branch(individual, retire_backing, retire_view).map_err(builder_error)?;
    state.builder.position_at_end(retire_backing);
    invoke_individual_release(context, state.builder, backing, release)?;
    state.builder.build_unconditional_branch(retire_view).map_err(builder_error)?;
    state.builder.position_at_end(retire_view);
    invoke_release_view(context, state.builder, release)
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
        ScalarType::Enum(id) => {
            let layout = state.layouts.enumeration(id).ok_or("missing enum ownership layout")?;
            let mut contains = false;
            for field in layout.variant_types.iter().flatten() {
                if has_inline_owner(state, field)? { contains = true; break; }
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
    visit_inline_owners(context, state, ptr, ty, &[], &mut clear)
}

fn visit_inline_owners<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    ptr: PointerValue<'ctx>,
    ty: &ScalarType,
    detached: &[&[crate::scalar::ScalarStructFieldId]],
    visit: &mut impl FnMut(&mut EmitState<'ctx, 'module>, PointerValue<'ctx>, &ScalarType) -> Result<(), String>,
) -> Result<(), String> {
    if detached.iter().any(|tail| tail.is_empty()) {
        return if detached.len() == 1 && matches!(ty, ScalarType::RuntimeArray { .. }) { Ok(()) }
            else { Err("detach path does not identify one runtime array owner".into()) };
    }
    if !detached.is_empty() && !matches!(ty, ScalarType::Struct(_)) {
        return Err("detach path crossed a non-inline field container".into());
    }
    if !has_inline_owner(state, ty)? {
        return if detached.is_empty() { Ok(()) }
            else { Err("the actual container has no owner at the prepared detach path".into()) };
    }
    match ty {
        ScalarType::RuntimeArray { .. } => visit(state, ptr, ty),
        ScalarType::Struct(id) => {
            let fields = structure(state.structs, id.clone())?.fields.clone();
            let mut matched = 0;
            for field in &fields {
                let tails = detached.iter().filter_map(|path| {
                    let (first, tail) = path.split_first()?;
                    (first == &field.id).then_some(tail)
                }).collect::<Vec<_>>();
                matched += tails.len();
                if matches!(tails.as_slice(), [tail] if tail.is_empty()) {
                    if !matches!(field.ty, ScalarType::RuntimeArray { .. }) {
                        return Err("detached field does not have a runtime array descriptor".into());
                    }
                    continue;
                }
                let slot = memory::resolved_field_pointer(context, state, ptr, &field.id)?;
                visit_inline_owners(context, state, slot, &field.ty, &tails, visit)?;
            }
            if matched != detached.len() { return Err("detached descriptor path does not appear in the actual container".into()); }
            Ok(())
        }
        ScalarType::Enum(id) => {
            let shape = state.layouts.enumeration(id).ok_or("missing enum ownership layout")?.clone();
            let entry = state.builder.get_insert_block().ok_or("enum ownership outside a block")?;
            let function = entry.get_parent().ok_or("enum ownership outside a function")?;
            let merge = context.append_basic_block(function, "enum.owner.end");
            let tag = state.builder.build_load(context.i32_type(), ptr, "enum.owner.tag")
                .map_err(builder_error)?.into_int_value();
            let cases: Vec<_> = shape.variant_types.iter().enumerate().map(|(index, _)| {
                let label = context.i32_type().const_int(index as u64, false);
                (label, context.append_basic_block(function, "enum.owner.variant"))
            }).collect();
            let invalid = context.append_basic_block(function, "enum.owner.invalid");
            state.builder.build_switch(tag, invalid, &cases).map_err(builder_error)?;
            state.builder.position_at_end(invalid);
            state.builder.build_unreachable().map_err(builder_error)?;
            for ((_, block), (types, offsets)) in cases.into_iter().zip(shape.variant_types.iter().zip(&shape.variant_fields)) {
                state.builder.position_at_end(block);
                for (field, offset) in types.iter().zip(offsets) {
                    let slot = memory::byte_layout_field_pointer(context, state, ptr, *offset, "enum.owner.field")?;
                    visit_inline_owners(context, state, slot, field, &[], visit)?;
                }
                state.builder.build_unconditional_branch(merge).map_err(builder_error)?;
            }
            state.builder.position_at_end(merge);
            Ok(())
        }
        ScalarType::Array { element, length, .. } => {
            let extent = context.i64_type().const_int(*length, false);
            for_elements(context, state, ptr, extent, element, |state, slot| {
                visit_inline_owners(context, state, slot, element, &[], visit)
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

pub(super) fn drop_inline_owners<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    ptr: PointerValue<'ctx>,
    ty: &ScalarType,
) -> Result<(), String> {
    drop_inline_owners_excluding(context, state, ptr, ty, &[])
}

pub(super) fn drop_inline_owners_excluding<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>, ptr: PointerValue<'ctx>,
    ty: &ScalarType, detached: &[&[crate::scalar::ScalarStructFieldId]],
) -> Result<(), String> {
    visit_inline_owners(context, state, ptr, ty, detached, &mut |state, slot, ty| {
        let drop = runtime_array_drop_function(context, state, ty)?;
        state.builder.build_call(drop, &[slot.into()], "drop_runtime_array")
            .map_err(builder_error)?;
        Ok(())
    })
}

pub(super) fn drop_live_elements<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>, base: PointerValue<'ctx>,
    length: impl FnOnce(&Builder<'ctx>) -> Result<inkwell::values::IntValue<'ctx>, String>,
    element: &ScalarType,
) -> Result<(), String> {
    if has_inline_owner(state, element)? {
        let count = length(state.builder)?;
        for_elements(context, state, base, count, element, |state, address|
            drop_inline_owners(context, state, address, element))?;
    }
    Ok(())
}

// A nominal structure may contain T[] of its own type. Declare drop glue
// before rendering the body so a recursively contained array calls that glue
// rather than recursively emitting an unbounded amount of compiler IR.
fn runtime_array_drop_function<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    ty: &ScalarType,
) -> Result<FunctionValue<'ctx>, String> {
    fn key(ty: &ScalarType, out: &mut String) {
        match ty {
            ScalarType::RuntimeArray { element, .. } => {
                out.push('d');
                key(element, out);
            }
            ScalarType::Array { element, length, .. } => {
                out.push_str(&format!("n{length}_"));
                key(element, out);
            }
            ty => {
                for byte in format!("{ty:?}").bytes() {
                    use std::fmt::Write;
                    write!(out, "{byte:02x}").expect("write into String");
                }
            }
        }
    }
    let ScalarType::RuntimeArray { element, .. } = ty else {
        return Err("runtime array drop requires descriptor type".into());
    };
    let mut symbol = "__wosy_internal_array_drop_".to_owned();
    key(ty, &mut symbol);
    if let Some(drop) = state.module.get_function(&symbol) {
        return Ok(drop);
    }
    let pointer = context.ptr_type(AddressSpace::default());
    let drop = state.module.add_function(&symbol, context.void_type().fn_type(&[pointer.into()], false), Some(inkwell::module::Linkage::Internal));
    let previous = state.builder.get_insert_block().ok_or("drop glue requested without insertion block")?;
    let entry = context.append_basic_block(drop, "entry");
    let live = context.append_basic_block(drop, "live");
    let end = context.append_basic_block(drop, "end");
    state.builder.position_at_end(entry);
    let slot = drop.get_first_param().ok_or("drop glue missing descriptor slot")?.into_pointer_value();
    let receipt = state.builder.build_load(descriptor_type(context), slot, "array.owner.receipt").map_err(builder_error)?;
    let data = data(state.builder, receipt)?;
    let occupied = state.builder.build_is_not_null(data, "array.owner.occupied").map_err(builder_error)?;
    state.builder.build_conditional_branch(occupied, live, end).map_err(builder_error)?;
    state.builder.position_at_end(live);
    drop_live_elements(context, state, data, |builder| extent(builder, receipt), element)?;
    release_backing(context, state, data, Some(receipt.into_struct_value()))?;
    state.builder.build_store(slot, descriptor_type(context).const_zero()).map_err(builder_error)?;
    state.builder.build_unconditional_branch(end).map_err(builder_error)?;
    state.builder.position_at_end(end);
    state.builder.build_return(None).map_err(builder_error)?;
    state.builder.position_at_end(previous);
    Ok(drop)
}
