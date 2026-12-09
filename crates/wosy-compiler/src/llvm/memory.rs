use inkwell::attributes::AttributeLoc;
use inkwell::types::{ArrayType, AsTypeRef};
use inkwell::values::BasicValue;

use super::expression::{
    emit_contextual_numeric, emit_expression, emit_project_expression, emit_project_typed_expression,
    emit_unary_value, ExpressionPath,
};
use super::*;
use crate::ScalarPlace;

pub(super) fn integer_width(ty: &ScalarType) -> Option<u32> {
    match ty {
        ScalarType::I8 | ScalarType::U8 => Some(8),
        ScalarType::I16 | ScalarType::U16 => Some(16),
        ScalarType::I32 | ScalarType::U32 => Some(32),
        ScalarType::I64 | ScalarType::U64 => Some(64),
        ScalarType::I128 | ScalarType::U128 => Some(128),
        _ => None,
    }
}

pub(super) fn integer_type<'ctx>(
    context: &'ctx Context,
    ty: &ScalarType,
) -> Result<inkwell::types::IntType<'ctx>, String> {
    let width = integer_width(ty).ok_or_else(|| "expected integer type".to_owned())?;
    context
        .custom_width_int_type(NonZeroU32::new(width).expect("integer width is nonzero"))
        .map_err(str::to_owned)
}

pub(super) fn integer_scalar_type(width: u32) -> Result<ScalarType, String> {
    match width {
        8 => Ok(ScalarType::U8),
        16 => Ok(ScalarType::U16),
        32 => Ok(ScalarType::U32),
        64 => Ok(ScalarType::U64),
        128 => Ok(ScalarType::U128),
        _ => Err(format!("unsupported LLVM integer width {width}")),
    }
}

pub(super) fn pointer_integer_type<'ctx>(
    context: &'ctx Context,
    target_layout: ScalarTargetLayout,
) -> inkwell::types::IntType<'ctx> {
    context
        .custom_width_int_type(
            NonZeroU32::new((target_layout.pointer_size * 8) as u32)
                .expect("pointer width is nonzero"),
        )
        .expect("supported pointer width")
}

/// First-class callable storage is a code pointer and a lexical environment.
pub(super) fn callable_descriptor_type(context: &Context) -> inkwell::types::StructType<'_> {
    let pointer = context.ptr_type(AddressSpace::default());
    context.struct_type(&[pointer.into(), pointer.into()], false)
}

pub(super) fn basic_type<'ctx>(
    context: &'ctx Context,
    ty: &ScalarType,
    _target_layout: ScalarTargetLayout,
) -> Result<BasicTypeEnum<'ctx>, String> {
    match ty {
        ScalarType::Bool => Ok(context.bool_type().into()),
        ty if integer_width(ty).is_some() => Ok(integer_type(context, ty)?.into()),
        ScalarType::Char => Ok(context.i32_type().into()),
        ScalarType::Enum(_) => Ok(context.i32_type().into()),
        ScalarType::F32 => Ok(context.f32_type().into()),
        ScalarType::F64 => Ok(context.f64_type().into()),
        ScalarType::ArtifactId | ScalarType::StorageRegion => Ok(context.ptr_type(AddressSpace::default()).into()),
        ScalarType::RawPointer(_) | ScalarType::CheckedReference { .. } => {
            Ok(context.ptr_type(AddressSpace::default()).into())
        }
        ScalarType::Callable { .. } => Ok(callable_descriptor_type(context).into()),
        ScalarType::RuntimeArray { .. } => Ok(super::runtime_array::descriptor_type(context).into()),
        ScalarType::Struct(_) | ScalarType::Array { .. } => {
            Ok(context.ptr_type(AddressSpace::default()).into())
        }
        ScalarType::Unit => Err("unit is only valid as a function result".into()),
        _ => Err(format!("type {ty:?} has no LLVM value representation")),
    }
}

pub(super) fn storage_type<'ctx>(
    context: &'ctx Context,
    ty: &ScalarType,
    layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
    target_layout: ScalarTargetLayout,
) -> Result<BasicTypeEnum<'ctx>, String> {
    storage_type_and_alignment(context, ty, layouts, target_layout).map(|(ty, _)| ty)
}

pub(super) fn llvm_array_storage<'ctx>(
    element: BasicTypeEnum<'ctx>, length: u64, byte_size: u64,
) -> Result<ArrayType<'ctx>, String> {
    // LLVM DataLayout represents type allocation size in bits as u64.
    byte_size.checked_mul(8).ok_or("aggregate bit size exceeds LLVM DataLayout range")?;
    // SAFETY: element is an existing sized storage type in this context.
    // LLVMArrayType2 creates an array in that same context, and the result
    // inherits the element type's lifetime.
    Ok(unsafe {
        ArrayType::new(inkwell::llvm_sys::core::LLVMArrayType2(element.as_type_ref(), length))
    })
}

pub(super) fn storage_type_and_alignment<'ctx>(
    context: &'ctx Context,
    ty: &ScalarType,
    layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
    target_layout: ScalarTargetLayout,
) -> Result<(BasicTypeEnum<'ctx>, Option<u64>), String> {
    storage_representation(context, ty, layouts, target_layout)
        .map(|(ty, alignment, _)| (ty, alignment))
}

fn storage_representation<'ctx>(
    context: &'ctx Context,
    ty: &ScalarType,
    layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
    target_layout: ScalarTargetLayout,
) -> Result<(BasicTypeEnum<'ctx>, Option<u64>, Option<u64>), String> {
    let native = target_layout == ScalarTargetLayout::NATIVE64;
    let (leaf, extents) = fixed_array_layers(ty);
    let (storage, alignment, bytes) = match leaf {
        ScalarType::Struct(id) => {
            let structure = layouts
                .aggregate(id)
                .ok_or_else(|| format!("unknown LLVM struct {}", id.index))?;
            let layout = structure
                .layout
                .as_ref()
                .ok_or_else(|| format!("LLVM struct {} has no valid layout", id.index))?;
            let byte = context.i8_type();
            let storage = if native {
                llvm_array_storage(byte.into(), layout.size, layout.size)?
            } else {
                let size = u32::try_from(layout.size).map_err(|_| "struct layout exceeds LLVM array size")?;
                byte.array_type(size)
            };
            (storage.into(), Some(layout.alignment), native.then_some(layout.size))
        }
        ScalarType::Enum(id) => {
            let layout = &layouts.enumeration(id)
                .ok_or_else(|| format!("LLVM enum {} has no valid layout", id.index))?.layout;
            if layout.size == 4 && layout.alignment == 4 {
                (context.i32_type().into(), None, native.then_some(4))
            } else {
                let byte = context.i8_type();
                let storage = if native {
                    llvm_array_storage(byte.into(), layout.size, layout.size)?
                } else {
                    byte.array_type(u32::try_from(layout.size)
                        .map_err(|_| "enum layout exceeds LLVM array size")?)
                };
                (storage.into(), Some(layout.alignment), native.then_some(layout.size))
            }
        }
        ScalarType::RuntimeArray { .. } => {
            let layout = crate::scalar::runtime_array_descriptor_layout(target_layout);
            (super::runtime_array::descriptor_type(context).into(), Some(layout.alignment), native.then_some(layout.size))
        }
        ScalarType::Callable { .. } => {
            let layout = crate::scalar::callable_descriptor_layout(target_layout);
            (callable_descriptor_type(context).into(), Some(layout.alignment), native.then_some(layout.size))
        }
        // Unit has a place but no bytes. It is never a first-class LLVM
        // value; a zero-byte slot only preserves the place for borrowing.
        ScalarType::Unit => (context.i8_type().array_type(0).into(), None, native.then_some(0)),
        _ => {
            let storage = basic_type(context, leaf, target_layout)?;
            let bytes = if !native {
                None
            } else {
                Some(allocation_leaf_layout(leaf, layouts, target_layout)?.0)
            };
            (storage, None, bytes)
        }
    };
    let (storage, bytes) = extents.into_iter().rev().try_fold(
        (storage, bytes), |(element, element_bytes), length| -> Result<_, String> {
            if let Some(element_bytes) = element_bytes {
                let bytes = element_bytes.checked_mul(length).ok_or("aggregate byte size overflows u64")?;
                let storage = llvm_array_storage(element, length, bytes)?;
                Ok((storage.into(), Some(bytes)))
            } else {
                let length = u32::try_from(length).map_err(|_| "fixed array length exceeds LLVM array size")?;
                Ok((element.array_type(length).into(), None))
            }
        },
    )?;
    Ok((storage, alignment, bytes))
}

fn fixed_array_layers(mut ty: &ScalarType) -> (&ScalarType, Vec<u64>) {
    let mut extents = Vec::new();
    while let ScalarType::Array { element, length, .. } = ty {
        extents.push(*length);
        ty = element;
    }
    (ty, extents)
}

pub(super) fn storage_alignment(alignment: Option<u64>) -> Result<Option<u32>, String> {
    match alignment {
        None | Some(1) => Ok(None),
        Some(alignment) => {
            let alignment = u32::try_from(alignment)
                .ok()
                .filter(|alignment| alignment.is_power_of_two())
                .ok_or_else(|| "LLVM aggregate storage alignment is not representable".to_owned())?;
            Ok(Some(alignment))
        }
    }
}

pub(super) fn allocation_layout(
    ty: &ScalarType,
    layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
    target_layout: ScalarTargetLayout,
) -> Result<(u64, u64), String> {
    let (leaf, extents) = fixed_array_layers(ty);
    let (size, alignment) = allocation_leaf_layout(leaf, layouts, target_layout)?;
    let size = extents.into_iter().rev().try_fold(size, |size, length| {
        size.checked_mul(length).ok_or_else(|| "runtime allocation size overflows u64".to_owned())
    })?;
    Ok((size, alignment))
}

fn allocation_leaf_layout(
    ty: &ScalarType,
    layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
    target_layout: ScalarTargetLayout,
) -> Result<(u64, u64), String> {
    match ty {
        ScalarType::Bool | ScalarType::I8 | ScalarType::U8 => Ok((1, 1)),
        ScalarType::I16 | ScalarType::U16 => Ok((2, 2)),
        ScalarType::I32 | ScalarType::U32 | ScalarType::Char | ScalarType::F32 => Ok((4, 4)),
        ScalarType::I64 | ScalarType::U64 | ScalarType::F64 => Ok((8, 8)),
        ScalarType::I128 | ScalarType::U128 => Ok((16, 16)),
        ScalarType::RawPointer(_)
        | ScalarType::CheckedReference { .. }
        | ScalarType::ArtifactId | ScalarType::StorageRegion => {
            Ok((target_layout.pointer_size, target_layout.pointer_alignment))
        }
        ScalarType::Enum(id) => layouts.enumeration(id)
            .map(|enumeration| (enumeration.layout.size, enumeration.layout.alignment))
            .ok_or_else(|| format!("runtime allocation has no layout for enum {}", id.index)),
        ScalarType::Struct(id) => layouts
            .aggregate(id)
            .and_then(|structure| structure.layout.as_ref())
            .map(|layout| (layout.size, layout.alignment))
            .ok_or_else(|| format!("runtime allocation has no layout for struct {}", id.index)),
        ScalarType::Callable { .. } => {
            let layout = crate::scalar::callable_descriptor_layout(target_layout);
            Ok((layout.size, layout.alignment))
        }
        ScalarType::RuntimeArray { .. } => {
            // A runtime array value stored inside another aggregate occupies
            // its target descriptor, not the dynamically sized backing.
            let layout = crate::scalar::runtime_array_descriptor_layout(target_layout);
            Ok((layout.size, layout.alignment))
        }
        ScalarType::Array { .. } => unreachable!("fixed arrays are peeled before leaf allocation"),
        ScalarType::Named { .. }
        | ScalarType::Qualified { .. }
        | ScalarType::Unit
        | ScalarType::Error => {
            Err("runtime allocation requires a sized element type".to_owned())
        }
    }
}
pub(super) fn value_type(ty: &ScalarType) -> Result<LlvmValueType, String> {
    match ty {
        ScalarType::Unit => Ok(LlvmValueType::Void),
        ScalarType::Bool => Ok(LlvmValueType::I1),
        ScalarType::I8 | ScalarType::U8 => Ok(LlvmValueType::I8),
        ScalarType::I16 | ScalarType::U16 => Ok(LlvmValueType::I16),
        ScalarType::I32 | ScalarType::U32 => Ok(LlvmValueType::I32),
        ScalarType::I64 | ScalarType::U64 => Ok(LlvmValueType::I64),
        ScalarType::I128 | ScalarType::U128 => Ok(LlvmValueType::I128),
        ScalarType::F32 => Ok(LlvmValueType::F32),
        ScalarType::F64 => Ok(LlvmValueType::F64),
        ScalarType::Char => Ok(LlvmValueType::Char),
        ScalarType::ArtifactId => Ok(LlvmValueType::ArtifactId),
        ScalarType::StorageRegion => Ok(LlvmValueType::Pointer),
        ScalarType::RawPointer(_) | ScalarType::CheckedReference { .. } => {
            Ok(LlvmValueType::Pointer)
        }
        ScalarType::Enum(_) => Ok(LlvmValueType::I32),
        ScalarType::Callable { .. } => Ok(LlvmValueType::Aggregate(vec![LlvmValueType::Pointer, LlvmValueType::Pointer])),
        ScalarType::RuntimeArray { .. } => Ok(LlvmValueType::Aggregate(vec![LlvmValueType::Pointer, LlvmValueType::I64])),
        ScalarType::Struct(_) | ScalarType::Array { .. } => Ok(LlvmValueType::Pointer),
        _ => Err("unsupported LLVM scalar type".into()),
    }
}

pub(super) fn integer_constant<'ctx>(
    context: &'ctx Context,
    ty: &ScalarType,
    value: &num_bigint::BigInt,
) -> Result<inkwell::values::IntValue<'ctx>, String> {
    let integer = integer_type(context, ty)?;
    let (sign, words) = value.to_u64_digits();
    if sign == num_bigint::Sign::Minus {
        return Err("negative integer literal is invalid".to_owned());
    }
    if integer.get_bit_width() <= 64 {
        return Ok(match words.first() {
            Some(word) => integer.const_int(*word, false),
            None => integer.const_zero(),
        });
    }
    Ok(integer.const_int_arbitrary_precision(&words))
}

pub(super) fn float_constant<'ctx>(
    context: &'ctx Context,
    ty: &ScalarType,
    value: f64,
) -> Result<inkwell::values::FloatValue<'ctx>, String> {
    match ty {
        ScalarType::F32 => Ok(context.f32_type().const_float(value)),
        ScalarType::F64 => Ok(context.f64_type().const_float(value)),
        _ => Err("expected floating-point type".to_owned()),
    }
}

pub(super) fn aggregate_type<'ctx>(
    context: &'ctx Context,
    outputs: &crate::ScalarOutputSequence,
    target_layout: ScalarTargetLayout,
) -> Result<StructType<'ctx>, String> {
    let fields = outputs
        .outputs
        .iter()
        .map(|output| output_basic_type(context, &output.ty, target_layout))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(context.struct_type(&fields, false))
}

pub(super) fn authored_aggregate_type<'ctx>(
    context: &'ctx Context,
    outputs: &crate::ScalarOutputSequence,
    target_layout: ScalarTargetLayout,
    layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
) -> Result<StructType<'ctx>, String> {
    let fields = outputs.outputs.iter().map(|output| {
        if uses_address_value(&output.ty, layouts) {
            storage_type(context, &output.ty, layouts, target_layout)
        } else {
            output_basic_type(context, &output.ty, target_layout)
        }
    }).collect::<Result<Vec<_>, _>>()?;
    Ok(context.struct_type(&fields, false))
}

fn output_basic_type<'ctx>(
    context: &'ctx Context,
    ty: &ScalarType,
    target_layout: ScalarTargetLayout,
) -> Result<BasicTypeEnum<'ctx>, String> {
    if *ty == ScalarType::Unit {
        Ok(context.i8_type().into())
    } else {
        basic_type(context, ty, target_layout)
    }
}

pub(super) fn builder_error(error: BuilderError) -> String {
    error.to_string()
}

pub(super) fn entry_alloca<'ctx, 'module>(
    state: &EmitState<'ctx, 'module>,
    ty: BasicTypeEnum<'ctx>,
    name: &str,
) -> Result<PointerValue<'ctx>, String> {
    let insert = state
        .builder
        .get_insert_block()
        .ok_or_else(|| "missing insertion block".to_owned())?;
    let function = insert
        .get_parent()
        .ok_or_else(|| "missing function".to_owned())?;
    let entry = function
        .get_first_basic_block()
        .ok_or_else(|| "missing entry block".to_owned())?;
    if let Some(first) = entry.get_first_instruction() {
        state.builder.position_before(&first);
    } else {
        state.builder.position_at_end(entry);
    }
    let slot = state
        .builder
        .build_alloca(ty, name)
        .map_err(builder_error)?;
    state.builder.position_at_end(insert);
    Ok(slot)
}

pub(super) fn align_storage_alloca(
    slot: PointerValue<'_>,
    alignment: Option<u64>,
) -> Result<(), String> {
    if let Some(alignment) = storage_alignment(alignment)? {
        slot.as_instruction_value()
            .ok_or_else(|| "LLVM aggregate storage is not an alloca".to_owned())?
            .set_alignment(alignment)
            .map_err(|error| error.to_string())?;
    }
    Ok(())
}

pub(super) fn entry_storage_alloca<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    ty: &ScalarType,
    name: &str,
) -> Result<PointerValue<'ctx>, String> {
    let (ty, alignment) = storage_type_and_alignment(context, ty, state.layouts, state.target_layout)?;
    let slot = entry_alloca(state, ty, name)?;
    align_storage_alloca(slot, alignment)?;
    Ok(slot)
}

pub(super) fn structure<'a>(
    structs: &[&'a ScalarStruct],
    id: crate::ScalarStructId,
) -> Result<&'a ScalarStruct, String> {
    structs
        .iter()
        .copied()
        .find(|structure| structure.id == id)
        .ok_or_else(|| format!("unknown LLVM struct {}", id.index))
}

pub(super) fn namespace_place_storage<'ctx>(
    state: &EmitState<'ctx, '_>,
    place: &crate::ScalarPlace,
    project: Option<ProjectCallScope<'_>>,
) -> Option<Result<(Option<GlobalValue<'ctx>>, ScalarType), String>> {
    let crate::ScalarPlace::Field {
        base,
        field: ScalarFieldReference::Unresolved { name: member, .. },
        ..
    } = place else { return None; };
    let crate::ScalarPlace::Name { name: qualifier, .. } = base.as_ref() else { return None; };
    let names = state.project_names?;
    let scope = names.for_module(project?.module);
    let source = scope.namespaces.get(qualifier.as_str())?;
    let Some(position) = names.positions.get(*source) else {
        return Some(Err(format!("missing namespace target {}", source.path)));
    };
    Some(project_member_global(&names.scopes[*position], member).map(|(global, ty)| (global, ty.clone())))
}

pub(super) fn qualified_projected_place_type<'ctx>(
    state: &EmitState<'ctx, '_>,
    place: &crate::ScalarPlace,
    project: Option<ProjectCallScope<'_>>,
) -> Result<Option<ScalarType>, String> {
    if let Some(storage) = namespace_place_storage(state, place, project) {
        return storage.map(|(_, ty)| Some(ty));
    }
    if let crate::ScalarPlace::Index { base, .. } = place {
        return Ok(match qualified_projected_place_type(state, base, project)? {
            Some(ScalarType::Array { element, .. } | ScalarType::RuntimeArray { element, .. } | ScalarType::RawPointer(element)) => Some(*element),
            _ => None,
        });
    }
    Ok(assignment_place_type(state, place))
}

pub(super) fn place_pointer<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    place: &crate::ScalarPlace,
    project: Option<ProjectCallScope<'_>>,
) -> Result<PointerValue<'ctx>, String> {
    if let Some(storage) = namespace_place_storage(state, place, project) {
        let global = storage?.0.ok_or("qualified module place has no LLVM storage")?;
        return global_object_address(state, global.as_pointer_value());
    }
    match place {
        crate::ScalarPlace::Contextual { binding, ty, .. } => state.contextual_storage.get(binding)
            .filter(|(_, stored)| stored == ty).map(|(pointer, _)| *pointer)
            .ok_or_else(|| "missing prepared LLVM contextual storage".to_owned()),
        crate::ScalarPlace::Name { name, .. } => {
            if let Some((global, _)) = state.globals.get(name).filter(|(global, _)|
                state.globals.is_nominal_indirect(&global.as_pointer_value()))
            {
                return global_object_address(state, global.as_pointer_value());
            }
            if let Some((slot, _)) = state.storage.get(name) {
                return Ok(*slot);
            }
            let (global, _) = state.globals.get(name).ok_or_else(|| format!("unknown LLVM place {name}"))?;
            global_object_address(state, global.as_pointer_value())
        },
        crate::ScalarPlace::Dereference { pointer, .. } => {
            let (_, pointer_value) = dereference_address(context, state, pointer, project)?;
            Ok(pointer_value)
        }
        crate::ScalarPlace::Field { base, field, .. } => {
            let ScalarFieldReference::Resolved(field) = field else {
                return Err("unresolved LLVM struct field".to_owned());
            };
            require_runtime_field_extent(state, place, base, field)?;
            let base = place_pointer(context, state, base, project)?;
            resolved_field_pointer(context, state, base, field)
        }
        crate::ScalarPlace::Index { base, index, .. } => {
            let base_type = qualified_projected_place_type(state, base, project)?
                .ok_or_else(|| "unknown LLVM indexed place type".to_owned())?;
            if let ScalarType::RawPointer(element) = base_type {
                let base_pointer = place_pointer(context, state, base, project)?;
                let address = state.builder.build_load(
                    context.ptr_type(AddressSpace::default()), base_pointer, "raw_index_base",
                ).map_err(builder_error)?.into_pointer_value();
                let offset = emit_place_index(context, state, index, project)?;
                let offset = state.builder.build_int_cast_sign_flag(
                    offset, pointer_integer_type(context, state.target_layout), false, "raw_index_offset",
                ).map_err(builder_error)?;
                let element = storage_type(context, &element, state.layouts, state.target_layout)?;
                return unsafe {
                    state.builder.build_gep(element, address, &[offset], "raw_index_address")
                }.map_err(builder_error);
            }
            if !matches!(
                base_type,
                ScalarType::Array { .. } | ScalarType::RuntimeArray { .. }
            ) {
                return Err("LLVM indexed place requires an array".to_owned());
            }
            if let (true, ScalarType::RuntimeArray { element, .. }) = (state.projected_owner.is_some(), &base_type) {
                if let Some(pair) = super::projected_owner::capture_index(context, state, place, element)? {
                    // Capture the paired base before the selector, exactly
                    // as on the lexical path. The standard helper remains.
                    let index = emit_place_index(context, state, index, project)?;
                    check_release_index(state, index, pair.extent())?;
                    let index = array_address_index(context, state, index)?;
                    let element = storage_type(context, element, state.layouts, state.target_layout)?;
                    return unsafe {
                        state.builder.build_in_bounds_gep(element, pair.backing(), &[index], "projected_array_element")
                    }.map_err(builder_error);
                }
            }
            let formal_receipt = state.aggregate.as_ref().filter(|aggregate|
                !aggregate.plan().private_runtime_reads.is_empty() || !aggregate.plan().private_runtime_writes.is_empty()
                    || !aggregate.plan().private_runtime_copy_borrows.is_empty())
                .and_then(|aggregate| {
                    let nodes = state.body_call_nodes?;
                    let ordinal = nodes.place_ordinal(place)?;
                    (aggregate.plan().private_runtime_reads.contains(&ordinal) || aggregate.plan().private_runtime_writes.contains(&ordinal)
                        || aggregate.plan().private_runtime_copy_borrows.values().next().is_some_and(|(prefix, _)| *prefix == ordinal))
                        .then_some((aggregate, nodes))
                });
            let portable_formal = formal_receipt.is_some_and(|(aggregate, _)|
                aggregate.plan().private_runtime_portable_formal);
            let formal_pair = if let Some((aggregate, nodes)) = formal_receipt {
                let (ScalarType::RuntimeArray { element, .. }, ScalarPlace::Dereference { pointer, .. }) =
                    (&base_type, base.as_ref())
                    else { return Err("private runtime index lost its exact dereferenced formal".into()); };
                if !state.require_release_checked_access
                    || nodes.lexical_expression_declaration(pointer) != aggregate.plan().private_runtime_access_formal
                { return Err("private runtime index changed its prepared formal".into()); }
                if let ScalarType::Struct(id) = element.as_ref() {
                    if portable_formal || (aggregate.plan().private_runtime_copy_fields.is_empty()
                        && aggregate.plan().private_runtime_copy_writes.is_empty()
                        && aggregate.plan().private_runtime_copy_borrows.is_empty()
                        && !nodes.place_ordinal(place).is_some_and(|ordinal|
                            aggregate.plan().private_runtime_whole_row_writes.contains(&ordinal))) {
                        return Err("private runtime row index lacks its signed store or field plan".into());
                    }
                    private_runtime_row_geometry(state, id)?;
                } else if signed_runtime_scalar_element(element).is_none() {
                    return Err("private runtime index changed its prepared scalar element".into());
                }
                Some(aggregate.private_runtime_access_pair.ok_or("missing authenticated private runtime array formal")?)
            } else { None };
            let (borrowed_extent, portable_reborrow) = if let Some((_, count)) = formal_pair { (Some(count), false) } else { match (&base_type, base.as_ref()) {
                (ScalarType::RuntimeArray { element, .. }, crate::ScalarPlace::Dereference { pointer, .. })
                    if !index_has_raw_root(state, base) =>
                {
                    let nodes = state.body_call_nodes.ok_or("indexed borrow has no prepared nodes")?;
                    let (owner, handle) = nodes.place_ordinal(place)
                        .and_then(|access| state.runtime_borrow_index.sites.get(&access)).copied()
                        .ok_or("checked runtime array indexing lacks a paired referent extent")?;
                    let exact_source = if let Some(handle) = handle {
                        nodes.lexical_expression_declaration(pointer) == Some(handle)
                    } else {
                        crate::scalar::immediate_shared_array_place(base).is_some_and(|(source, _)|
                            nodes.lexical_place_declaration(source) == Some(owner))
                    };
                    let backing = state.runtime_borrow_index.owners.get(&owner).copied().flatten()
                        .ok_or("indexed borrow has no direct source backing")?;
                    let Some((declaration, extent, true)) = state.local_runtime_extents.get(&backing)
                    else { return Err("indexed borrow has no original checked extent".into()); };
                    if !exact_source || *declaration != owner {
                        return Err("indexed borrow changed its prepared source".into());
                    }
                    match extent {
                        LocalRuntimeExtent::Construction { length, signed: Some(domain) }
                            if signed_runtime_scalar_element(element).is_some()
                                && domain.matches_consumer(state.target_layout, element) => (Some(*length), false),
                        LocalRuntimeExtent::PortableConstruction { length, domain }
                            if state.runtime_borrow_index.portable_places.contains(&nodes.place_ordinal(place)
                                .ok_or("missing portable checked place ordinal")?)
                                && domain.matches_consumer(state.target_layout, element) => (Some(*length), true),
                        _ => return Err("indexed borrow changed its prepared index domain".into()),
                    }
                }
                _ => (None, false),
            }};
            // A guarded lexical array stores its original backing directly,
            // not an ordinary runtime-array pointer slot. Authenticate and
            // retain that backing and extent before evaluating the selector.
            let guarded = if let crate::ScalarPlace::Name { name, .. } = base.as_ref() {
                if let Some((backing, _)) = state.storage.get(name) {
                    ownership::guarded_array_extent(context, state, base, *backing, &base_type)?
                        .map(|extent| (*backing, extent))
                } else {
                    None
                }
            } else {
                None
            };
            let (base_pointer, guarded_extent) = if let Some((backing, extent)) = guarded {
                (backing, Some(extent))
            } else if let Some((address, _)) = formal_pair {
                emit_checked_dereference_guard(context, state, address)?;
                (address, None)
            } else {
                (place_pointer(context, state, base, project)?, None)
            };
            // A sealed owning formal stores its component backing in a slot.
            // Load that backing before pairing it with the original extent. The
            // extent capture below still checks the exact declaration and load.
            let base_pointer = if guarded_extent.is_none() && formal_pair.is_none() {
                match base.as_ref() {
                    crate::ScalarPlace::Name { name, .. }
                        if state.runtime_array_allocations.get(name) == Some(&false)
                            && state.storage.get(name).is_some_and(|(slot, ty)|
                                *slot == base_pointer && ty == &base_type
                                    && matches!(ty, ScalarType::RuntimeArray { .. }))
                            && state.local_runtime_extents.get(&base_pointer).is_some_and(
                                |(declaration, extent, checked)| *checked
                                    && matches!(extent, LocalRuntimeExtent::OwningFormal(_))
                                    && state.body_call_nodes.and_then(|nodes|
                                        nodes.lexical_place_declaration(base)) == Some(*declaration)) =>
                    {
                        state.builder.build_load(
                            context.ptr_type(inkwell::AddressSpace::default()),
                            base_pointer, "indexed_formal_backing",
                        ).map_err(builder_error)?.into_pointer_value()
                    }
                    _ => base_pointer,
                }
            } else { base_pointer };
            let fallback = guarded_extent.map(|_| (
                "guarded_index_out_of_bounds", "guarded_index_panic", "guarded_index_continue",
            ));
            let root_extent = if matches!(&base_type, ScalarType::RuntimeArray { .. }) {
                capture_root_module_runtime_extent(context, state, place, base, base_pointer)?
            } else { None };
            let module_extent = if root_extent.is_none()
                && matches!(&base_type, ScalarType::RuntimeArray { .. })
            {
                capture_module_index_extent(context, state, base, base_pointer)?
            } else { None };
            let runtime_extent = if borrowed_extent.is_some() {
                borrowed_extent
            } else if root_extent.is_some() {
                root_extent
            } else if module_extent.is_some() {
                module_extent
            } else if guarded_extent.is_none()
                && (state.require_release_checked_access || !state.local_runtime_extents.is_empty())
                && matches!(&base_type, ScalarType::RuntimeArray { .. })
            {
                // Snapshot the extent paired with this base before a selector
                // expression may evaluate arbitrary calls or local assignments.
                if let Some(declaration) = state.initializer_nodes.and_then(|nodes| nodes.checked_local_index(place, base)) {
                    let crate::ScalarPlace::Name { name, .. } = base.as_ref() else {
                        return Err("checked initializer index lost its exact lexical base".into());
                    };
                    let Some((storage, ScalarType::RuntimeArray { element, .. })) = state.storage.get(name) else {
                        return Err("checked initializer index lost its original storage".into());
                    };
                    capture_paired_runtime_extent(context, state, name, storage, element, base_pointer,
                        true, || Some(declaration))?
                } else {
                    capture_local_runtime_extent(context, state, base, base_pointer, true)?
                }
            } else {
                None
            };
            // The baseline Dev2 layout carries data and count in a single
            // typed descriptor. A failed attempt to nominate a faster paired
            // path does not erase the authored descriptor or its bounds check.
            let ordinary_descriptor_slot = match base.as_ref() {
                ScalarPlace::Name { name, .. } =>
                    state.storage.get(name).is_some_and(|(slot, ty)| {
                        *slot == base_pointer && matches!(ty, ScalarType::RuntimeArray { .. })
                            && state.runtime_array_allocations.get(name) == Some(&false)
                            && !state.standard_runtime_array_pointer_slots.contains(slot)
                    }) || state.globals.get(name).is_some_and(|(global, ty)| {
                        global.as_pointer_value() == base_pointer && matches!(ty, ScalarType::RuntimeArray { .. })
                            && global.get_value_type().is_struct_type()
                            && global.get_value_type().into_struct_type() == super::runtime_array::descriptor_type(context)
                    }),
                ScalarPlace::Field { .. } => namespace_place_storage(state, base, project)
                    .and_then(Result::ok).and_then(|(global, ty)| global.zip(Some(ty)))
                    .is_some_and(|(global, ty)| global.as_pointer_value() == base_pointer
                        && matches!(ty, ScalarType::RuntimeArray { .. }) && global.get_value_type().is_struct_type()
                        && global.get_value_type().into_struct_type() == super::runtime_array::descriptor_type(context)),
                _ => false,
            };
            // All typed runtime indexed actions use this address path. In
            // release mode only an exact reachable extent, or the explicitly
            // unsafe raw-pointer corridor, can permit address formation.
            if state.require_release_checked_access
                && matches!(base_type, ScalarType::RuntimeArray { .. })
                && guarded_extent.is_none() && runtime_extent.is_none()
                && !ordinary_descriptor_slot && !index_has_raw_root(state, base)
            {
                return Err("runtime array indexing requires its authenticated backing extent".into());
            }
            let local_extent = runtime_extent.and_then(|_| state.local_runtime_extents.get(&base_pointer));
            let indexed_owning_formal = runtime_extent.is_some() && matches!(base.as_ref(),
                crate::ScalarPlace::Name { name, .. } if state.storage.get(name)
                    .and_then(|(slot, _)| state.local_runtime_extents.get(slot))
                    .is_some_and(|(_, extent, checked)| *checked && matches!(extent, LocalRuntimeExtent::OwningFormal(_))));
            let checked_lexical_descriptor = local_extent.is_some_and(|(_, extent, _)| matches!(extent,
                LocalRuntimeExtent::OrdinaryDescriptor { .. } | LocalRuntimeExtent::WidenedLiteral { .. }));
            let runtime_offset = matches!(base_type, ScalarType::RuntimeArray { .. }).then(||
                state.aggregate.as_ref().and_then(|aggregate| aggregate.plan().replacement_index_observation.as_ref())
            ).flatten();
            if let Some(receipt) = runtime_offset {
                let ScalarType::RuntimeArray { element, .. } = &base_type else { unreachable!("runtime offset type") };
                let crate::ScalarPlace::Name { name, .. } = base.as_ref() else {
                    return Err("signed element offset lacks its prepared owner".into());
                };
                let nodes = state.body_call_nodes.ok_or("signed element offset lacks prepared occurrences")?;
                let (slot, _) = state.storage.get(name).ok_or("signed element offset lacks its backing slot")?;
                let Some((owner, LocalRuntimeExtent::ManagedLengthSlot(length_slot), true)) =
                    state.local_runtime_extents.get(slot) else {
                    return Err("signed element offset lacks its paired extent slot".into());
                };
                let is_loaded_from = |value: BasicValueEnum<'ctx>, slot: PointerValue<'ctx>| {
                    value.as_instruction_value().is_some_and(|instruction|
                        instruction.get_opcode() == inkwell::values::InstructionOpcode::Load
                            && instruction.get_operand(0).and_then(|operand| operand.value()) == Some(slot.into()))
                };
                if nodes.place_ordinal(place) != Some(receipt.place)
                    || nodes.expression_ordinal(index) != Some(receipt.selector)
                    || nodes.lexical_place_declaration(base) != Some(receipt.owner)
                    || *owner != receipt.owner || receipt.target != state.target_layout
                    || &receipt.element != element.as_ref()
                    || !is_loaded_from(base_pointer.into(), *slot)
                    || !runtime_extent.is_some_and(|length| is_loaded_from(length.into(), *length_slot))
                {
                    return Err("returned array index differs from its checked selector or current owner pair".into());
                }
                super::aggregate_transfer::authenticate_replacement_index_storage(state, *slot, *length_slot)?;
            }
            let signed_selector_maximum = runtime_offset.and_then(|receipt| match receipt.address {
                crate::scalar::ReturnedArrayAddress::Signed(maximum) => Some(maximum),
                crate::scalar::ReturnedArrayAddress::PortableDefault => None,
            });
            let portable_local = matches!(local_extent, Some((_, LocalRuntimeExtent::PortableConstruction { .. }, true)));
            let portable_wasm_offset = state.target_layout == ScalarTargetLayout::WASM32
                && (portable_local || portable_formal || portable_reborrow || module_extent.is_some()
                    || (indexed_owning_formal && state.aggregate.as_ref().is_some_and(|aggregate|
                        aggregate.plan().grouped_owning_extent.is_some()))
                    || runtime_offset.is_some_and(|receipt|
                    receipt.address == crate::scalar::ReturnedArrayAddress::PortableDefault));
            // Snapshot the typed descriptor before a selector can modify its source.
            let ordinary_descriptor = if matches!(&base_type, ScalarType::RuntimeArray { .. })
                && guarded_extent.is_none() && runtime_extent.is_none()
            {
                let row = state.builder.build_load(super::runtime_array::descriptor_type(context),
                    base_pointer, "runtime_array").map_err(builder_error)?;
                Some((super::runtime_array::data(state.builder, row)?,
                    super::runtime_array::extent(state.builder, row)?))
            } else { None };
            let index = emit_place_index(context, state, index, project)?;
            if signed_selector_maximum.zip(index.get_zero_extended_constant())
                .is_some_and(|(maximum, index)| index > maximum)
            {
                return Err("constant index exceeds its signed element offset receipt".into());
            }
            if let ScalarType::RuntimeArray { element, .. } = base_type {
                let base_pointer = if let Some((pointer, extent)) = ordinary_descriptor {
                    check_release_index(state, index, extent)?;
                    pointer
                } else {
                    base_pointer
                };
                if let Some(extent) = guarded_extent {
                    check_array_extent(context, state, index, extent, fallback)?;
                    if let Some(length) = extent.get_zero_extended_constant() {
                        let crate::ScalarPlace::Name { span, .. } = base.as_ref() else {
                            return Err("guarded runtime array index lacks its exact lexical base".into());
                        };
                        let layout = ScalarType::Array { element, length, length_span: *span, span: *span };
                        return fixed_array_element_pointer(context, state, &layout, base_pointer, index, true);
                    }
                }
                if let Some(extent) = runtime_extent {
                    if checked_lexical_descriptor || indexed_owning_formal
                        || (module_extent.is_some() && !state.require_release_checked_access)
                    {
                        check_array_extent(context, state, index, extent, Some((
                            "ordinary_array_index_out_of_bounds", "ordinary_array_index_panic", "ordinary_array_index_continue",
                        )))?;
                    } else {
                        check_release_index(state, index, extent)?;
                    }
                }
                let element = storage_type(context, &element, state.layouts, state.target_layout)?;
                let index = if ordinary_descriptor.is_some() || guarded_extent.is_some() || checked_lexical_descriptor
                    || borrowed_extent.is_some() || root_extent.is_some() || portable_wasm_offset
                {
                    array_address_index(context, state, index)?
                } else { index };
                if portable_wasm_offset {
                    // The paired standard allocation and checked index give
                    // a valid unsigned byte range. The typed GEP keeps pointer
                    // derivation but makes no signed wasm32 offset promise.
                    return unsafe { state.builder.build_gep(element, base_pointer, &[index], "array_element") }
                        .map_err(builder_error);
                }
                return unsafe {
                    state.builder.build_in_bounds_gep(
                        element,
                        base_pointer,
                        &[index],
                        "array_element",
                    )
                }
                .map_err(builder_error);
            }
            let ScalarType::Array { length, .. } = base_type else { unreachable!("fixed array") };
            let checked = guarded_extent.is_some() || !index_has_raw_root(state, base);
            if checked {
                check_fixed_index(context, state, index, length, fallback)?;
            }
            fixed_array_element_pointer(context, state, &base_type, base_pointer, index, checked)
        }
    }
}

fn capture_module_index_extent<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, base: &crate::ScalarPlace,
    backing: PointerValue<'ctx>,
) -> Result<Option<inkwell::values::IntValue<'ctx>>, String> {
    let crate::ScalarPlace::Name { name, .. } = base else { return Ok(None); };
    let Some((slot, ScalarType::RuntimeArray { .. })) = state.globals.get(name) else {
        return Ok(None);
    };
    let Some(count) = state.globals.runtime_extent(*slot) else { return Ok(None); };
    // Snapshot the count from the same module slot before evaluating the
    // selector. An initializer that has not yet installed the backing has
    // count zero, so the ordinary bounds helper rejects every index.
    if !loaded_from_slot(backing, slot.as_pointer_value()) {
        return Ok(None);
    }
    check_module_array_available(state, name, slot.as_pointer_value())?;
    state.builder.build_load(context.i64_type(), count.as_pointer_value(), "module_index_extent")
        .map(|count| Some(count.into_int_value())).map_err(builder_error)
}

fn capture_root_module_runtime_extent<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
    projection: &crate::ScalarPlace, base: &crate::ScalarPlace, backing: PointerValue<'ctx>,
) -> Result<Option<inkwell::values::IntValue<'ctx>>, String> {
    let Some(names) = state.project_names.filter(|names| !names.root_array_accessors.is_empty()) else { return Ok(None); };
    let Some(function) = state.builder.get_insert_block().and_then(|block| block.get_parent()) else { return Ok(None); };
    let Ok(symbol) = function.get_name().to_str() else { return Ok(None); };
    let Some((owner, sites)) = names.root_array_accessors.get(symbol) else { return Ok(None); };
    let crate::ScalarPlace::Name { name, .. } = base else { return Err("root-owned runtime index lost its exact place".into()); };
    let nodes = state.body_call_nodes.ok_or("root-owned runtime index lacks prepared occurrences")?;
    let paired = names.root_array_storage.get(owner).ok_or("root-owned runtime index lacks signed allocation storage")?;
    let loaded_from = backing.as_instruction_value().is_some_and(|instruction|
        instruction.get_opcode() == inkwell::values::InstructionOpcode::Load
            && instruction.get_operand(0).and_then(|operand| operand.value()) == Some(paired.backing.as_pointer_value().into()));
    let ordinals = nodes.place_ordinal(base).zip(nodes.place_ordinal(projection));
    if !state.require_release_checked_access || !ordinals.is_some_and(|pair| sites.contains(&pair)) || !loaded_from
        || nodes.module_place_declaration(base) != Some(owner)
        || !state.globals.get(name).is_some_and(|(global, _)| *global == paired.backing)
    { return Err("root-owned runtime index changed its checked owner or backing".into()); }
    state.builder.build_load(context.i64_type(), paired.count.as_pointer_value(), "root_runtime_extent")
        .map(|count| Some(count.into_int_value())).map_err(builder_error)
}

fn require_runtime_field_extent(
    state: &EmitState<'_, '_>, leaf: &ScalarPlace, base: &ScalarPlace, field: &crate::ScalarStructFieldId,
) -> Result<(), String> {
    if !state.require_release_checked_access { return Ok(()); }
    let ScalarPlace::Index { base: owner, index, .. } = base else { return Ok(()); };
    let nodes = state.body_call_nodes;
    if let Some(result) = state.projected_owner.as_ref()
        .and_then(|frame| frame.indexed_result(nodes?.place_ordinal(base)?))
    {
        let nodes = nodes.ok_or("indexed checked result member lacks prepared places")?;
        if !result.member.as_ref().is_some_and(|(ordinal, actual)|
            nodes.place_ordinal(leaf) == Some(*ordinal) && actual == field)
            || result.backing.element != ScalarType::Struct(field.structure.clone())
            || nodes.checked_place_type(base) != Some(&result.backing.element)
            || nodes.checked_place_type(leaf) != Some(&result.pointee)
            || !nodes.checked_place_type(owner).is_some_and(|ty| matches!(ty, ScalarType::RuntimeArray { element, .. }
                if element.as_ref() == &result.backing.element))
            || nodes.expression_ordinal(index) != Some(result.element_selector)
            || nodes.checked_expression_type(index) != Some(&ScalarType::U64)
        { return Err("indexed checked result changed its exact member projection".into()); }
        return require_runtime_copy_field_geometry(state, field);
    }
    if let ScalarPlace::Dereference { .. } = owner.as_ref() {
        let Some(ScalarType::RuntimeArray { element, .. }) = nodes.and_then(|nodes| nodes.checked_place_type(owner))
            else { return Ok(()); };
        let ScalarType::Struct(id) = element.as_ref() else { return Ok(()); };
        let nodes = nodes.ok_or("private runtime Copy field lacks prepared places")?;
        let (leaf, prefix) = nodes.place_ordinal(leaf).zip(nodes.place_ordinal(base)).ok_or("private runtime Copy field lacks exact projection")?;
        let receipt = |rows: &std::collections::HashMap<_, _>| rows.get(&leaf)
            .is_some_and(|(actual_prefix, actual_field)| *actual_prefix == prefix && actual_field == field);
        let exact = super::projected_owner::exact_indexed_loan_copy_field(state, leaf, prefix, field)
            || state.aggregate.as_ref().map(|frame| frame.plan()).is_some_and(|plan|
                (plan.private_runtime_reads.contains(&prefix) && receipt(&plan.private_runtime_copy_fields))
                || (plan.private_runtime_writes.contains(&prefix) && receipt(&plan.private_runtime_copy_writes))
                || receipt(&plan.private_runtime_copy_borrows));
        if !exact || &field.structure != id || nodes.checked_expression_type(index) != Some(&ScalarType::U64)
            || !matches!(nodes.checked_place_type(base), Some(ScalarType::Struct(actual)) if actual == id)
        { return Err("runtime Copy field changed its private formal projection".into()); }
        private_runtime_row_geometry(state, id)?;
        return require_runtime_copy_field_geometry(state, field);
    }
    let ScalarPlace::Name { name, .. } = owner.as_ref() else { return Ok(()); };
    let storage = state.storage.get(name);
    let runtime_struct = |ty: &ScalarType| matches!(ty, ScalarType::RuntimeArray { element, .. }
        if matches!(element.as_ref(), ScalarType::Struct(_)));
    if !nodes.and_then(|nodes| nodes.checked_place_type(owner)).is_some_and(runtime_struct)
        && !storage.is_some_and(|(_, ty)| runtime_struct(ty))
    { return Ok(()); }
    // Whole-element checks establish a count, not permission for any
    // subsequent field. Classify the real shape before consulting a receipt.
    let nodes = nodes.ok_or("runtime field lacks prepared occurrences")?;
    let site = nodes.place_ordinal(leaf).and_then(|ordinal| state.runtime_borrow_index.field_sites.get(&ordinal))
        .ok_or("runtime field lacks its authenticated indexed prefix and extent")?;
    let Some((storage, ScalarType::RuntimeArray { element, .. })) = storage
        else { return Err("runtime field lacks its direct runtime storage".into()); };
    let ScalarType::Struct(id) = element.as_ref() else { return Err("runtime field changed its storage type".into()); };
    if field != &site.field || id != &field.structure || nodes.place_ordinal(base) != Some(site.prefix)
        || nodes.expression_ordinal(index) != Some(site.selector)
        || nodes.lexical_place_declaration(owner) != Some(site.owner.declaration_span)
        || !matches!(nodes.checked_place_type(base), Some(ScalarType::Struct(actual)) if actual == id)
    { return Err("runtime field changed its prepared prefix or struct".into()); }
    let Some((owner, LocalRuntimeExtent::Construction { signed: Some(domain), .. }, true)) =
        state.local_runtime_extents.get(storage) else { return Err("runtime field lacks its original checked construction".into()); };
    if *owner != site.owner.declaration_span || state.runtime_array_allocations.get(name) != Some(&true)
        || !domain.matches_consumer(state.target_layout, element)
    { return Err("runtime field changed its original construction domain".into()); }
    require_runtime_copy_field_geometry(state, field)
}

pub(super) fn runtime_row_size_encodable(target: ScalarTargetLayout, size: u64) -> bool {
    // Follow the actual byte-array representation, not the old narrow
    // Inkwell convenience constructor on Native64. The allocation/index
    // path still enforces the signed target address domain independently.
    size != 0 && if target == ScalarTargetLayout::NATIVE64 {
        size.checked_mul(8).is_some()
    } else {
        u32::try_from(size).is_ok()
    }
}

pub(super) fn private_runtime_row_geometry(state: &EmitState<'_, '_>, id: &crate::ScalarStructId) -> Result<(), String> {
    let row = state.layouts.aggregate(id).ok_or("private runtime array lacks its registered row")?;
    if row.target != state.target_layout
        || row.layout.as_ref().is_none_or(|layout| !runtime_row_size_encodable(state.target_layout, layout.size))
    { return Err("private runtime array lost its exact signed row geometry".into()); }
    Ok(())
}

fn require_runtime_copy_field_geometry(state: &EmitState<'_, '_>, field: &crate::ScalarStructFieldId) -> Result<(), String> {
    // Allocation and index GEP already use this same indexed target layout.
    let layout = state.layouts.aggregate(&field.structure).ok_or("runtime field lost its registered layout")?;
    let row = layout.layout.as_ref().ok_or("runtime field has no registered stride")?;
    let field_layout = layout.fields.get(field.index).ok_or("runtime field has no registered member layout")?;
    let (Some(offset), Some(member)) = (field_layout.offset, field_layout.layout.as_ref())
        else { return Err("runtime field has an invalid member layout".into()); };
    if layout.target != state.target_layout || row.size == 0 || row.alignment == 0 || member.alignment == 0
        || row.alignment % member.alignment != 0 || row.size % row.alignment != 0
        || offset % member.alignment != 0 || offset.checked_add(member.size).is_none_or(|end| end > row.size)
        || !runtime_row_size_encodable(state.target_layout, row.size)
    { return Err("runtime field geometry differs from the registered stride".into()); }
    Ok(())
}

fn dereference_address<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    pointer: &ScalarExpression,
    project: Option<ProjectCallScope<'_>>,
) -> Result<(ScalarType, PointerValue<'ctx>), String> {
    let pointer_value = take_basic(match project {
        Some(project) => emit_project_expression(context, state, pointer, project.module, project.modules)?,
        None => emit_expression(context, state, pointer)?,
    })?.into_pointer_value();
    let pointee = pointer_target_type(state, pointer, project)
        .ok_or_else(|| "unknown LLVM dereference target type".to_owned())?;
    if dereference_requires_null_guard(state, pointer, project)
        && !ownership::guarded_alias_has_non_null_proof(state, pointer)
    {
        emit_checked_dereference_guard(context, state, pointer_value)?;
    }
    Ok((pointee, pointer_value))
}

pub(super) fn emit_array_len<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    expression: &ScalarExpression,
    arguments: &[ScalarExpression],
    project: Option<ProjectCallScope<'_>>,
) -> Result<EmitValue<'ctx>, String> {
    super::aggregate_transfer::check_replacement_extent_observation(state, expression)?;
    let [argument @ ScalarExpression::CheckedAddress { place, .. }] = arguments else {
        return Err("core.array_len lacks a prepared named array address".into());
    };
    if let crate::ScalarPlace::Dereference { pointer, .. } = place {
        // Observe the checked place normally: the existing null policy owns
        // validation before even a constant extent may be observed.
        let (referent, _) = dereference_address(context, state, pointer, project)?;
        let length = match referent {
            ScalarType::Array { length, .. } => context.i64_type().const_int(length, false),
            ScalarType::RuntimeArray { .. } if super::aggregate_transfer::borrowed_extent_at(state, expression, pointer) =>
                state.aggregate.as_ref().and_then(|aggregate| aggregate.borrowed_extent)
                    .ok_or("missing sealed borrowed array count")?,
            _ => return Err("core.array_len lacks a checked array referent extent".into()),
        };
        return Ok(EmitValue::Basic(length.into()));
    }
    let declaration = if let Some(nodes) = state.body_call_nodes {
        nodes.module_address_declaration(place)
    } else {
        state.initializer_nodes.and_then(|nodes| nodes.module_address_declaration(argument))
    };
    let module_storage = declaration.and_then(|declaration| {
        match place {
            crate::ScalarPlace::Name { name, .. } => state.globals.get(name)
                .filter(|(global, _)| state.storage.get(name)
                    .is_none_or(|(slot, _)| *slot == global.as_pointer_value()))
                .map(|storage| (state.globals, storage)),
            crate::ScalarPlace::Field { field: ScalarFieldReference::Unresolved { name, .. }, .. } => {
                let project = state.project_names?;
                let module = project.scopes.get(*project.positions.get(&declaration.source)?)?;
                module.globals.get(name).map(|storage| (&module.globals, storage))
            }
            _ => None,
        }
    });
    if let Some((globals, (backing, ty))) = module_storage {
        match ty {
            ScalarType::Array { length, .. } =>
                return Ok(EmitValue::Basic(context.i64_type().const_int(*length, false).into())),
            ScalarType::RuntimeArray { .. } => {
                if let crate::ScalarPlace::Name { name, .. } = place {
                    check_module_array_available(state, name, backing.as_pointer_value())?;
                }
                let count = globals.runtime_extent(*backing)
                    .ok_or("core.array_len requires a live module runtime array with a paired extent")?;
                let pointer = state.builder.build_load(context.ptr_type(AddressSpace::default()),
                    backing.as_pointer_value(), "module_array_backing")
                    .map_err(builder_error)?.into_pointer_value();
                let absent = state.builder.build_is_null(pointer, "module_array_uninitialized")
                    .map_err(builder_error)?;
                super::emit_checked_place_guard(context, state, absent,
                    "module_array_extent_panic", "module_array_extent_continue")?;
                let length = state.builder.build_load(context.i64_type(), count.as_pointer_value(),
                    "module_array_extent").map_err(builder_error)?;
                return Ok(EmitValue::Basic(length));
            }
            _ => {}
        }
    }
    let crate::ScalarPlace::Name { name, .. } = place else {
        return Err("core.array_len lacks a prepared named array address".into());
    };
    if let Some(length) = super::projected_owner::named_array_extent(state, place)? {
        return Ok(EmitValue::Basic(length.into()));
    }
    if let Some(length) = super::local_callable::generated_fixed_extent(state, place) {
        return Ok(EmitValue::Basic(context.i64_type().const_int(length, false).into()));
    }
    let Some((storage, ty)) = state.storage.get(name) else {
        if let Some((_, ScalarType::Array { length, .. })) = state.globals.get(name) {
            return Ok(EmitValue::Basic(context.i64_type().const_int(*length, false).into()));
        }
        return Err("core.array_len has no prepared local array".into());
    };
    let length = match ty {
        ScalarType::Array { length, .. } => context.i64_type().const_int(*length, false),
        ScalarType::RuntimeArray { .. } => capture_local_runtime_extent(context, state, place, *storage, false)?
            .ok_or_else(|| "core.array_len requires the sealed extent of a local runtime allocation".to_owned())?,
        _ => return Err("core.array_len requires an array".into()),
    };
    Ok(EmitValue::Basic(length.into()))
}

fn check_module_array_available<'ctx>(
    state: &EmitState<'ctx, '_>, name: &str, backing: PointerValue<'ctx>,
) -> Result<(), String> {
    if state.initializer_nodes.is_some()
        && state.storage.get(name).is_some_and(|(slot, _)| *slot == backing)
        && state.runtime_array_owners.get(name) == Some(&false)
    {
        return Err("module array backing is unavailable after a move or release".into());
    }
    Ok(())
}

// Evidence produced only on a checked runtime construction's continuation.
// Neither the region capacity nor a forwarded extent manufactures it.
#[derive(Clone, Copy)]
pub(super) struct SignedRuntimeAddressDomain {
    pointer_bytes: u64,
    max_bytes: u64,
    scalar_element: Option<std::mem::Discriminant<ScalarType>>,
}

pub(super) fn signed_array_max_bytes(pointer_bytes: u64) -> Option<u64> {
    match pointer_bytes {
        4 => Some(i32::MAX as u64),
        8 => Some(i64::MAX as u64),
        _ => None,
    }
}

// Only these fieldless types have one canonical layout per exact kind,
// independent of recursive aggregate layout or a declaration's identity.
pub(super) fn ordinary_scalar_storage(ty: &ScalarType) -> bool {
    signed_runtime_scalar_element(ty).is_some()
}

#[derive(Clone, Copy)]
pub(super) struct PortableRuntimeAddressDomain(std::mem::Discriminant<ScalarType>);

impl PortableRuntimeAddressDomain {
    pub(super) fn for_construction(target: ScalarTargetLayout, element: &ScalarType) -> Option<Self> {
        (target == ScalarTargetLayout::WASM32).then_some(signed_runtime_scalar_element(element)?).map(Self)
    }

    pub(super) fn matches_consumer(self, target: ScalarTargetLayout, element: &ScalarType) -> bool {
        target == ScalarTargetLayout::WASM32 && Some(self.0) == signed_runtime_scalar_element(element)
    }
}

fn signed_runtime_scalar_element(ty: &ScalarType) -> Option<std::mem::Discriminant<ScalarType>> {
    matches!(ty, ScalarType::Bool | ScalarType::Char | ScalarType::I8 | ScalarType::I16
        | ScalarType::I32 | ScalarType::I64 | ScalarType::I128 | ScalarType::U8
        | ScalarType::U16 | ScalarType::U32 | ScalarType::U64 | ScalarType::U128
        | ScalarType::F32 | ScalarType::F64).then(|| std::mem::discriminant(ty))
}

impl SignedRuntimeAddressDomain {
    pub(super) fn for_construction(target: ScalarTargetLayout, element: &ScalarType) -> Result<Self, String> {
        let pointer_bytes = target.pointer_size;
        let max_bytes = signed_array_max_bytes(pointer_bytes)
            .ok_or("unsupported runtime-array pointer index width")?;
        Ok(Self { pointer_bytes, max_bytes, scalar_element: signed_runtime_scalar_element(element) })
    }

    // A known guarded literal uses an already-computed allocation size.
    // Out-of-domain or non-scalar literals keep their old path and gain no proof.
    pub(super) fn for_static_scalar(
        target: ScalarTargetLayout, element: &ScalarType, allocation_bytes: u64,
    ) -> Option<Self> {
        let domain = Self::for_construction(target, element).ok()?;
        (domain.scalar_element.is_some() && allocation_bytes <= domain.max_bytes).then_some(domain)
    }

    pub(super) fn for_closed_receiver(
        target: ScalarTargetLayout, receiver: &ScalarType, authority: Option<&(ScalarTargetLayout, ScalarType)>,
    ) -> Result<Option<Self>, String> {
        let Some((producer_layout, producer_element)) = authority else { return Ok(None); };
        let ScalarType::RuntimeArray { element, .. } = receiver else {
            return Err("signed private descriptor receiver is not a runtime array".into());
        };
        if *producer_layout != target || producer_element != element.as_ref() {
            return Err("signed private descriptor differs from its source element or target".into());
        }
        Self::for_construction(*producer_layout, producer_element).map(Some)
    }

    pub(super) fn max_bytes(self) -> u64 { self.max_bytes }

    pub(super) fn matches_consumer(self, target: ScalarTargetLayout, element: &ScalarType) -> bool {
        // None on both ends leaves the established non-scalar constructor
        // and index path unchanged; it grants no reusable layout identity.
        self.pointer_bytes == target.pointer_size && self.scalar_element == signed_runtime_scalar_element(element)
    }
}

pub(super) fn capture_local_runtime_extent<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    base: &crate::ScalarPlace,
    address: PointerValue<'ctx>,
    for_index: bool,
) -> Result<Option<inkwell::values::IntValue<'ctx>>, String> {
    let crate::ScalarPlace::Name { name, .. } = base else { return Ok(None) };
    let Some((storage, ty @ ScalarType::RuntimeArray { element, .. })) = state.storage.get(name) else {
        return Ok(None);
    };
    if let Some(extent) = ownership::guarded_array_extent(context, state, base, address, ty)? {
        return Ok(Some(extent));
    }
    capture_paired_runtime_extent(context, state, name, storage, element, address, for_index,
        || state.body_call_nodes.and_then(|nodes| nodes.lexical_place_declaration(base)))
}

pub(super) fn loaded_from_slot<'ctx>(value: PointerValue<'ctx>, slot: PointerValue<'ctx>) -> bool {
    value.as_instruction_value().is_some_and(|instruction|
        instruction.get_opcode() == inkwell::values::InstructionOpcode::Load
            && instruction.get_operand(0).and_then(|operand| operand.value()) == Some(slot.into()))
}

pub(super) fn capture_grouped_owning_extent<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    name: &str,
    declaration: wosy_syntax::ByteSpan,
    backing: PointerValue<'ctx>,
) -> Result<Option<inkwell::values::IntValue<'ctx>>, String> {
    let Some((storage, ScalarType::RuntimeArray { element, .. })) = state.storage.get(name) else {
        return Ok(None);
    };
    if (*storage != backing || state.runtime_array_allocations.get(name) != Some(&true))
        && !loaded_from_slot(backing, *storage) {
        return Err("grouped owning extent lost its paired backing".into());
    }
    capture_paired_runtime_extent(context, state, name, storage, element, backing, true, || Some(declaration))
}

fn capture_paired_runtime_extent<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    name: &str,
    storage: &PointerValue<'ctx>,
    element: &ScalarType,
    address: PointerValue<'ctx>,
    for_index: bool,
    exact_declaration: impl FnOnce() -> Option<wosy_syntax::ByteSpan>,
) -> Result<Option<inkwell::values::IntValue<'ctx>>, String> {
    let Some((declaration, extent, checked_extent)) = state.local_runtime_extents.get(storage) else {
        return Ok(None);
    };
    if for_index && !checked_extent {
        return Ok(None);
    }
    if exact_declaration() != Some(*declaration) {
        return Err("runtime-array index differs from its qualified local declaration".to_owned());
    }
    match extent {
        LocalRuntimeExtent::Construction { length, signed }
            if *storage == address && state.runtime_array_allocations.get(name) == Some(&true) =>
        {
            if for_index {
                let signed = signed.ok_or("indexed runtime construction lacks its signed address domain")?;
                if !signed.matches_consumer(state.target_layout, element) {
                    return Err("indexed runtime construction changed its signed address domain".into());
                }
            }
            Ok(Some(*length))
        }
        LocalRuntimeExtent::PortableConstruction { length, domain }
            if *storage == address && state.runtime_array_allocations.get(name) == Some(&true) =>
        {
            if !domain.matches_consumer(state.target_layout, element) {
                return Err("portable runtime extent changed its exact scalar storage".into());
            }
            Ok(Some(*length))
        }
        LocalRuntimeExtent::OrdinaryDescriptor { length, signed }
        | LocalRuntimeExtent::WidenedLiteral { length, signed }
            if *storage == address && state.runtime_array_allocations.get(name) == Some(&true) =>
        {
            if for_index && signed.is_some_and(|domain| !domain.matches_consumer(state.target_layout, element)) {
                return Err("ordinary runtime array descriptor changed its signed address domain".into());
            }
            Ok(Some(*length))
        }

        LocalRuntimeExtent::OwningFormal(length) if state.runtime_array_allocations.get(name) == Some(&false) => {
            // Extent observation uses the slot; address formation uses its exact
            // loaded backing. Only the sealed route enables the latter use.
            if (!for_index && *storage == address) || (for_index && loaded_from_slot(address, *storage)) {
                Ok(Some(*length))
            } else {
                Err("owning formal index lost its descriptor backing".into())
            }
        }
        LocalRuntimeExtent::SealedPhaseConstruction { length_slot, .. }
        | LocalRuntimeExtent::ManagedLengthSlot(length_slot)
            if state.runtime_array_allocations.get(name) == Some(&false)
                && state.runtime_array_lengths.get(name) == Some(length_slot) =>
            state.builder.build_load(context.i64_type(), *length_slot, "runtime_extent")
                .map(|length| Some(length.into_int_value())).map_err(builder_error),
        _ => Err("indexed runtime allocation lost its sealed extent identity".to_owned()),
    }
}

pub(super) fn check_release_index<'ctx>(
    state: &EmitState<'ctx, '_>,
    index: inkwell::values::IntValue<'ctx>,
    count: inkwell::values::IntValue<'ctx>,
) -> Result<(), String> {
    if index.get_zero_extended_constant().zip(count.get_zero_extended_constant())
        .is_some_and(|(index, count)| index < count)
    {
        return Ok(());
    }
    let access = state.project_names.and_then(|names| names.checked_access.as_ref())
        .ok_or_else(|| "index lacks its prepared release bounds helper".to_owned())?;
    emit_checked_access_call(state, &access.in_extent, &[index.into(), count.into()])
}

fn index_has_raw_root(state: &EmitState<'_, '_>, mut place: &crate::ScalarPlace) -> bool {
    loop {
        match place {
            crate::ScalarPlace::Field { base, .. } | crate::ScalarPlace::Index { base, .. } => place = base,
            crate::ScalarPlace::Name { .. } | crate::ScalarPlace::Contextual { .. } => return false,
            crate::ScalarPlace::Dereference { pointer, .. } => return match pointer.as_ref() {
                ScalarExpression::Name { name, .. } => state.storage.get(name).map(|(_, ty)| ty)
                    .or_else(|| state.globals.get(name).map(|(_, ty)| ty))
                    .is_some_and(|ty| matches!(ty, ScalarType::RawPointer(_))),
                ScalarExpression::Call { .. } => match state.prepared_call_output(pointer) {
                    Ok(Some(ty)) => matches!(ty, ScalarType::RawPointer(_)),
                    _ => false,
                },
                ScalarExpression::RawAddress { .. } => true,
                _ => false,
            },
        }
    }
}

pub(super) fn emit_place_index<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    index: &ScalarExpression,
    project: Option<ProjectCallScope<'_>>,
) -> Result<inkwell::values::IntValue<'ctx>, String> {
    Ok(take_basic(match project {
        Some(project) => emit_project_typed_expression(
            context, state, index, &ScalarType::U64, project.module, project.modules,
        )?,
        None => emit_typed_expression(context, state, index, &ScalarType::U64)?,
    })?.into_int_value())
}

fn fixed_array_element_pointer<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    ty: &ScalarType,
    base: PointerValue<'ctx>,
    index: inkwell::values::IntValue<'ctx>,
    checked: bool,
) -> Result<PointerValue<'ctx>, String> {
    if checked && state.require_release_checked_access {
        let (bytes, _) = allocation_layout(ty, state.layouts, state.target_layout)?;
        check_fixed_address_domain(state.target_layout, bytes)?;
    }
    let array = storage_type(context, ty, state.layouts, state.target_layout)?;
    fixed_array_storage_element_pointer(context, state, array, base, index)
}

pub(super) fn check_fixed_address_domain(target: ScalarTargetLayout, bytes: u64) -> Result<(), String> {
    let max_offset = signed_array_max_bytes(target.pointer_size)
        .ok_or("unsupported fixed-array pointer index width")?;
    if bytes > max_offset {
        return Err("fixed array exceeds the target's addressable index domain".to_owned());
    }
    Ok(())
}

pub(super) fn fixed_array_storage_element_pointer<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, array: BasicTypeEnum<'ctx>,
    base: PointerValue<'ctx>, index: inkwell::values::IntValue<'ctx>,
) -> Result<PointerValue<'ctx>, String> {
    // The release helper and domain checks consume the full language-level
    // selector; target-width conversion belongs only at address construction.
    let index = array_address_index(context, state, index)?;
    unsafe {
        state.builder.build_in_bounds_gep(
            array, base, &[context.i32_type().const_zero(), index], "array_element",
        )
    }
    .map_err(builder_error)
}

pub(super) fn array_address_index<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>,
    index: inkwell::values::IntValue<'ctx>,
) -> Result<inkwell::values::IntValue<'ctx>, String> {
    if state.target_layout == ScalarTargetLayout::WASM32
        && index.get_type().get_bit_width() > 32
    {
        state
            .builder
            .build_int_truncate(
                index,
                pointer_integer_type(context, state.target_layout),
                "array_address_index",
            )
            .map_err(builder_error)
    } else {
        Ok(index)
    }
}

pub(super) fn checked_value_field_element_pointer<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    ty: &ScalarType,
    base: PointerValue<'ctx>,
    index: &ScalarExpression,
    project: Option<ProjectCallScope<'_>>,
) -> Result<PointerValue<'ctx>, String> {
    let ScalarType::Array { length, .. } = ty else {
        return Err("array field has no fixed extent".to_owned());
    };
    let index = emit_place_index(context, state, index, project)?;
    let word = context.i64_type();
    // Preserve the logical index width through the standard-library contract.
    if !index.get_zero_extended_constant().is_some_and(|value| value < *length) {
        emit_authored_std_guard(state, CHECKED_IN_EXTENT,
            &[index.into(), word.const_int(*length, false).into()], &[word.into(), word.into()])?;
    }
    fixed_array_element_pointer(context, state, ty, base, index, true)
}

pub(super) fn checked_fixed_assignment_element_pointer<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    base: &ScalarPlace,
    index: &ScalarExpression,
    project: Option<ProjectCallScope<'_>>,
) -> Result<PointerValue<'ctx>, String> {
    let Some(ty @ ScalarType::Array { length, .. }) = qualified_projected_place_type(state, base, project)? else {
        return Err("checked fixed assignment requires a fixed array extent".to_owned());
    };
    let pointer = place_pointer(context, state, base, project)?;
    let index = emit_place_index(context, state, index, project)?;
    check_fixed_index(context, state, index, length, Some((
        "assignment_index_out_of_bounds", "assignment_index_panic", "assignment_index_continue",
    )))?;
    fixed_array_element_pointer(context, state, &ty, pointer, index, true)
}

pub(super) fn checked_ordinary_snapshot_element_pointer<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    ty: &ScalarType,
    pointer: PointerValue<'ctx>,
    length: u64,
    index: &ScalarExpression,
    project: Option<ProjectCallScope<'_>>,
) -> Result<PointerValue<'ctx>, String> {
    let index = emit_place_index(context, state, index, project)?;
    check_fixed_index(context, state, index, length, Some((
        "snapshot_index_out_of_bounds", "snapshot_index_panic", "snapshot_index_continue",
    )))?;
    fixed_array_element_pointer(context, state, ty, pointer, index, true)
}

pub(super) fn check_fixed_index<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    index: inkwell::values::IntValue<'ctx>,
    length: u64,
    legacy_guard_labels: Option<(&str, &str, &str)>,
) -> Result<(), String> {
    check_array_extent(context, state, index, context.i64_type().const_int(length, false), legacy_guard_labels)
}

pub(super) fn check_array_extent<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
    index: inkwell::values::IntValue<'ctx>, count: inkwell::values::IntValue<'ctx>,
    legacy_guard_labels: Option<(&str, &str, &str)>,
) -> Result<(), String> {
    if index.get_zero_extended_constant().zip(count.get_zero_extended_constant())
        .is_some_and(|(index, count)| index < count)
    { return Ok(()); }
    if state.project_names.and_then(|names| names.checked_access.as_ref()).is_some() {
        return check_release_index(state, index, count);
    }
    if state.require_release_checked_access {
        return Err("fixed-array index lacks its prepared release helper".to_owned());
    }
    if let Some((invalid_label, panic_label, continue_label)) = legacy_guard_labels {
        let invalid = state.builder.build_int_compare(
            IntPredicate::UGE, index, count, invalid_label,
        ).map_err(builder_error)?;
        emit_checked_place_guard(
            context, state, invalid, panic_label, continue_label,
        )?;
    }
    Ok(())
}

fn check_release_fixed_index<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, array: &ScalarType,
    index: inkwell::values::IntValue<'ctx>, length: u64,
) -> Result<(), String> {
    let (bytes, _) = allocation_layout(array, state.layouts, state.target_layout)?;
    let bits = u32::try_from(state.target_layout.pointer_size).ok().and_then(|size| size.checked_mul(8))
        .ok_or("unsupported fixed-array pointer width")?;
    let max_offset = (1u64.checked_shl(bits.checked_sub(1).ok_or("zero pointer width")?)
        .ok_or("unsupported fixed-array pointer width")?) - 1;
    if bytes > max_offset {
        return Err("fixed array exceeds the target's addressable index domain".into());
    }
    if index.get_zero_extended_constant().is_some_and(|index| index < length) {
        return Ok(());
    }
    let access = state.project_names.and_then(|names| names.checked_access.as_ref())
        .ok_or_else(|| "fixed index lacks its prepared release bounds helper".to_owned())?;
    emit_checked_access_call(state, &access.in_extent, &[index.into(), context.i64_type().const_int(length, false).into()])
}

pub(super) fn byte_layout_field_pointer<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    base: PointerValue<'ctx>,
    offset: u64,
    name: &str,
) -> Result<PointerValue<'ctx>, String> {
    let byte = context.i8_type();
    let index = if offset <= i8::MAX as u64 {
        byte.const_int(offset, false)
    } else {
        let index = pointer_integer_type(context, state.target_layout);
        let width = index.get_bit_width();
        if width <= u64::BITS && offset >> (width - 1) != 0 {
            return Err("LLVM struct field byte offset exceeds target index range".to_owned());
        }
        index.const_int(offset, false)
    };
    unsafe { state.builder.build_in_bounds_gep(byte, base, &[index], name) }
        .map_err(builder_error)
}

fn materialized_field_offset(
    state: &EmitState<'_, '_>, field: &crate::scalar::ScalarStructField,
) -> Result<u64, String> {
    let layout = state.layouts.field(&field.id)
        .ok_or_else(|| format!("LLVM struct field {} has no valid layout", field.id.index))?;
    // An erased array field has no bytes in the ordinary aggregate. Closed
    // owner/descriptor routes handle the backing instead of this raw address.
    if matches!(field.ty, ScalarType::RuntimeArray { .. })
        && layout.layout.as_ref().is_none_or(|stored| stored.size == 0)
    {
        return Err("erased runtime array field requires a prepared ownership route".into());
    }
    layout.offset.ok_or_else(|| format!("LLVM struct field {} has no valid offset", field.id.index))
}

pub(super) fn resolved_field_pointer<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    base: PointerValue<'ctx>,
    field: &crate::ScalarStructFieldId,
) -> Result<PointerValue<'ctx>, String> {
    let structure = structure(state.structs, field.structure.clone())?;
    let resolved = structure
        .fields
        .get(field.index)
        .filter(|candidate| candidate.id == *field)
        .ok_or_else(|| format!("unknown LLVM struct field {}", field.index))?;
    let offset = materialized_field_offset(state, resolved)?;
    byte_layout_field_pointer(context, state, base, offset, resolved.name.as_str())
}

pub(super) fn emit_place_value<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    place: &crate::ScalarPlace,
) -> Result<EmitValue<'ctx>, String> {
    emit_place_value_in_project(context, state, place, None)
}

pub(super) fn emit_place_value_in_project<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    place: &crate::ScalarPlace,
    project: Option<ProjectCallScope<'_>>,
) -> Result<EmitValue<'ctx>, String> {
    if let Some(storage) = namespace_place_storage(state, place, project) {
        let (global, ty) = storage?;
        if ty == ScalarType::Unit {
            return Ok(EmitValue::Unit);
        }
        let pointer = global.ok_or_else(|| "qualified module place has no LLVM storage".to_owned())?.as_pointer_value();
        return load_place_value(context, state, pointer, &ty);
    }
    let pointer = place_pointer(context, state, place, project)?;
    if let Some(field) = super::packed_bits::PackedField::of_place(state, place) {
        return field.load(context, state, pointer);
    }
    let ty = match place {
        crate::ScalarPlace::Contextual { ty, .. } => ty.clone(),
        crate::ScalarPlace::Field { field, .. } => {
            let ScalarFieldReference::Resolved(field) = field else {
                return Err("unresolved LLVM struct field".to_owned());
            };
            structure(state.structs, field.structure.clone())?
                .fields
                .get(field.index)
                .filter(|candidate| candidate.id == *field)
                .ok_or_else(|| format!("unknown LLVM struct field {}", field.index))?
                .ty
                .clone()
        }
        crate::ScalarPlace::Name { name, .. } => state
            .storage
            .get(name)
            .map(|(_, ty)| ty.clone())
            .or_else(|| state.globals.get(name).map(|(_, ty)| ty.clone()))
            .ok_or_else(|| format!("unknown LLVM place {name}"))?,
        crate::ScalarPlace::Dereference { pointer, .. } => {
            pointer_target_type(state, pointer, project)
                .ok_or_else(|| "unknown LLVM dereference target type".to_owned())?
        }
        crate::ScalarPlace::Index { .. } => qualified_projected_place_type(state, place, project)?
            .ok_or_else(|| "unknown LLVM indexed place type".to_owned())?,
    };
    let value = load_place_value(context, state, pointer, &ty)?;
    super::aggregate_transfer::retire_projected_checked_immediate(context, state, place)?;
    Ok(value)
}

pub(super) fn uses_address_value(
    ty: &ScalarType,
    layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
) -> bool {
    matches!(ty, ScalarType::Struct(_) | ScalarType::Array { .. })
        || matches!(ty, ScalarType::Enum(id) if layouts.enumeration(id)
            .is_some_and(|entry| entry.layout.size != 4 || entry.layout.alignment != 4))
}

pub(super) fn load_place_value<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    pointer: PointerValue<'ctx>,
    ty: &ScalarType,
) -> Result<EmitValue<'ctx>, String> {
    if *ty == ScalarType::Unit {
        return Ok(EmitValue::Unit);
    }
    if uses_address_value(ty, state.layouts) {
        return Ok(EmitValue::Basic(pointer.into()));
    }
    Ok(EmitValue::Basic(
        state
            .builder
            .build_load(
                basic_type(context, ty, state.target_layout)?,
                pointer,
                "place",
            )
            .map_err(builder_error)?,
    ))
}

pub(super) fn struct_member_place<'ctx, 'module>(
    state: &EmitState<'ctx, 'module>,
    receiver: &str,
    name: &str,
) -> Result<Option<crate::ScalarPlace>, String> {
    let ty = state
        .storage
        .get(receiver)
        .map(|(_, ty)| ty)
        .or_else(|| state.globals.get(receiver).map(|(_, ty)| ty));
    let Some(ScalarType::Struct(id)) = ty else {
        return Ok(None);
    };
    let field = structure(state.structs, id.clone())?
        .fields
        .iter()
        .find(|field| field.name == name)
        .ok_or_else(|| format!("unknown LLVM struct field {name}"))?;
    Ok(Some(crate::ScalarPlace::Field {
        base: Box::new(crate::ScalarPlace::Name {
            name: receiver.to_owned(),
            span: wosy_syntax::ByteSpan::new(0, 0),
        }),
        field: ScalarFieldReference::Resolved(field.id.clone()),
        span: wosy_syntax::ByteSpan::new(0, 0),
    }))
}

fn ordinary_aggregate_failure<'ctx, 'a>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>,
    members: impl Iterator<Item = &'a ScalarExpression>,
    label: &str,
) -> Result<Option<inkwell::basic_block::BasicBlock<'ctx>>, String> {
    if !state.aggregate.as_ref().is_some_and(|aggregate|
        !aggregate.plan().ordinary_fallible_allocating_expressions.is_empty())
    { return Ok(None); }
    let mut members = members;
    if !members.any(|member|
        super::aggregate_transfer::ordinary_fallible_allocation_expression_at(state, member))
    { return Ok(None); }
    let parent = state.builder.get_insert_block().and_then(|block| block.get_parent())
        .ok_or("missing ordinary aggregate literal function")?;
    Ok(Some(context.append_basic_block(parent, label)))
}

fn emit_ordinary_aggregate_member<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>,
    member: &ScalarExpression, ty: &ScalarType, path: ExpressionPath<'_>,
    failure: inkwell::basic_block::BasicBlock<'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    if super::aggregate_transfer::ordinary_fallible_allocation_expression_at(state, member) {
        let (value, _) = super::expression::emit_fallible_numeric_to(context, state, member, ty, path, failure)?;
        return Ok(EmitValue::Basic(value));
    }
    match (path, member) {
        (ExpressionPath::Project { module, modules },
            ScalarExpression::Call { .. } | ScalarExpression::If { .. } | ScalarExpression::Binary { .. }) =>
            emit_project_typed_expression(context, state, member, ty, module, modules),
        _ => emit_typed_expression(context, state, member, ty),
    }
}

fn finish_ordinary_aggregate_fields<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
    failure: inkwell::basic_block::BasicBlock<'ctx>,
) -> Result<(), String> {
    let success = state.builder.get_insert_block().ok_or("missing successful ordinary aggregate members")?;
    state.builder.position_at_end(failure);
    super::expression::emit_terminal_system_panic(context, state)?;
    state.builder.position_at_end(success);
    Ok(())
}

pub(super) fn stage_ordinary_array_elements<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>,
    elements: &[ScalarExpression], element: &ScalarType, path: ExpressionPath<'_>,
) -> Result<Option<std::vec::IntoIter<EmitValue<'ctx>>>, String> {
    let failure = ordinary_aggregate_failure(context, state, elements.iter(), "ordinary.array_allocation_absent")?;
    let Some(failure) = failure else { return Ok(None) };
    let values = elements.iter().map(|value| emit_ordinary_aggregate_member(context, state, value, element, path, failure))
        .collect::<Result<Vec<_>, _>>()?;
    finish_ordinary_aggregate_fields(context, state, failure)?;
    Ok(Some(values.into_iter()))
}

pub(super) fn emit_enum_constructor<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    resolved: &crate::scalar::ScalarEnumConstructor,
    arguments: &[ScalarExpression],
    mut emit: impl FnMut(&mut EmitState<'ctx, 'module>, &ScalarExpression, &ScalarType)
        -> Result<EmitValue<'ctx>, String>,
) -> Result<EmitValue<'ctx>, String> {
    let shape = state.layouts.enumeration(&resolved.enumeration)
        .ok_or("enum constructor lacks a target layout")?;
    let offsets = shape.variant_fields.get(resolved.tag as usize)
        .ok_or("enum constructor variant is outside its layout")?;
    if offsets.len() != arguments.len() || offsets.len() != resolved.payload.len() {
        return Err("enum constructor payload does not match its target layout".into());
    }
    let tag = context.i32_type().const_int(u64::from(resolved.tag), false);
    if shape.layout.size == 4 && shape.layout.alignment == 4 {
        // A variant can contain zero-byte fields. They contribute no bits to
        // the tag-only value, but their expressions still execute in order.
        for (argument, payload) in arguments.iter().zip(&resolved.payload) {
            emit(state, argument, payload)?;
        }
        return Ok(EmitValue::Basic(tag.into()));
    }
    let offsets = offsets.clone();
    let ty = ScalarType::Enum(resolved.enumeration.clone());
    let (storage, alignment) = storage_type_and_alignment(context, &ty, state.layouts, state.target_layout)?;
    let destination = entry_alloca(state, storage, "enum_variant")?;
    align_storage_alloca(destination, alignment)?;
    state.builder.build_store(destination, storage.const_zero()).map_err(builder_error)?;
    state.builder.build_store(destination, tag).map_err(builder_error)?;
    for ((argument, payload), offset) in arguments.iter().zip(&resolved.payload).zip(offsets) {
        let value = emit(state, argument, payload)?;
        if !super::expression_delivers_capture_root(argument) {
            super::capture_transport_value(context, state, value.clone(), payload, super::CaptureTransport::Hold)?;
        }
        let pointer = byte_layout_field_pointer(context, state, destination, offset, "enum_field")?;
        store_value(context, state, pointer, payload, value)?;
    }
    Ok(EmitValue::Basic(destination.into()))
}

pub(super) fn emit_struct_literal<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expected: &crate::ScalarType,
    expression: &ScalarExpression,
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    let ScalarExpression::StructLiteral { fields, .. } = expression else {
        return Err("expected struct literal".into());
    };
    let crate::ScalarType::Struct(id) = expected else {
        return Err("struct literal requires a resolved struct type".to_owned());
    };
    let (storage, alignment) = storage_type_and_alignment(
        context, expected, state.layouts, state.target_layout,
    )?;
    let direct_record = state.aggregate.as_ref().is_some_and(|frame| matches!(
        frame.plan().fixed_view_backing, Some(crate::scalar::FixedViewBacking::Origin { record, .. })
            if state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(expression)) == Some(record),
    ));
    let destination = if direct_record {
        super::aggregate_transfer::fixed_view_result_destination(state)?
    } else {
        let destination = entry_alloca(state, storage, "struct_literal")?;
        align_storage_alloca(destination, alignment)?;
        destination
    };
    if state.aggregate.as_ref().is_some_and(|aggregate| {
        let roots = &aggregate.plan().ordinary_fallible_inline_roots;
        !roots.is_empty() && state.body_call_nodes
            .and_then(|nodes| nodes.expression_ordinal(expression))
            .is_some_and(|ordinal| roots.contains(&ordinal))
    }) {
        let parent = state.builder.get_insert_block().and_then(|block| block.get_parent())
            .ok_or("missing ordinary aggregate literal function")?;
        let failure = context.append_basic_block(parent, "ordinary.struct_allocation_absent");
        let values = stage_inline_fields(state, id, fields, &mut |state, member, ty|
            emit_ordinary_aggregate_member(context, state, member, ty, path, failure))?;
        finish_ordinary_aggregate_fields(context, state, failure)?;
        write_guarded_inline(context, state, values, destination)?;
        return Ok(EmitValue::Basic(destination.into()));
    }
    let failure = ordinary_aggregate_failure(context, state, fields.iter().map(|field| &field.value),
        "ordinary.struct_allocation_absent")?;
    let values = if let Some(failure) = failure {
        let values = prepare_struct_literal_with(context, state, id, fields, path, |state, field, ty|
            emit_ordinary_aggregate_member(context, state, field, ty, path, failure))?;
        finish_ordinary_aggregate_fields(context, state, failure)?;
        values
    } else {
        prepare_struct_literal_with(context, state, id, fields, path, |state, field, ty| match path {
            ExpressionPath::Single => emit_typed_expression(context, state, field, ty),
            ExpressionPath::Project { module, modules } => emit_project_typed_expression(context, state, field, ty, module, modules),
        })?
    };
    write_struct_literal(context, state, values, destination)?;
    Ok(EmitValue::Basic(destination.into()))
}

/// Materialize fields directly into a caller-owned object chosen before initialization.
pub(super) fn emit_struct_literal_at<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expected: &crate::ScalarType,
    fields: &[crate::ScalarStructLiteralField],
    path: ExpressionPath<'_>,
    destination: PointerValue<'ctx>,
) -> Result<(), String> {
    let ScalarType::Struct(id) = expected else { return Err("struct literal requires a resolved struct type".into()); };
    let prepared = prepare_struct_literal_with(context, state, id, fields, path, |state, field, ty| match path {
        ExpressionPath::Single => emit_typed_expression(context, state, field, ty),
        ExpressionPath::Project { module, modules } => emit_project_typed_expression(context, state, field, ty, module, modules),
    })?;
    write_struct_literal(context, state, prepared, destination)
}

pub(super) struct PreparedStructLiteral<'ctx, 'module> {
    structure: &'module ScalarStruct,
    values: BTreeMap<&'module str, (&'module crate::scalar::ScalarStructField, Option<PreparedStructMember<'ctx>>)>,
    region_fields: BTreeMap<&'module str, PointerValue<'ctx>>,
}

enum PreparedStructMember<'ctx> {
    Value(EmitValue<'ctx>),
    ProjectedOwner,
}

pub(super) fn prepare_struct_literal<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    id: &crate::ScalarStructId,
    fields: &[crate::ScalarStructLiteralField],
) -> Result<PreparedStructLiteral<'ctx, 'module>, String> {
    prepare_struct_literal_with(context, state, id, fields, ExpressionPath::Single, |state, value, ty|
        emit_typed_expression(context, state, value, ty))
}

pub(super) fn prepare_struct_literal_with<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    id: &crate::ScalarStructId,
    fields: &[crate::ScalarStructLiteralField],
    path: ExpressionPath<'_>,
    mut emit_field: impl FnMut(&mut EmitState<'ctx, 'module>, &ScalarExpression, &ScalarType) -> Result<EmitValue<'ctx>, String>,
) -> Result<PreparedStructLiteral<'ctx, 'module>, String> {
    let structure = structure(state.structs, id.clone())?;
    let mut values = BTreeMap::new();
    let mut region_fields = BTreeMap::new();
    for field in &structure.fields {
        values.entry(field.name.as_str()).or_insert((field, None));
    }
    for field in fields {
        let (declared, value) = values
            .get_mut(field.name.as_str())
            .expect("validated struct field");
        let ty = &declared.ty;
        let projected = super::projected_owner::literal_member(state, &declared.id, &field.value)?;
        if projected {
            // The selected private projected-member path captures its exact lexical owner during evaluation.
            emit_field(state, &field.value, ty)?;
            *value = Some(PreparedStructMember::ProjectedOwner);
            continue;
        }
        let member = if let Some(allocator) = &field.allocator {
            let selected = super::ownership::select_array_allocator(state, Some(allocator))?;
            if let Some(owner) = selected.and_then(super::ownership::ArrayAllocatorSelection::region_owner) {
                region_fields.insert(declared.name.as_str(), owner);
            }
            super::expression::emit_contextual_runtime_array_for(
                context, state, &field.value, ty, path, selected,
            )?
        } else {
            emit_field(state, &field.value, ty)?
        };
        if !super::expression_delivers_capture_root(&field.value) {
            super::capture_transport_value(context, state, member.clone(), ty, super::CaptureTransport::Hold)?;
        }
        *value = Some(PreparedStructMember::Value(member));
        // Moving an erased allocation into a record transfers the backing
        // allocation and the selected release policy.
        if matches!(ty, ScalarType::RuntimeArray { .. }) {
            if let ScalarExpression::Name { name, .. } = &field.value {
                if let Some((slot, source_type)) = state.storage.get(name).cloned() {
                    if matches!(source_type, ScalarType::RuntimeArray { .. })
                        && state.runtime_array_owners.get(name) == Some(&true)
                    {
                        if let Some(index) = state.storage.region_members.iter().position(|(member, _, _)| *member == slot) {
                            let (_, owner, _) = state.storage.region_members.remove(index);
                            region_fields.insert(declared.name.as_str(), owner);
                        }
                        state.builder.build_store(slot, super::runtime_array::descriptor_type(context).const_zero()).map_err(builder_error)?;
                        state.runtime_array_owners.insert(name.clone(), false);
                    }
                }
            }
        }
    }
    Ok(PreparedStructLiteral { structure, values, region_fields })
}

pub(super) fn write_struct_literal<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    prepared: PreparedStructLiteral<'ctx, 'module>,
    destination: PointerValue<'ctx>,
) -> Result<(), String> {
    let PreparedStructLiteral { structure, mut values, mut region_fields } = prepared;
    if let Some(backing) = &structure.bit_backing {
        let zero = integer_type(context, backing)?.const_zero();
        state.builder.build_store(destination, zero).map_err(builder_error)?;
    }
    for field in &structure.fields {
        let member = values.get_mut(field.name.as_str()).and_then(|(_, value)| value.take())
            .ok_or_else(|| format!("missing LLVM struct literal field {}", field.name))?;
        // A selected runtime field has a private pair slot, not bytes in the
        // nominal aggregate. Other physical fields use their ordinary layout.
        let PreparedStructMember::Value(value) = member else { continue; };
        if let Some(packed) = super::packed_bits::PackedField::of(state, &field.id) {
            packed.store(context, state, destination, value)?;
            continue;
        }
        let offset = materialized_field_offset(state, field)?;
        let pointer =
            byte_layout_field_pointer(context, state, destination, offset, field.name.as_str())?;
        store_value(context, state, pointer, &field.ty, value)?;
        state.storage.rebase_region_subplaces(pointer, destination, offset)?;
        if let Some(owner) = region_fields.remove(field.name.as_str()) {
            state.storage.region_subplaces.push((destination, offset, owner, field.ty.clone()));
        }
    }
    Ok(())
}

/// A closed scalar factory has no environment or checked-owner sidecar.
pub(super) fn prepared_generated_scalar_factory<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, binding: &crate::ScalarBinding,
    element: &ScalarType,
) -> Result<FunctionValue<'ctx>, String> {
    let ScalarExpression::GeneratedArray { factory, count, .. } = &binding.value
        else { return Err("missing generated array expression".into()); };
    let nodes = state.body_call_nodes.ok_or("generated array requires a prepared lexical owner")?;
    if !state.prepared_render || nodes.binding_position(binding).is_none()
        || binding.receivers.len() != 1 || binding.fallible_assignment.is_some() || binding.is_allocation
        || nodes.checked_expression_type(&binding.value) != Some(&binding.declared_type)
        || nodes.checked_expression_type(count) != Some(&ScalarType::U64)
    {
        return Err("generated array changed its prepared owner or extent".into());
    }
    let name = state.closed_local_scalar_callable_symbol(factory)
        .ok_or("generated array requires an authored closed scalar factory")?;
    let signature = state.signatures.get(name).ok_or("missing generated array factory signature")?;
    if nodes.checked_expression_type(factory) != Some(signature)
        || !matches!(signature, ScalarType::Callable { parameters, outputs }
            if parameters.as_slice() == [ScalarType::U64]
                && matches!(outputs.outputs.as_slice(), [crate::ScalarOutput { ty, .. }] if ty == element))
        || state.dynamic_owner_outputs.get(name).is_some_and(|outputs| !outputs.is_empty())
    {
        return Err("generated array factory changed its prepared scalar ABI".into());
    }
    let callee = *state.functions.get(name).ok_or("missing generated array factory")?;
    if callee.get_type() != function_type(context, signature, state.target_layout)? {
        return Err("generated array factory changed its LLVM ABI".into());
    }
    Ok(callee)
}

pub(super) fn emit_generated_fixed_scalar_array<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>, binding: &crate::ScalarBinding,
) -> Result<EmitValue<'ctx>, String> {
    let ScalarExpression::GeneratedArray { count, .. } = &binding.value
        else { return Err("missing generated array expression".into()); };
    let ScalarType::Array { element, length, .. } = &binding.declared_type
        else { return Err("generated array requires fixed storage".into()); };
    if !matches!(count.as_ref(), ScalarExpression::Integer { value, .. } if u64::try_from(value).ok() == Some(*length)) {
        return Err("generated array changed its prepared fixed extent".into());
    }
    let callee = prepared_generated_scalar_factory(context, state, binding, element)?;
    let (bytes, _) = allocation_layout(&binding.declared_type, state.layouts, state.target_layout)?;
    check_fixed_address_domain(state.target_layout, bytes)?;
    let (storage, alignment) = storage_type_and_alignment(
        context, &binding.declared_type, state.layouts, state.target_layout,
    )?;
    let destination = entry_alloca(state, storage, "generated_array")?;
    align_storage_alloca(destination, alignment)?;
    if *length == 0 {
        return Ok(EmitValue::Basic(destination.into()));
    }
    let count = context.i64_type().const_int(*length, false);
    emit_generated_scalar_elements(context, state, callee, count, element,
        |state, index| fixed_array_storage_element_pointer(context, state, storage, destination, index))?;
    Ok(EmitValue::Basic(destination.into()))
}

pub(super) fn emit_generated_scalar_elements<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>, callee: FunctionValue<'ctx>,
    count: inkwell::values::IntValue<'ctx>, element: &ScalarType,
    mut element_slot: impl FnMut(&mut EmitState<'ctx, 'module>, inkwell::values::IntValue<'ctx>) -> Result<PointerValue<'ctx>, String>,
) -> Result<(), String> {
    emit_generated_elements(context, state, callee, count, |state, index, result| {
        let slot = element_slot(state, index)?;
        store_value(context, state, slot, element, EmitValue::Basic(result))
    })
}

pub(super) fn emit_generated_elements<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>, callee: FunctionValue<'ctx>,
    count: inkwell::values::IntValue<'ctx>,
    mut install: impl FnMut(&mut EmitState<'ctx, 'module>, inkwell::values::IntValue<'ctx>, BasicValueEnum<'ctx>) -> Result<(), String>,
) -> Result<(), String> {
    let entry = state.builder.get_insert_block().ok_or("missing generated array preheader")?;
    let parent = entry.get_parent().ok_or("missing generated array function")?;
    let body = context.append_basic_block(parent, "generated_array.body");
    let done = context.append_basic_block(parent, "generated_array.done");
    if count.get_zero_extended_constant().is_some_and(|count| count != 0) {
        state.builder.build_unconditional_branch(body).map_err(builder_error)?;
    } else {
        let nonempty = state.builder.build_int_compare(IntPredicate::NE, count,
            context.i64_type().const_zero(), "factory_nonempty").map_err(builder_error)?;
        state.builder.build_conditional_branch(nonempty, body, done).map_err(builder_error)?;
    }
    state.builder.position_at_end(body);
    let index = state.builder.build_phi(context.i64_type(), "factory_index").map_err(builder_error)?;
    index.add_incoming(&[(&context.i64_type().const_zero(), entry)]);
    let current = index.as_basic_value().into_int_value();
    let result = state.builder.build_call(callee, &[current.into()], "generated_value").map_err(builder_error)?
        .try_as_basic_value().basic().ok_or("generated factory returned no value")?;
    install(state, current, result)?;
    let next = state.builder.build_int_add(current, context.i64_type().const_int(1, false), "factory_next")
        .map_err(builder_error)?;
    let more = state.builder.build_int_compare(IntPredicate::ULT, next,
        count, "factory_more").map_err(builder_error)?;
    let latch = state.builder.get_insert_block().ok_or("missing generated array latch")?;
    index.add_incoming(&[(&next, latch)]);
    state.builder.build_conditional_branch(more, body, done).map_err(builder_error)?;
    state.builder.position_at_end(done);
    Ok(())
}

pub(super) fn emit_generated_runtime_elements<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>, callee: FunctionValue<'ctx>,
    count: inkwell::values::IntValue<'ctx>, element: &ScalarType, backing: PointerValue<'ctx>,
) -> Result<(), String> {
    let storage = storage_type(context, element, state.layouts, state.target_layout)?;
    emit_generated_scalar_elements(context, state, callee, count, element, |state, index| {
        // The ordinary signed allocator check used this same count before
        // passing the original backing. Only the induction indexes it here.
        let index = array_address_index(context, state, index)?;
        unsafe { state.builder.build_in_bounds_gep(storage, backing, &[index], "generated_array_cell") }
            .map_err(builder_error)
    })
}

pub(super) fn emit_array_literal<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expected: &ScalarType,
    elements: &[ScalarExpression],
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    emit_array_literal_for(context, state, expected, elements, path, None)
}

pub(super) fn emit_array_literal_for<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expected: &ScalarType,
    elements: &[ScalarExpression],
    path: ExpressionPath<'_>,
    allocator: Option<super::ownership::ArrayAllocatorSelection<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    if let ScalarType::RuntimeArray { element, .. } = expected {
        let extent = context.i64_type().const_int(elements.len() as u64, false);
        let (data, descriptor) = super::ownership::emit_array_binding_backing(context, state, element, extent, allocator)?;
        initialize_runtime_array_literal(context, state, data, element, elements, path)?;
        return Ok(EmitValue::Basic(descriptor.into()));
    }
    let ScalarType::Array {
        element, length, ..
    } = expected
    else {
        return Err("array literal requires a resolved fixed array type".to_owned());
    };
    if elements.len() as u64 != *length {
        return Err("array literal element count does not match fixed array length".to_owned());
    }
    let (storage, alignment) =
        storage_type_and_alignment(context, expected, state.layouts, state.target_layout)?;
    let destination = entry_alloca(state, storage, "array_literal")?;
    align_storage_alloca(destination, alignment)?;
    let mut staged = stage_ordinary_array_elements(context, state, elements, element, path)?;
    for (index, expression) in elements.iter().enumerate() {
        let pointer = literal_array_element_pointer(context, state, storage, destination, index)?;
        let value = match staged.as_mut() {
            Some(staged) => staged.next().expect("one staged value per array element"),
            None => emit_typed_expression(context, state, expression, element)?,
        };
        if !super::expression_delivers_capture_root(expression) {
            super::capture_transport_value(context, state, value.clone(), element, super::CaptureTransport::Hold)?;
        }
        store_value(context, state, pointer, element, value)?;
    }
    Ok(EmitValue::Basic(destination.into()))
}

fn literal_array_element_pointer<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, storage: BasicTypeEnum<'ctx>,
    destination: PointerValue<'ctx>, index: usize,
) -> Result<PointerValue<'ctx>, String> {
    // The callers authenticate the literal's element count against its fixed
    // layout, so this per-element index is statically in range.
    unsafe {
        state.builder.build_in_bounds_gep(
            storage, destination,
            &[context.i32_type().const_zero(), context.i32_type().const_int(index as u64, false)],
            "array_element",
        )
    }.map_err(builder_error)
}

pub(super) fn write_fixed_array_literal<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, ty: &ScalarType,
    values: Vec<EmitValue<'ctx>>, destination: PointerValue<'ctx>,
) -> Result<(), String> {
    let ScalarType::Array { element, length, .. } = ty else {
        return Err("guarded array literal requires a fixed layout".into());
    };
    if *length != values.len() as u64 { return Err("invalid guarded array element count".into()); }
    let storage = storage_type(context, ty, state.layouts, state.target_layout)?;
    for (index, value) in values.into_iter().enumerate() {
        let pointer = literal_array_element_pointer(context, state, storage, destination, index)?;
        store_value(context, state, pointer, element, value)?;
    }
    Ok(())
}

pub(super) struct GuardedInlineWrite<'ctx, 'module> {
    offset: u64,
    name: &'module str,
    ty: &'module ScalarType,
    value: GuardedInlineLeaf<'ctx>,
}

enum GuardedInlineLeaf<'ctx> {
    Scalar(EmitValue<'ctx>),
    FixedArray(Vec<EmitValue<'ctx>>),
}

pub(super) fn stage_inline_fields<'ctx, 'module: 'literal, 'literal>(
    state: &mut EmitState<'ctx, 'module>,
    root: &crate::ScalarStructId, fields: &'literal [crate::ScalarStructLiteralField],
    emit_leaf: &mut impl FnMut(&mut EmitState<'ctx, 'module>, &ScalarExpression, &ScalarType) -> Result<EmitValue<'ctx>, String>,
) -> Result<Vec<GuardedInlineWrite<'ctx, 'literal>>, String> {
    let nodes = state.body_call_nodes.ok_or("guarded inline literal lacks prepared fields")?;
    let layouts = state.layouts;
    let push_fields = |pending: &mut Vec<_>, id: &crate::ScalarStructId,
        fields: &'literal [crate::ScalarStructLiteralField], base: u64| -> Result<(), String> {
        for field in fields.iter().rev() {
            let member = nodes.literal_field(&field.value)
                .filter(|member| &member.structure == id).ok_or("inline literal lost exact field")?;
            let delta = layouts.field(member).and_then(|layout| layout.offset)
                .ok_or("inline literal lost field layout")?;
            let offset = base.checked_add(delta).ok_or("invalid inline field offset")?;
            let ty = nodes.checked_expression_type(&field.value).ok_or("missing inline member type")?;
            pending.push((offset, field.name.as_str(), ty, &field.value));
        }
        Ok(())
    };
    let mut pending = Vec::new();
    push_fields(&mut pending, root, fields, 0)?;
    let mut staged = Vec::new();
    while let Some((offset, name, ty, expression)) = pending.pop() {
        let value = match (ty, expression) {
            (ScalarType::Struct(id), ScalarExpression::StructLiteral { fields, .. }) => {
                push_fields(&mut pending, id, fields, offset)?;
                continue;
            }
            (ScalarType::Array { element, length, .. }, ScalarExpression::ArrayLiteral { elements, .. })
                if *length == elements.len() as u64 && crate::scalar::is_inline_ordinary_scalar(element) =>
                GuardedInlineLeaf::FixedArray(elements.iter().map(|value| emit_leaf(state, value, element))
                    .collect::<Result<Vec<_>, _>>()?),
            (ScalarType::Struct(_) | ScalarType::Array { .. }, ScalarExpression::Name { .. }) =>
                GuardedInlineLeaf::Scalar(emit_leaf(state, expression, ty)?),
            (ScalarType::Struct(_) | ScalarType::Array { .. }, _) =>
                return Err("invalid guarded inline layout".into()),
            _ => GuardedInlineLeaf::Scalar(emit_leaf(state, expression, ty)?),
        };
        staged.push(GuardedInlineWrite { offset, name, ty, value });
    }
    Ok(staged)
}

pub(super) fn write_guarded_inline<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    writes: Vec<GuardedInlineWrite<'ctx, '_>>, backing: PointerValue<'ctx>,
) -> Result<(), String> {
    for GuardedInlineWrite { offset, name, ty, value } in writes {
        let destination = if offset == 0 && name.is_empty() { backing }
            else { byte_layout_field_pointer(context, state, backing, offset, name)? };
        match value {
            GuardedInlineLeaf::Scalar(value) => store_value(context, state, destination, ty, value)?,
            GuardedInlineLeaf::FixedArray(values) => write_fixed_array_literal(context, state, ty, values, destination)?,
        }
    }
    Ok(())
}

pub(super) fn emit_fallible_array_literal<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expected: &ScalarType,
    elements: &[ScalarExpression],
    path: ExpressionPath<'_>,
    allocator: Option<super::ownership::ArrayAllocatorSelection<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    let ScalarType::RuntimeArray { element, .. } = expected else {
        return Err("fallible array literal has no runtime-array storage type".into());
    };
    let extent = context.i64_type().const_int(elements.len() as u64, false);
    let (data, descriptor) = super::ownership::emit_fallible_array_backing(
        context, state, element, extent, allocator,
    )?;
    let function = state.builder.get_insert_block().and_then(|block| block.get_parent())
        .ok_or("fallible array initialization outside a function")?;
    let write = context.append_basic_block(function, "array_initializer_reached");
    let end = context.append_basic_block(function, "array_attempt_join");
    let present = state.builder.build_is_not_null(data, "array_has_destination").map_err(builder_error)?;
    state.builder.build_conditional_branch(present, write, end).map_err(builder_error)?;
    state.builder.position_at_end(write);
    initialize_runtime_array_literal(context, state, data, element, elements, path)?;
    state.builder.build_unconditional_branch(end).map_err(builder_error)?;
    state.builder.position_at_end(end);
    Ok(EmitValue::Basic(descriptor.into()))
}

pub(super) fn initialize_runtime_array_literal<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    data: PointerValue<'ctx>,
    element: &ScalarType,
    elements: &[ScalarExpression],
    path: ExpressionPath<'_>,
) -> Result<(), String> {
    let storage = storage_type(context, element, state.layouts, state.target_layout)?;
    for (index, expression) in elements.iter().enumerate() {
        let place = unsafe {
            state.builder.build_in_bounds_gep(
                storage, data, &[pointer_integer_type(context, state.target_layout).const_int(index as u64, false)], "array_element",
            )
        }.map_err(builder_error)?;
        let value = match path {
            ExpressionPath::Single => emit_typed_expression(context, state, expression, element)?,
            ExpressionPath::Project { module, modules } =>
                emit_project_typed_expression(context, state, expression, element, module, modules)?,
        };
        if !super::expression_delivers_capture_root(expression) {
            super::capture_transport_value(context, state, value.clone(), element, super::CaptureTransport::Hold)?;
        }
        store_value(context, state, place, element, value)?;
    }
    Ok(())
}

pub(super) fn named_fixed_array_type(
    state: &EmitState<'_, '_>,
    name: &str,
) -> Option<ScalarType> {
    state.storage.get(name).map(|(_, ty)| ty)
        .or_else(|| state.globals.get(name).map(|(_, ty)| ty))
        .filter(|ty| matches!(ty, ScalarType::Array { .. }))
        .cloned()
}

pub(super) fn emit_fixed_array_widening<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    source: PointerValue<'ctx>,
    fixed_type: &ScalarType,
    allocator: Option<super::ownership::ArrayAllocatorSelection<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    let ScalarType::Array { element, length, .. } = fixed_type else {
        return Err("runtime array widening requires a fixed source type".into());
    };
    let extent = context.i64_type().const_int(*length, false);
    let (data, descriptor) = super::ownership::emit_array_binding_backing(context, state, element, extent, allocator)?;
    // Fixed contents follow element copy/move policy; source-level move validation
    // owns invalidation of a move-only binding. The new storage receives its bytes.
    copy_fixed_aggregate(context, state, data, source, fixed_type)?;
    runtime_array::clear_inline_owners(context, state, source, fixed_type)?;
    Ok(EmitValue::Basic(descriptor.into()))
}

pub(super) fn emit_typed_expression<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    expected: &ScalarType,
) -> Result<EmitValue<'ctx>, String> {
    if super::aggregate_transfer::fallible_allocation_expression_at(state, expression)
        || super::aggregate_transfer::ordinary_fallible_allocation_expression_at(state, expression)
    {
        return emit_contextual_numeric(context, state, expression, expected, ExpressionPath::Single);
    }
    match (expression, expected) {
        (ScalarExpression::Assignment(_), _) => {
            let value = emit_expression(context, state, expression)?;
            super::evaluate_scalar_assignment_output(context, state, expression, value)
        }
        (ScalarExpression::Match { .. }, _) => super::expression::emit_contextual_match(
            context, state, expression, expected, ExpressionPath::Single),
        (_, ScalarType::RuntimeArray { .. }) => super::expression::emit_contextual_runtime_array(
            context, state, expression, expected, ExpressionPath::Single),
        (ScalarExpression::If { .. } | ScalarExpression::Block(_), ty @ (ScalarType::Struct(_) | ScalarType::Callable { .. })) => {
            emit_contextual_aggregate(context, state, expression, ty, ExpressionPath::Single)
        }

        (ScalarExpression::Utf8 { value, .. }, ScalarType::Struct(_)) => {
            emit_utf8_literal(context, state, value, expected)
        }
        (ScalarExpression::StructLiteral { .. }, ScalarType::Struct(_)) => {
            emit_struct_literal(context, state, expected, expression, ExpressionPath::Single)
        }
        (ScalarExpression::ArrayLiteral { elements, .. }, ScalarType::Array { .. }) => {
            emit_array_literal(context, state, expected, elements, ExpressionPath::Single)
        }
        (
            ScalarExpression::Unary {
                operator, operand, ..
            },
            ty,
        ) if integer_width(ty).is_some() || *ty == ScalarType::Bool => {
            let value = take_basic(emit_typed_expression(context, state, operand, ty)?)?;
            emit_unary_value(state, operator, value)
        }
        (ScalarExpression::Integer { value, .. }, ty) if integer_width(ty).is_some() => Ok(
            EmitValue::Basic(integer_constant(context, ty, value)?.into()),
        ),
        (ScalarExpression::Binary { .. } | ScalarExpression::If { .. } | ScalarExpression::Block(_), ty)
            if integer_width(ty).is_some() =>
        {
            emit_contextual_numeric(context, state, expression, ty, ExpressionPath::Single)
        }
        (_, ScalarType::F32 | ScalarType::F64) => emit_contextual_numeric(
            context,
            state,
            expression,
            expected,
            ExpressionPath::Single,
        ),
        _ => emit_expression(context, state, expression),
    }
}

pub(super) fn emit_utf8_literal<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    value: &[u8],
    expected: &ScalarType,
) -> Result<EmitValue<'ctx>, String> {
    let ScalarType::Struct(id) = expected else {
        return Err("string literal requires a resolved std.utf8 struct".to_owned());
    };
    let structure = structure(state.structs, id.clone())?;
    if structure.fields.len() != 2
        || structure.fields[0].name != "data"
        || structure.fields[1].name != "length"
    {
        return Err("std.utf8 has an invalid field layout".to_owned());
    }
    let byte_type = context.i8_type();
    let literal_type =
        byte_type.array_type(u32::try_from(value.len()).map_err(|_| "utf8 literal is too large")?);
    let literal = state.module.add_global(
        literal_type,
        None,
        &format!("wosy_utf8_literal_{}", state.next_literal),
    );
    state.next_literal += 1;
    literal.set_linkage(Linkage::Private);
    literal.set_constant(true);
    let bytes = value
        .iter()
        .map(|byte| byte_type.const_int(u64::from(*byte), false))
        .collect::<Vec<_>>();
    literal.set_initializer(&byte_type.const_array(&bytes));
    let destination = entry_storage_alloca(context, state, expected, "utf8_literal")?;
    let data_offset = state
        .layouts
        .field(&structure.fields[0].id)
        .and_then(|result| result.offset)
        .ok_or_else(|| "std.utf8 data field has no valid offset".to_owned())?;
    let data = byte_layout_field_pointer(context, state, destination, data_offset, "data")?;
    let address = literal.as_pointer_value();
    state
        .builder
        .build_store(data, address)
        .map_err(builder_error)?;
    let length_offset = state
        .layouts
        .field(&structure.fields[1].id)
        .and_then(|result| result.offset)
        .ok_or_else(|| "std.utf8 length field has no valid offset".to_owned())?;
    let length = byte_layout_field_pointer(context, state, destination, length_offset, "length")?;
    state
        .builder
        .build_store(
            length,
            context.i64_type().const_int(value.len() as u64, false),
        )
        .map_err(builder_error)?;
    Ok(EmitValue::Basic(destination.into()))
}

pub(super) fn copy_fixed_aggregate<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    destination: PointerValue<'ctx>,
    source: PointerValue<'ctx>,
    ty: &ScalarType,
) -> Result<(), String> {
    let (size, _) = allocation_layout(ty, state.layouts, state.target_layout)?;
    if size == 0 {
        return Ok(());
    }
    if state.target_layout == ScalarTargetLayout::WASM32 {
        u32::try_from(size).map_err(|_| "fixed aggregate copy exceeds Wasm32 address space")?;
        let function = state
            .builder
            .get_insert_block()
            .and_then(|block| block.get_parent())
            .ok_or_else(|| "missing function for fixed aggregate copy".to_owned())?;
        if function
            .get_string_attribute(AttributeLoc::Function, "target-features")
            .is_none()
        {
            function.add_attribute(
                AttributeLoc::Function,
                context.create_string_attribute("target-features", "+bulk-memory"),
            );
        }
    }
    let size = pointer_integer_type(context, state.target_layout).const_int(size, false);
    state
        .builder
        .build_memmove(destination, 1, source, 1, size)
        .map_err(builder_error)
        .map(|_| ())
}

pub(super) fn store_value<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    destination: PointerValue<'ctx>,
    ty: &ScalarType,
    value: EmitValue<'ctx>,
) -> Result<(), String> {
    if *ty == ScalarType::Unit {
        return if matches!(value, EmitValue::Unit) {
            Ok(())
        } else {
            Err("expected unit for zero-byte storage".into())
        };
    }
    if matches!(ty, ScalarType::RuntimeArray { .. })
        && state.standard_runtime_array_pointer_slots.contains(&destination)
    {
        let pointer = take_basic(value)?;
        if !pointer.is_pointer_value() {
            return Err("runtime-array split slot requires a sealed standard backing".into());
        }
        return state.builder.build_store(destination, pointer).map_err(builder_error).map(|_| ());
    }
    if uses_address_value(ty, state.layouts) {
        let source = take_basic(value)?.into_pointer_value();
        copy_fixed_aggregate(context, state, destination, source, ty)?;
        if destination != source {
            state.storage.rebase_region_subplaces(source, destination, 0)?;
            if let ScalarType::Struct(id) = ty {
                if crate::scalar::allocator_protocol(structure(state.structs, id.clone())?)
                    .is_some_and(|protocol| matches!(protocol.release, crate::scalar::AllocatorReleaseMode::Region(_)))
                {
                    state.storage.bind_region_storage(source, destination);
                }
            }
            runtime_array::clear_inline_owners(context, state, source, ty)?;
        }
        Ok(())
    } else {
        state
            .builder
            .build_store(destination, take_basic(value)?)
            .map_err(builder_error)
            .map(|_| ())
    }
}

pub(super) fn take_basic(value: EmitValue<'_>) -> Result<BasicValueEnum<'_>, String> {
    match value {
        EmitValue::Basic(value) => Ok(value),
        EmitValue::Unit => Err("unit value used where a scalar value is required".into()),
        EmitValue::Aggregate { .. } => {
            Err("aggregate value used where a scalar value is required".into())
        }
    }
}

pub(super) fn build_aggregate<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    outputs: &crate::ScalarOutputSequence,
    values: Vec<EmitValue<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    let ty = authored_aggregate_type(context, outputs, state.target_layout, state.layouts)?;
    let mut aggregate = ty.const_zero();
    for (index, (output, value)) in outputs.outputs.iter().zip(values).enumerate() {
        let value = if output.ty == ScalarType::Unit {
            context.i8_type().const_zero().into()
        } else if uses_address_value(&output.ty, state.layouts) {
            let slot = take_basic(value)?.into_pointer_value();
            let layout = storage_type(context, &output.ty, state.layouts, state.target_layout)?;
            let bytes = state.builder.build_load(layout, slot, "inline_aggregate_output").map_err(builder_error)?;
            runtime_array::clear_inline_owners(context, state, slot, &output.ty)?;
            bytes
        } else {
            take_basic(value)?
        };
        aggregate = state.builder
            .build_insert_value(aggregate, value, index as u32, "output")
            .map_err(builder_error)?
            .into_struct_value();
    }
    Ok(EmitValue::Aggregate {
        value: aggregate,
        outputs: outputs
            .outputs
            .iter()
            .map(|output| output.ty.clone())
            .collect(),
    })
}

pub(super) fn build_aggregate_at<'ctx>(
    context: &'ctx Context,
    builder: &inkwell::builder::Builder<'ctx>,
    target: ScalarTargetLayout,
    outputs: &crate::ScalarOutputSequence,
    values: Vec<EmitValue<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    let ty = aggregate_type(context, outputs, target)?;
    let mut aggregate = ty.const_zero();
    for (index, (output, value)) in outputs.outputs.iter().zip(values).enumerate() {
        let value = if output.ty == ScalarType::Unit {
            context.i8_type().const_zero().into()
        } else {
            take_basic(value)?
        };
        aggregate = builder
            .build_insert_value(aggregate, value, index as u32, "output")
            .map_err(builder_error)?
            .into_struct_value();
    }
    Ok(EmitValue::Aggregate {
        value: aggregate,
        outputs: outputs
            .outputs
            .iter()
            .map(|output| output.ty.clone())
            .collect(),
    })
}

pub(super) fn extract_output<'ctx, 'module>(
    state: &mut EmitState<'ctx, 'module>,
    value: &EmitValue<'ctx>,
    position: usize,
) -> Result<EmitValue<'ctx>, String> {
    let (value, outputs) = match value {
        EmitValue::Unit => return Ok(EmitValue::Unit),
        EmitValue::Basic(value) => return Ok(EmitValue::Basic(*value)),
        EmitValue::Aggregate { value, outputs } => (*value, outputs),
    };
    let ty = outputs
        .get(position)
        .ok_or_else(|| "LLVM output position is out of range".to_owned())?;
    if *ty == ScalarType::Unit {
        return Ok(EmitValue::Unit);
    }
    let extracted = state.builder.build_extract_value(value, position as u32, "output")
        .map_err(builder_error)?;
    if uses_address_value(ty, state.layouts) && extracted.is_array_value() {
        let (_, alignment) = allocation_layout(ty, state.layouts, state.target_layout)?;
        let slot = entry_alloca(state, extracted.get_type(), "aggregate_output_storage")?;
        align_storage_alloca(slot, Some(alignment))?;
        state.builder.build_store(slot, extracted).map_err(builder_error)?;
        return Ok(EmitValue::Basic(slot.into()));
    }
    Ok(EmitValue::Basic(extracted.into()))
}

/// The array type and factory signature come from checked authored
/// occurrences. In particular, a runtime count supplies only one extent.
pub(super) fn emit_generated_array<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    ty: &ScalarType,
       factory: &ScalarExpression,
    count: &ScalarExpression,
    site: wosy_syntax::ByteSpan,
    path: ExpressionPath<'_>,
    allocator: Option<super::ownership::ArrayAllocatorSelection<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    emit_generated_array_attempt(context, state, ty, factory, count, site, path, allocator, false)
}

pub(super) fn emit_generated_array_attempt<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    ty: &ScalarType,
    factory: &ScalarExpression,
    count: &ScalarExpression,
    site: wosy_syntax::ByteSpan,
    path: ExpressionPath<'_>,
    allocator: Option<super::ownership::ArrayAllocatorSelection<'ctx>>,
    fallible: bool,
) -> Result<EmitValue<'ctx>, String> {
    emit_generated_array_storage(context, state, ty, factory, count, site, path, allocator, fallible, None)
}

pub(super) fn emit_generated_array_at<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    ty: &ScalarType,
    factory: &ScalarExpression,
    count: &ScalarExpression,
    site: wosy_syntax::ByteSpan,
    path: ExpressionPath<'_>,
    fixed_storage: PointerValue<'ctx>,
) -> Result<(), String> {
    emit_generated_array_storage(context, state, ty, factory, count, site, path, None, false, Some(fixed_storage)).map(|_| ())
}

fn emit_generated_array_storage<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    ty: &ScalarType,
    factory: &ScalarExpression,
    count: &ScalarExpression,
    site: wosy_syntax::ByteSpan,
    path: ExpressionPath<'_>,
    allocator: Option<super::ownership::ArrayAllocatorSelection<'ctx>>,
    fallible: bool,
    selected_storage: Option<PointerValue<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    let (element, fixed) = match ty {
        ScalarType::Array { element, .. } => (element.as_ref(), true),
        ScalarType::RuntimeArray { element, .. } => (element.as_ref(), false),
        _ => return Err("generated array lacks its checked array type".into()),
    };
    let signature = ScalarType::Callable {
        parameters: vec![ScalarType::U64],
        outputs: crate::ScalarOutputSequence {
            outputs: vec![crate::ScalarOutput { ty: element.clone(), span: site }],
            span: site,
        },
    };
    let factory_signature = &signature;
    let factory_value = match path {
        ExpressionPath::Single => emit_typed_expression(context, state, factory, factory_signature)?,
        ExpressionPath::Project { module, modules } => emit_project_typed_expression(
            context, state, factory, factory_signature, module, modules,
        )?,
    };
    // Own a snapshot across count evaluation and the whole loop. A count
    // expression may legitimately replace the author's callable binding.
    let factory_slot = entry_storage_alloca(context, state, factory_signature, "generated_factory")?;
    if !super::expression_delivers_capture_root(factory) {
        super::capture_transport_value(context, state, factory_value.clone(), factory_signature,
            super::CaptureTransport::Hold)?;
    }
    store_value(context, state, factory_slot, factory_signature, factory_value)?;
    let extent = take_basic(match path {
        ExpressionPath::Single => emit_typed_expression(context, state, count, &ScalarType::U64)?,
        ExpressionPath::Project { module, modules } => emit_project_typed_expression(
            context, state, count, &ScalarType::U64, module, modules,
        )?,
    })?.into_int_value();
    let (backing, array, live_extent) = if fixed {
        if fallible {
            return Err("fallible generated array lacks a runtime length descriptor".into());
        }
        let storage = match selected_storage {
            Some(storage) => storage,
            None => entry_storage_alloca(context, state, ty, "generated_array")?,
        };
        (storage, None, extent)
    } else if fallible {
        let (data, descriptor) = super::ownership::emit_fallible_array_backing(context, state, element, extent, allocator)?;
        let materialized = state.builder.build_is_not_null(data, "generated_storage_present").map_err(builder_error)?;
        let live_extent = state.builder.build_select(materialized, extent, context.i64_type().const_zero(),
            "generated_live_extent").map_err(builder_error)?.into_int_value();
        (data, Some(descriptor), live_extent)
    } else {
        let (data, descriptor) = super::ownership::emit_array_binding_backing(context, state, element, extent, allocator)?;
        (data, Some(descriptor), extent)
    };
    let origin = state.builder.get_insert_block()
        .ok_or("generated array initializer has no LLVM block")?;
    let function = origin.get_parent().ok_or("generated array initializer has no LLVM function")?;
    let test = context.append_basic_block(function, "generate_test");
    let body = context.append_basic_block(function, "generate_body");
    let end = context.append_basic_block(function, "generate_end");
    state.builder.build_unconditional_branch(test).map_err(builder_error)?;
    state.builder.position_at_end(test);
    let induction = state.builder.build_phi(context.i64_type(), "generate_index")
        .map_err(builder_error)?;
    induction.add_incoming(&[(&context.i64_type().const_zero(), origin)]);
    let index = induction.as_basic_value().into_int_value();
    let has_element = state.builder.build_int_compare(
        IntPredicate::ULT, index, live_extent, "generate_has_element",
    ).map_err(builder_error)?;
    state.builder.build_conditional_branch(has_element, body, end).map_err(builder_error)?;
    state.builder.position_at_end(body);
    let value = callable_value::invoke_factory_index(
        context, state, factory_slot, factory_signature, site, index,
    )?;
    let index_pointer = state.builder.build_int_cast(
        index, pointer_integer_type(context, state.target_layout), "generate_storage_index",
    ).map_err(builder_error)?;
    let location = if fixed {
        let backing_type = storage_type(context, ty, state.layouts, state.target_layout)?;
        // The fixed extent agrees by static type validation. No dynamic equality test.
        unsafe { state.builder.build_in_bounds_gep(backing_type, backing,
            &[context.i32_type().const_zero(), index_pointer], "generated_element") }
    } else {
        let element_type = storage_type(context, element, state.layouts, state.target_layout)?;
        // Allocation has already validated the single byte extent for the target.
        unsafe { state.builder.build_in_bounds_gep(element_type, backing,
            &[index_pointer], "generated_element") }
    }.map_err(builder_error)?;
    // Function return transfers ownership of the produced element to the array.
    store_value(context, state, location, element, value)?;
    let next = state.builder.build_int_add(
        index, context.i64_type().const_int(1, false), "generate_next",
    ).map_err(builder_error)?;
    let latch = state.builder.get_insert_block().ok_or("generated loop lost its latch")?;
    state.builder.build_unconditional_branch(test).map_err(builder_error)?;
    induction.add_incoming(&[(&next, latch)]);
    state.builder.position_at_end(end);
    let descriptor = state.builder.build_load(
        callable_descriptor_type(context), factory_slot, "retire_generated_factory",
    ).map_err(builder_error)?;
    super::capture_transport_value(context, state, EmitValue::Basic(descriptor),
        factory_signature, super::CaptureTransport::Release)?;
    if let Some(array) = array {
        Ok(EmitValue::Basic(array.into()))
    } else {
        Ok(EmitValue::Basic(backing.into()))
    }
}
