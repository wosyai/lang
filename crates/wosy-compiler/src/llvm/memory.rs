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

fn native_array_storage<'ctx>(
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
                native_array_storage(byte.into(), layout.size, layout.size)?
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
                    native_array_storage(byte.into(), layout.size, layout.size)?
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
                let storage = native_array_storage(element, length, bytes)?;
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
    place_pointer_with_fixed_policy(context, state, place, project, false)
}

fn place_pointer_with_fixed_policy<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    place: &crate::ScalarPlace,
    project: Option<ProjectCallScope<'_>>,
    checked_fixed: bool,
) -> Result<PointerValue<'ctx>, String> {
    if let Some(storage) = namespace_place_storage(state, place, project) {
        let global = storage?.0.ok_or("qualified module place has no LLVM storage")?;
        return global_object_address(state, global.as_pointer_value());
    }
    match place {
        crate::ScalarPlace::Name { name, .. } => {
            if let Some((global, _)) = state.globals.get(name).filter(|(global, _)|
                state.globals.2.contains(&global.as_pointer_value()))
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
            let pointer_value = take_basic(match project {
                Some(project) => emit_project_expression(
                    context,
                    state,
                    pointer,
                    project.module,
                    project.modules,
                )?,
                None => emit_expression(context, state, pointer)?,
            })?
            .into_pointer_value();
            pointer_target_type(state, pointer, project)
                .ok_or_else(|| "unknown LLVM dereference target type".to_owned())?;
            if dereference_requires_null_guard(state, pointer, project) {
                emit_checked_access_call(
                    state, CHECKED_NON_NULL, &[pointer_value.into()], &[pointer_value.get_type().into()],
                )?;
            }
            Ok(pointer_value)
        }
        crate::ScalarPlace::Field { base, field, .. } => {
            let base = place_pointer_with_fixed_policy(context, state, base, project, checked_fixed)?;
            let ScalarFieldReference::Resolved(field) = field else {
                return Err("unresolved LLVM struct field".to_owned());
            };
            resolved_field_pointer(context, state, base, field)
        }
        crate::ScalarPlace::Index { base, index, .. } => {
            let base_pointer = place_pointer_with_fixed_policy(context, state, base, project, checked_fixed)?;
            let base_type = qualified_projected_place_type(state, base, project)?
                .ok_or_else(|| "unknown LLVM indexed place type".to_owned())?;
            if let ScalarType::RawPointer(element) = base_type {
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
            let index = emit_place_index(context, state, index, project)?;
            if let ScalarType::RuntimeArray { element, .. } = base_type {
                let value = state.builder.build_load(
                    super::runtime_array::descriptor_type(context), base_pointer, "runtime_array",
                ).map_err(builder_error)?;
                let base_pointer = super::runtime_array::data(state.builder, value)?;
                let extent = super::runtime_array::extent(state.builder, value)?;
                let u64 = context.i64_type();
                emit_checked_access_call(state, CHECKED_IN_EXTENT,
                    &[index.into(), extent.into()], &[u64.into(), u64.into()])?;
                let index = if state.target_layout == ScalarTargetLayout::WASM32 {
                    state.builder.build_int_truncate(index, pointer_integer_type(context, state.target_layout), "array_address_index").map_err(builder_error)?
                } else { index };
                let element = storage_type(context, &element, state.layouts, state.target_layout)?;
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
            if checked_fixed {
                emit_fixed_array_policy(context, state, &base_type, index)?;
            }
            fixed_array_element_pointer(context, state, &base_type, base_pointer, index)
        }
    }
}

fn emit_place_index<'ctx>(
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
) -> Result<PointerValue<'ctx>, String> {
    let array = storage_type(context, ty, state.layouts, state.target_layout)?;
    let index = if state.target_layout == ScalarTargetLayout::WASM32
        && index.get_type().get_bit_width() > 32
    {
        state
            .builder
            .build_int_truncate(
                index,
                pointer_integer_type(context, state.target_layout),
                "array_address_index",
            )
            .map_err(builder_error)?
    } else {
        index
    };
    unsafe {
        state.builder.build_in_bounds_gep(
            array, base, &[context.i32_type().const_zero(), index], "array_element",
        )
    }
    .map_err(builder_error)
}

pub(super) fn checked_value_field_element_pointer<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    ty: &ScalarType,
    base: PointerValue<'ctx>,
    index: &ScalarExpression,
    project: Option<ProjectCallScope<'_>>,
) -> Result<PointerValue<'ctx>, String> {
    checked_fixed_element_pointer(context, state, ty, base, index, project)
}

pub(super) fn checked_fixed_assignment_element_pointer<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    base: &ScalarPlace,
    index: &ScalarExpression,
    project: Option<ProjectCallScope<'_>>,
) -> Result<PointerValue<'ctx>, String> {
    let Some(ty @ ScalarType::Array { .. }) = qualified_projected_place_type(state, base, project)? else {
        return Err("checked fixed assignment requires a fixed array extent".to_owned());
    };
    let pointer = place_pointer_with_fixed_policy(context, state, base, project, true)?;
    checked_fixed_element_pointer(context, state, &ty, pointer, index, project)
}

pub(super) fn checked_fixed_element_pointer<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    ty: &ScalarType,
    pointer: PointerValue<'ctx>,
    index: &ScalarExpression,
    project: Option<ProjectCallScope<'_>>,
) -> Result<PointerValue<'ctx>, String> {
    let index = emit_place_index(context, state, index, project)?;
    emit_fixed_array_policy(context, state, ty, index)?;
    fixed_array_element_pointer(context, state, ty, pointer, index)
}

fn emit_fixed_array_policy<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    ty: &ScalarType,
    index: inkwell::values::IntValue<'ctx>,
) -> Result<(), String> {
    let ScalarType::Array { length, .. } = ty else {
        return Err("checked fixed address requires a fixed array extent".to_owned());
    };
    let word = context.i64_type();
    // Preserve the authored policy, including project patches. The
    // selected helper sees the actual extent and the full logical index
    // before any pointer-width truncation. LLVM may inline its body.
    emit_checked_access_call(state, CHECKED_IN_EXTENT,
        &[index.into(), word.const_int(*length, false).into()], &[word.into(), word.into()])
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
    let offset = state
        .layouts
        .field(field)
        .and_then(|result| result.offset)
        .ok_or_else(|| format!("LLVM struct field {} has no valid offset", field.index))?;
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
    emit_place_value_with_fixed_policy(context, state, place, project, false)
}

pub(super) fn emit_indexed_place_value<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    place: &crate::ScalarPlace,
    project: Option<ProjectCallScope<'_>>,
) -> Result<EmitValue<'ctx>, String> {
    emit_place_value_with_fixed_policy(context, state, place, project, true)
}

fn emit_place_value_with_fixed_policy<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    place: &crate::ScalarPlace,
    project: Option<ProjectCallScope<'_>>,
    checked_fixed: bool,
) -> Result<EmitValue<'ctx>, String> {
    if let Some(storage) = namespace_place_storage(state, place, project) {
        let (global, ty) = storage?;
        if ty == ScalarType::Unit {
            return Ok(EmitValue::Unit);
        }
        let pointer = global.ok_or_else(|| "qualified module place has no LLVM storage".to_owned())?.as_pointer_value();
        return load_place_value(context, state, pointer, &ty);
    }
    let pointer = place_pointer_with_fixed_policy(context, state, place, project, checked_fixed)?;
    if let Some(field) = super::packed_bits::PackedField::of_place(state, place) {
        return field.load(context, state, pointer);
    }
    let ty = match place {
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
    load_place_value(context, state, pointer, &ty)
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
    fields: &[crate::ScalarStructLiteralField],
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    let (storage, alignment) =
        storage_type_and_alignment(context, expected, state.layouts, state.target_layout)?;
    let destination = entry_alloca(state, storage, "struct_literal")?;
    align_storage_alloca(destination, alignment)?;
    emit_struct_literal_at(context, state, expected, fields, path, destination)?;
    Ok(EmitValue::Basic(destination.into()))
}

/// Emit field materialization directly into the chosen struct identity.
/// Selection, ownership, and any nullable-attempt branch belong to the caller.
pub(super) fn emit_struct_literal_at<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expected: &crate::ScalarType,
    fields: &[crate::ScalarStructLiteralField],
    path: ExpressionPath<'_>,
    destination: PointerValue<'ctx>,
) -> Result<(), String> {
    let crate::ScalarType::Struct(id) = expected else {
        return Err("struct literal requires a resolved struct type".to_owned());
    };
    let structure = structure(state.structs, id.clone())?;
    if let Some(backing) = &structure.bit_backing {
        let zero = integer_type(context, backing)?.const_zero();
        state.builder.build_store(destination, zero).map_err(builder_error)?;
    }
    let mut values = BTreeMap::new();
    let mut region_fields = BTreeMap::new();
    for field in &structure.fields {
        values.entry(field.name.as_str()).or_insert((&field.ty, None));
    }
    for field in fields {
        let (ty, value) = values
            .get_mut(field.name.as_str())
            .expect("validated struct field");
        let member = if let Some(allocator) = &field.allocator {
            let selected = super::ownership::select_array_allocator(state, Some(allocator))?;
            if let Some(owner) = selected.and_then(super::ownership::ArrayAllocatorSelection::region_owner) {
                region_fields.insert(field.name.as_str(), owner);
            }
            super::expression::emit_contextual_runtime_array_for(
                context, state, &field.value, ty, path, selected,
            )?
        } else {
            match path {
                ExpressionPath::Single => emit_typed_expression(context, state, &field.value, ty)?,
                ExpressionPath::Project { module, modules } => emit_project_typed_expression(
                    context, state, &field.value, ty, module, modules,
                )?,
            }
        };
        if !super::expression_delivers_capture_root(&field.value) {
            super::capture_transport_value(context, state, member.clone(), ty, super::CaptureTransport::Hold)?;
        }
        *value = Some(member);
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
                            region_fields.insert(field.name.as_str(), owner);
                        }
                        state.builder.build_store(slot, super::runtime_array::descriptor_type(context).const_zero()).map_err(builder_error)?;
                        state.runtime_array_owners.insert(name.clone(), false);
                    }
                }
            }
        }
    }
    for field in &structure.fields {
        let value = values
            .get_mut(field.name.as_str())
            .and_then(|(_, value)| value.take())
            .ok_or_else(|| format!("missing LLVM struct literal field {}", field.name))?;
        if let Some(packed) = super::packed_bits::PackedField::of(state, &field.id) {
            packed.store(context, state, destination, value)?;
            continue;
        }
        let offset = state
            .layouts
            .field(&field.id)
            .and_then(|result| result.offset)
            .ok_or_else(|| format!("LLVM struct field {} has no valid offset", field.id.index))?;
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

pub(super) fn emit_array_literal<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expected: &ScalarType,
    elements: &[ScalarExpression],
) -> Result<EmitValue<'ctx>, String> {
    emit_array_literal_for(context, state, expected, elements, ExpressionPath::Single, None)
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
    for (index, expression) in elements.iter().enumerate() {
        let pointer = unsafe {
            state.builder.build_in_bounds_gep(
                storage,
                destination,
                &[
                    context.i32_type().const_zero(),
                    context.i32_type().const_int(index as u64, false),
                ],
                "array_element",
            )
        }
        .map_err(builder_error)?;
        let value = emit_typed_expression(context, state, expression, element)?;
        if !super::expression_delivers_capture_root(expression) {
            super::capture_transport_value(context, state, value.clone(), element, super::CaptureTransport::Hold)?;
        }
        store_value(context, state, pointer, element, value)?;
    }
    Ok(EmitValue::Basic(destination.into()))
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
    let allocation = super::ownership::emit_fallible_array_backing(
        context, state, element, extent, allocator,
    )?;
    let function = state.builder.get_insert_block().and_then(|block| block.get_parent())
        .ok_or("fallible array initialization outside a function")?;
    let write = context.append_basic_block(function, "array_initializer_reached");
    let end = context.append_basic_block(function, "array_attempt_join");
    state.builder.build_conditional_branch(allocation.present, write, end).map_err(builder_error)?;
    state.builder.position_at_end(write);
    initialize_runtime_array_literal(context, state, allocation.data, element, elements, path)?;
    state.builder.build_unconditional_branch(end).map_err(builder_error)?;
    state.builder.position_at_end(end);
    Ok(EmitValue::Basic(allocation.descriptor.into()))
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
    match (expression, expected) {
        (ScalarExpression::Assignment(_), _) => {
            let value = emit_expression(context, state, expression)?;
            super::evaluate_scalar_assignment_output(context, state, expression, value)
        }
        (ScalarExpression::Match { .. }, _) => super::expression::emit_contextual_match(
            context, state, expression, expected, ExpressionPath::Single),
        (_, ScalarType::RuntimeArray { .. }) => super::expression::emit_contextual_runtime_array(
            context, state, expression, expected, ExpressionPath::Single),
        (ScalarExpression::If { .. } | ScalarExpression::Block(_),
            ty @ (ScalarType::Struct(_) | ScalarType::Callable { .. } | ScalarType::RawPointer(_))) =>
        {
            emit_contextual_aggregate(context, state, expression, ty, ExpressionPath::Single)
        }

        (ScalarExpression::Utf8 { value, .. }, ScalarType::Struct(_)) => {
            emit_utf8_literal(context, state, value, expected)
        }
        (ScalarExpression::StructLiteral { fields, .. }, ScalarType::Struct(_)) => {
            emit_struct_literal(context, state, expected, fields, ExpressionPath::Single)
        }
        (ScalarExpression::ArrayLiteral { elements, .. }, ScalarType::Array { .. }) => {
            emit_array_literal(context, state, expected, elements)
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
        aggregate = state
            .builder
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
        let row = super::ownership::emit_fallible_array_backing(context, state, element, extent, allocator)?;
        (row.data, Some(row.descriptor), row.live_extent)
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
