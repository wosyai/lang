use inkwell::values::BasicValue;
use super::memory::{load_place_value, pointer_integer_type, resolved_field_pointer};
use super::*;
use crate::scalar::control::{BoundInitializerMember, InitializationMember, InitializationStorage};

fn prepared_initializer_member<'a>(
    state: &EmitState<'_, 'a>,
    expression: &ScalarExpression,
) -> Result<Option<BoundInitializerMember<'a>>, String> {
    state
        .initializer_nodes
        .filter(|_| state.prepared_render)
        .map(|nodes| nodes.member(expression))
        .transpose()
}

fn emit_initializer_member<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    member: BoundInitializerMember<'_>,
    expression: &ScalarExpression,
    project_path: bool,
) -> Result<EmitValue<'ctx>, String> {
    match member.identity {
        InitializationMember::Enum { tag, .. } => Ok(EmitValue::Basic(
            context.i32_type().const_int(u64::from(*tag), false).into(),
        )),
        InitializationMember::Field {
            receiver,
            receiver_name,
            field,
            through_raw_pointer,
        } => {
            if *through_raw_pointer {
                if project_path {
                    return Err(format!("unknown namespace binding {receiver_name}"));
                }
                let ScalarExpression::Member { name, .. } = expression else {
                    unreachable!()
                };
                return Err(format!("unknown LLVM member {receiver_name}.{name}"));
            }
            let base = match receiver {
                InitializationStorage::Lexical(_) => state.storage.get(receiver_name).map(|(slot, _)| *slot),
                InitializationStorage::Module(_) => match state.globals.get(receiver_name) {
                    Some((global, _)) => Some(global_object_address(state, global.as_pointer_value())?),
                    None => state.storage.get(receiver_name).map(|(slot, _)| *slot),
                },
            }.ok_or_else(|| format!("unknown LLVM place {receiver_name}"))?;
            if let Some(packed) = packed_bits::PackedField::of(state, field) {
                return packed.load(context, state, base);
            }
            let pointer = resolved_field_pointer(context, state, base, field)?;
            load_place_value(context, state, pointer, member.ty)
        }
        InitializationMember::Module {
            declaration, name, ..
        } => {
            if *member.ty == ScalarType::Unit {
                return Ok(EmitValue::Unit);
            }
            let key = project_global_name(&declaration.source, name);
            let (global, _) = state.all_globals.get(&key).ok_or_else(|| {
                if matches!(member.ty, ScalarType::Callable { .. }) {
                    format!("unknown LLVM member {name}")
                } else {
                    format!("unknown LLVM member storage {name}")
                }
            })?;
            let address = global_object_address(state, global.as_pointer_value())?;
            if memory::uses_address_value(&member.ty, state.layouts) {
                return Ok(EmitValue::Basic(address.into()));
            }
            Ok(EmitValue::Basic(
                state
                    .builder
                    .build_load(
                        storage_type(context, member.ty, state.layouts, state.target_layout)?,
                        address,
                        name,
                    )
                    .map_err(builder_error)?,
            ))
        }
    }
}

fn checked_enum_constructor(
    state: &EmitState<'_, '_>,
    expression: &ScalarExpression,
) -> Result<crate::scalar::ScalarEnumConstructor, String> {
    let ScalarExpression::EnumConstructor { resolved, .. } = expression else {
        return Err("expected enum constructor expression".into());
    };
    if !state.prepared_render {
        return resolved.as_deref().cloned()
            .ok_or_else(|| "missing resolved enum constructor selection".into());
    }
    let (enumeration, tag) = if let Some(nodes) = state.body_call_nodes {
        nodes.enum_constructor(expression)
    } else if let Some(nodes) = state.initializer_nodes {
        nodes.enum_constructor(expression)
    } else {
        None
    }.ok_or("missing checked enum constructor occurrence")?;
    let payload = state.layouts.enumeration(enumeration)
        .and_then(|shape| shape.variant_types.get(*tag as usize))
        .ok_or("checked enum constructor has no target layout")?.clone();
    Ok(crate::scalar::ScalarEnumConstructor { enumeration: enumeration.clone(), tag: *tag, payload })
}

pub(super) fn emit_expression<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
) -> Result<EmitValue<'ctx>, String> {
    match expression {
        ScalarExpression::CallableLiteral(literal) => super::closure_cells::emit_literal(context, state, literal),
        ScalarExpression::Match { scrutinee, arms, scrutinee_type, .. } => {
            if let Some(result) = emit_projected_branch_outputs(context, state, expression, 1, ExpressionPath::Single)? {
                return Ok(result);
            }
            let excluded = excluded_match_arms(state, scrutinee);
            let value = emit_expression(context, state, scrutinee)?;
            emit_match_value(context, state, value,
                scrutinee_type.as_ref().ok_or("match scrutinee type was not resolved")?, arms, excluded,
                |state, block| emit_block(context, state, block))
        }
        ScalarExpression::EnumConstructor { arguments, .. } => {
            let constructor = checked_enum_constructor(state, expression)?;
            memory::emit_enum_constructor(context, state, &constructor, arguments,
                |state, argument, ty| {
                    let value = emit_typed_expression(context, state, argument, ty)?;
                    if matches!(ty, ScalarType::RuntimeArray { .. }) {
                        ownership::transfer_runtime_array_argument(context, state, argument, None)?;
                    }
                    Ok(value)
                })
        }
        ScalarExpression::Assignment(assignment) => super::emit_assignment(context, state, assignment, 1),
        ScalarExpression::Name { name, .. } => {
            if let Some(symbol) = state.prepared_named_callable_source(expression) {
                return callable_value::named(context, state, symbol);
            }
            if name == "null" {
                return Ok(EmitValue::Basic(
                    context.ptr_type(AddressSpace::default()).const_null()
                        .into(),
                ));
            }
            if let Some((global, _)) = state.globals.get(name).filter(|(global, _)|
                state.globals.2.contains(&global.as_pointer_value()))
            {
                return Ok(EmitValue::Basic(global_object_address(state, global.as_pointer_value())?.into()));
            }
            if let Some((slot, ty)) = state.storage.get(name).cloned() {
                if ty == ScalarType::Unit {
                    return Ok(EmitValue::Unit);
                }
                if memory::uses_address_value(&ty, state.layouts) {
                    return Ok(EmitValue::Basic(slot.into()));
                }
                return Ok(EmitValue::Basic(
                    state
                        .builder
                        .build_load(
                            storage_type(context, &ty, state.layouts, state.target_layout)?,
                            slot,
                            name,
                        )
                        .map_err(builder_error)?,
                ));
            }
            if let Some((global, ty)) = state.globals.get(name) {
                if *ty == ScalarType::Unit {
                    return Ok(EmitValue::Unit);
                }
                let place = global_object_address(state, global.as_pointer_value())?;
                if memory::uses_address_value(&ty, state.layouts) {
                    return Ok(EmitValue::Basic(place.into()));
                }
                return Ok(EmitValue::Basic(
                    state
                        .builder
                        .build_load(
                            storage_type(context, ty, state.layouts, state.target_layout)?,
                            place,
                            name,
                        )
                        .map_err(builder_error)?,
                ));
            }
            state
                .values
                .get(name)
                .cloned()
                .or_else(|| state.unit_values.contains(name.as_str()).then_some(EmitValue::Unit))
                .ok_or_else(|| format!("unknown LLVM value {name}"))
        }
        ScalarExpression::Member {
            receiver,
            name,
            enum_tag,
            ..
        } => {
            if let Some(symbol) = state.prepared_named_callable_source(expression) {
                return callable_value::named(context, state, symbol);
            }
            if let Some(member) = prepared_initializer_member(state, expression)? {
                return emit_initializer_member(context, state, member, expression, false);
            }
            if let Some(tag) = enum_tag {
                return Ok(EmitValue::Basic(
                    context.i32_type().const_int(u64::from(*tag), false).into(),
                ));
            }
            if let Some(place) = struct_member_place(state, receiver, name)? {
                return emit_place_value(context, state, &place);
            }
            Err(format!("unknown LLVM member {receiver}.{name}"))
        }
        ScalarExpression::Dereference { place, .. } => emit_place_value(context, state, place),
        ScalarExpression::ValueField { receiver, .. } =>
            emit_value_field(context, state, expression, receiver, None),
        ScalarExpression::GeneratedArray { factory, count, span } => {
            let ty = state.body_call_nodes.and_then(|nodes| nodes.checked_expression_type(expression))
                .or_else(|| state.initializer_nodes.and_then(|nodes| nodes.checked_generated_array_type(expression)))
                .ok_or("generated array is missing its checked type")?;
            memory::emit_generated_array(context, state, ty, factory, count, *span, ExpressionPath::Single, None)
        }
        ScalarExpression::IndexedCall { place, arguments, span } =>
            emit_indexed_callable(context, state, expression, place, arguments, *span, ExpressionPath::Single),
        ScalarExpression::IndexedRead { place, .. } => memory::emit_indexed_place_value(context, state, place, None),
        ScalarExpression::Integer { value, .. } => Ok(EmitValue::Basic(
            context
                .i32_type()
                .const_int(
                    i32::try_from(value.clone()).map_err(|_| "invalid i32 literal")? as u64,
                    true,
                )
                .into(),
        )),
        ScalarExpression::InvalidInteger { .. } => Err("invalid integer literal".to_owned()),
        ScalarExpression::Float { value, .. } => {
            let ty = checked_float_type(state, expression)
                .ok_or_else(|| "floating-point literal requires an expected type".to_owned())?;
            Ok(EmitValue::Basic(float_constant(context, ty, *value)?.into()))
        }
        ScalarExpression::InvalidFloat { .. } => Err("invalid floating-point literal".to_owned()),
        ScalarExpression::Boolean { value, .. } => Ok(EmitValue::Basic(
            context
                .bool_type()
                .const_int(u64::from(*value), false)
                .into(),
        )),
        ScalarExpression::Char { value, .. } => Ok(EmitValue::Basic(
            context
                .i32_type()
                .const_int(u64::from(*value as u32), false)
                .into(),
        )),
        ScalarExpression::Utf8 { .. } => {
            Err("string literal requires an expected std.utf8 type".to_owned())
        }
        ScalarExpression::Unary {
            operator, operand, ..
        } => {
            let value = take_basic(emit_expression(context, state, operand)?)?;
            emit_unary_value(state, operator, value)
        }
        ScalarExpression::Binary {
            operator,
            left,
            right,
            ..
        } => {
            if let BinaryOperator::IntegerMode(kind, mode) = operator {
                return emit_checked_integer_mode(context, state, expression, (*kind, *mode), [left, right], ExpressionPath::Single);
            }
            emit_binary(context, state, operator, left, right)
        },
        ScalarExpression::Call {
            receiver,
            name,
            span,
            type_arguments,
            arguments,
            ..
        } => {
            if let Some(value) =
                aggregate_transfer::emit_call(context, state, expression, arguments, None)?
            {
                return Ok(value);
            }
            let selected = state.prepared_call(expression)?;
            let (receiver, name) = match &selected {
                Some(PreparedCall::Core(operation)) => {
                    (Some("core"), initializer_core_name(*operation))
                }
                Some(target) => {
                    return emit_prepared_call(
                        context,
                        state,
                        target,
                        expression,
                        *span,
                        receiver.as_deref(),
                        name,
                        arguments,
                        None,
                    );
                }
                None => (receiver.as_deref(), name.as_str()),
            };
            if matches!(selected, Some(PreparedCall::Core(CoreOperationId::Free)))
                && emit_anchored_checked_free(context, state, expression, arguments, None)?
            {
                return Ok(EmitValue::Unit);
            }
            if uses_invalidation_event(state, &selected, *span)? {
                return emit_core_invalidation(context, state, *span, arguments, None);
            }
            if receiver == Some("core") && name == "free_all" {
                return emit_core_free_all(context, state, expression, arguments, *span, ExpressionPath::Single);
            }
            if receiver == Some("core") && name == "global_region" {
                return emit_core_global_region(context, state);
            }
            if receiver == Some("core") && name == "alloc" {
                return emit_core_alloc(context, state, arguments);
            }
            if receiver == Some("core") && name == "free" {
                if finish_fallible_module_object(context, state, expression, arguments, None)? {
                    return Ok(EmitValue::Unit);
                }
                return emit_core_free(context, state, arguments);
            }
            if receiver == Some("core") && name == "array_len" {
                return emit_core_array_len(context, state, arguments, None);
            }
            if receiver == Some("core") && name == "system_panic" {
                return emit_core_system_panic(context, state, arguments);
            }
            if receiver == Some("core") {
                if matches!(name, "size_of" | "align_of") {
                    return emit_core_layout_query(context, state, name, type_arguments, arguments);
                }
                if let Some(intrinsic) = CoreOperationId::from_name(name).and_then(CoreOperationId::float_rounding_intrinsic) {
                    return emit_core_float_rounding(context, state, arguments, intrinsic, ExpressionPath::Single);
                }
                if let Some(operator) = CoreOperationId::from_name(name).and_then(CoreOperationId::integer_arithmetic) {
                    return emit_core_integer_arithmetic(context, state, &operator, type_arguments,
                        arguments, None);
                }
            }
            if receiver == Some("core") && matches!(name, "int_trunc" | "int_extend") {
                return emit_int_conversion(context, state, name, type_arguments, arguments);
            }
            if receiver == Some("core")
                && matches!(
                    name,
                    "uint_to_float"
                        | "sint_to_float"
                        | "float_to_sint_trunc"
                        | "float_to_uint_trunc"
                        | "float_trunc"
                        | "float_extend"
                )
            {
                return emit_float_conversion(context, state, name, type_arguments, arguments);
            }
            if receiver == Some("core") && name == "bitcast" {
                return emit_bitcast(context, state, name, type_arguments, arguments);
            }
            if receiver == Some("core") && name == "pointer_cast" {
                return emit_core_pointer_cast(context, state, name, type_arguments, arguments);
            }
            if receiver == Some("core") && name == "offset" {
                return emit_core_offset(context, state, type_arguments, arguments);
            }
            if receiver == Some("core") && name == "store" {
                return emit_core_store(context, state, type_arguments, arguments, ExpressionPath::Single);
            }
            if receiver == Some("core") && name == "load" {
                return emit_core_load(context, state, type_arguments, arguments);
            }
            if selected.is_some() {
                return Err(format!("unknown LLVM callable core.{name}"));
            }
            emit_call(
                context,
                state,
                receiver,
                name,
                type_arguments,
                arguments,
                expression,
            )
        }
        ScalarExpression::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => emit_if(context, state, condition, then_branch, else_branch),
        ScalarExpression::UnitIf {
            condition,
            then_branch,
            ..
        } => emit_unit_if(context, state, condition, then_branch),
        ScalarExpression::Block(block) => emit_block(context, state, block),
        ScalarExpression::RawAddress { place, .. }
        | ScalarExpression::CheckedAddress { place, .. } => {
            if packed_bits::PackedField::of_place(state, place).is_some() {
                return Err("a packed field has no independent address; borrow the backing value instead".into());
            }
            let checked = matches!(expression, ScalarExpression::CheckedAddress { .. });
            let slot = if checked {
                memory::authored_indexing_place_pointer(context, state, place, None)?
            } else {
                place_pointer(context, state, place, None)?
            };
            let address = if checked
                && (state.storage.fallible_slots.contains(&slot)
                    || state.globals.1.contains(&slot)
                    || state.project_names.is_some_and(|names|
                        names.scopes.iter().any(|scope| scope.globals.1.contains(&slot))))
            {
                checked_fallible_array_address(context, state, slot)?
            } else { slot };
            Ok(EmitValue::Basic(address.into()))
        }
        ScalarExpression::StructLiteral { .. } => {
            return Err("struct literal requires an expected struct type".to_owned())
        }
        ScalarExpression::ArrayLiteral { .. } => {
            return Err("array literal requires an expected fixed array type".to_owned())
        }
    }
}

fn checked_fallible_array_address<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    destination: PointerValue<'ctx>,
) -> Result<PointerValue<'ctx>, String> {
    let descriptor = state.builder.build_load(
        runtime_array::descriptor_type(context), destination, "fallible_destination_receipt",
    ).map_err(builder_error)?;
    let data = runtime_array::data(state.builder, descriptor)?;
    let present = state.builder.build_is_not_null(data, "fallible_destination_materialized").map_err(builder_error)?;
    state.builder.build_select(present, destination, destination.get_type().const_null(),
        "fallible_destination_address").map_err(builder_error).map(|pointer| pointer.into_pointer_value())
}

fn emit_indexed_callable<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    place: &crate::ScalarPlace,
    arguments: &[ScalarExpression],
    span: wosy_syntax::ByteSpan,
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    let project = match path {
        ExpressionPath::Single => None,
        ExpressionPath::Project { module, modules } => Some(ProjectCallScope { module, modules }),
    };
    let signature = match state.body_call_nodes.and_then(|nodes| nodes.checked_place_type(place)) {
        Some(ty) => ty.clone(),
        None => memory::qualified_projected_place_type(state, place, project)?
            .ok_or("indexed call lacks the checked place type")?,
    };
    let location = memory::authored_indexing_place_pointer(context, state, place, project)?;
    invoke_prepared_descriptor(context, state, expression, location, &signature, span, arguments, project)
}

pub(super) fn emit_contextual_aggregate<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    expected: &ScalarType,
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    match expression {
        ScalarExpression::If { condition, then_branch, else_branch, .. } => {
            emit_authored_if(context, state, condition, then_branch, else_branch, path, |state, block| {
                path.emit_block(context, state, block, BlockEmission::ContextualAggregate(expected))
            })
        }
        ScalarExpression::Block(block) => {
            path.emit_block(context, state, block, BlockEmission::ContextualAggregate(expected))
        }
        _ => path.emit(context, state, expression),
    }
}

/// Widen exact fixed-array storage once, whether named or projected. Branches
/// select and widen their own reached output, not an untyped merged pointer.
pub(super) fn emit_contextual_runtime_array<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    expected: &ScalarType,
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    emit_contextual_runtime_array_for(context, state, expression, expected, path, None)
}

/// Apply an allocator only to materialization of this result. Existing array
/// descriptors already own storage; nested operands select their own policy.
pub(super) fn emit_contextual_runtime_array_for<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    expected: &ScalarType,
    path: ExpressionPath<'_>,
    allocator: Option<super::ownership::ArrayAllocatorSelection<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    let project = match path {
        ExpressionPath::Single => None,
        ExpressionPath::Project { module, modules } => Some(ProjectCallScope { module, modules }),
    };
    let declared = match expression {
        ScalarExpression::If { condition, then_branch, else_branch, .. } if allocator.is_some() => {
            let allocator = allocator.expect("qualified result");
            return emit_authored_if(context, state, condition, then_branch, else_branch, path, |state, block| {
                path.emit_block(context, state, block, BlockEmission::QualifiedArray(expected, allocator))
            });
        }
        ScalarExpression::Block(block) if allocator.is_some() => {
            return path.emit_block(context, state, block, BlockEmission::QualifiedArray(expected, allocator.expect("qualified result")));
        }
        ScalarExpression::Match { scrutinee, arms, scrutinee_type, .. } => {
            if let Some(allocator) = allocator {
                let excluded = excluded_match_arms(state, scrutinee);
                let value = path.emit(context, state, scrutinee)?;
                let ty = scrutinee_type.as_deref().ok_or("match scrutinee type was not resolved")?;
                return emit_match_value(context, state, value, ty, arms, excluded, |state, block| {
                    path.emit_block(context, state, block, BlockEmission::QualifiedArray(expected, allocator))
                });
            }
            return emit_contextual_match(context, state, expression, expected, path);
        }
        ScalarExpression::If { .. } | ScalarExpression::Block(_) =>
            return emit_contextual_aggregate(context, state, expression, expected, path),
        ScalarExpression::GeneratedArray { factory, count, span } =>
            return memory::emit_generated_array(context, state, expected, factory, count, *span, path, allocator),
        ScalarExpression::ArrayLiteral { elements, .. } =>
            return memory::emit_array_literal_for(context, state, expected, elements, path, allocator),
        ScalarExpression::Name { name, .. } => memory::named_fixed_array_type(state, name),
        ScalarExpression::Member { receiver, name, enum_tag: None, .. } => {
            if let Some(member) = prepared_initializer_member(state, expression)? {
                Some(member.ty.clone())
            } else if let Some(place) = struct_member_place(state, receiver, name)? {
                memory::qualified_projected_place_type(state, &place, project)?
            } else if let Some(project) = project {
                let names = state.project_names.ok_or("missing LLVM project names")?;
                let module = project_namespace_target(names, project.module, receiver)?;
                Some(project_member_global(module, name)?.1.clone())
            } else {
                None
            }
        }
        ScalarExpression::IndexedRead { place, .. } | ScalarExpression::Dereference { place, .. } =>
            memory::qualified_projected_place_type(state, place, project)?,
        ScalarExpression::ValueField { .. } => state.body_call_nodes
            .and_then(|nodes| nodes.checked_expression_type(expression))
            .or_else(|| state.initializer_nodes.and_then(|nodes| nodes.checked_value_projection(expression))
                .map(|(_, ty)| ty)).cloned(),
        ScalarExpression::Call { .. } if state.has_prepared_calls() => {
            let single = |outputs: &crate::ScalarOutputSequence| match outputs.outputs.as_slice() {
                [output] => Some(output.ty.clone()),
                _ => None,
            };
            match state.prepared_call(expression)? {
                Some(PreparedCall::Symbol(symbol)) => state.signatures.get(symbol.as_ref()).and_then(|ty| match ty {
                    ScalarType::Callable { outputs, .. } => single(outputs),
                    _ => None,
                }),
                Some(PreparedCall::Indirect(call)) => call.signature().and_then(|(_, outputs)| single(outputs)),
                _ => None,
            }
        }
        _ => None,
    };
    let value = path.emit(context, state, expression)?;
    if let Some(ty @ ScalarType::Array { .. }) = declared {
        let BasicValueEnum::PointerValue(source) = take_basic(value)? else {
            return Err("fixed-array widening has no source address".into());
        };
        return memory::emit_fixed_array_widening(context, state, source, &ty, allocator);
    }
    Ok(value)
}

pub(super) fn emit_project_typed_expression<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    expected: &ScalarType,
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    match expression {
        ScalarExpression::Assignment(_) => {
            let value = emit_project_expression(context, state, expression, module, modules)?;
            super::evaluate_scalar_assignment_output(context, state, expression, value)
        }
        ScalarExpression::Match { .. } => emit_contextual_match(context, state, expression, expected,
            ExpressionPath::Project { module, modules }),
        _ if matches!(expected, ScalarType::RuntimeArray { .. }) =>
            emit_contextual_runtime_array(context, state, expression, expected,
                ExpressionPath::Project { module, modules }),
        ScalarExpression::If { .. } | ScalarExpression::Block(_)
            if matches!(expected, ScalarType::Struct(_) | ScalarType::Callable { .. } | ScalarType::RawPointer(_)) =>
        {
            emit_contextual_aggregate(context, state, expression, expected, ExpressionPath::Project { module, modules })
        }

        ScalarExpression::Utf8 { value, .. } => emit_utf8_literal(context, state, value, expected),
        ScalarExpression::Unary {
            operator, operand, ..
        } if integer_width(expected).is_some() || *expected == ScalarType::Bool => {
            let value = take_basic(emit_project_typed_expression(
                context, state, operand, expected, module, modules,
            )?)?;
            emit_unary_value(state, operator, value)
        }
        ScalarExpression::Integer { value, .. } if integer_width(expected).is_some() => Ok(
            EmitValue::Basic(integer_constant(context, expected, value)?.into()),
        ),
        ScalarExpression::Binary { .. } | ScalarExpression::If { .. } | ScalarExpression::Block(_)
            if integer_width(expected).is_some() =>
        {
            emit_contextual_numeric(
                context, state, expression, expected, ExpressionPath::Project { module, modules },
            )
        }
        _ if matches!(expected, ScalarType::F32 | ScalarType::F64) => emit_contextual_numeric(
            context,
            state,
            expression,
            expected,
            ExpressionPath::Project { module, modules },
        ),
        ScalarExpression::StructLiteral { fields, .. } => {
            emit_struct_literal(context, state, expected, fields, ExpressionPath::Project { module, modules })
        }
        ScalarExpression::ArrayLiteral { elements, .. } => {
            emit_array_literal(context, state, expected, elements)
        }
        _ => emit_project_expression(context, state, expression, module, modules),
    }
}

pub(super) fn emit_project_expression<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    match expression {
        ScalarExpression::CallableLiteral(literal) => super::closure_cells::emit_literal(context, state, literal),
        ScalarExpression::Match { scrutinee, arms, scrutinee_type, .. } => {
            if let Some(result) = emit_projected_branch_outputs(context, state, expression, 1, ExpressionPath::Project { module, modules })? {
                return Ok(result);
            }
            let excluded = excluded_match_arms(state, scrutinee);
            let value = emit_project_expression(context, state, scrutinee, module, modules)?;
            emit_match_value(context, state, value,
                scrutinee_type.as_ref().ok_or("match scrutinee type was not resolved")?, arms, excluded,
                |state, block| emit_project_block(context, state, block, module, modules))
        }
        ScalarExpression::EnumConstructor { arguments, .. } => {
            let constructor = checked_enum_constructor(state, expression)?;
            memory::emit_enum_constructor(context, state, &constructor, arguments,
                |state, argument, ty| {
                    let value = emit_project_typed_expression(context, state, argument, ty, module, modules)?;
                    if matches!(ty, ScalarType::RuntimeArray { .. }) {
                        ownership::transfer_runtime_array_argument(context, state, argument, Some(ProjectCallScope { module, modules }))?;
                    }
                    Ok(value)
                })
        }
        ScalarExpression::Assignment(assignment) => super::emit_project_assignment(context, state, assignment, module, modules, 1),
        ScalarExpression::Member {
            receiver,
            name,
            enum_tag,
            ..
        } => {
            if let Some(symbol) = state.prepared_named_callable_source(expression) {
                return callable_value::named(context, state, symbol);
            }
            if let Some(member) = prepared_initializer_member(state, expression)? {
                return emit_initializer_member(context, state, member, expression, true);
            }
            if let Some(tag) = enum_tag {
                return Ok(EmitValue::Basic(
                    context.i32_type().const_int(u64::from(*tag), false).into(),
                ));
            }
            if let Some(place) = struct_member_place(state, receiver, name)? {
                return emit_place_value(context, state, &place);
            }
            let names = state.project_names.expect("project emission names");
            let target = project_namespace_target(names, module, receiver)?;
            let (global, ty) = project_member_global(target, name)?;
            if *ty == ScalarType::Unit {
                return Ok(EmitValue::Unit);
            }
            let global = global.ok_or_else(|| format!("unknown LLVM member storage {name}"))?;
            let place = global_object_address(state, global.as_pointer_value())?;
            if memory::uses_address_value(&ty, state.layouts) {
                return Ok(EmitValue::Basic(place.into()));
            }
            Ok(EmitValue::Basic(
                state
                    .builder
                    .build_load(
                        storage_type(context, ty, state.layouts, state.target_layout)?,
                        place,
                        name,
                    )
                    .map_err(builder_error)?,
            ))
        }
        ScalarExpression::Dereference { place, .. } => emit_place_value_in_project(
            context,
            state,
            place,
            Some(ProjectCallScope { module, modules }),
        ),
        ScalarExpression::ValueField { receiver, .. } =>
            emit_value_field(context, state, expression, receiver, Some((module, modules))),
        ScalarExpression::GeneratedArray { factory, count, span } => {
            let ty = state.body_call_nodes.and_then(|nodes| nodes.checked_expression_type(expression))
                .or_else(|| state.initializer_nodes.and_then(|nodes| nodes.checked_generated_array_type(expression)))
                .ok_or("generated array is missing its checked type")?;
            memory::emit_generated_array(context, state, ty, factory, count, *span, ExpressionPath::Project { module, modules }, None)
        }
        ScalarExpression::IndexedCall { place, arguments, span } =>
            emit_indexed_callable(context, state, expression, place, arguments, *span, ExpressionPath::Project { module, modules }),
        ScalarExpression::IndexedRead { place, .. } => memory::emit_indexed_place_value(
            context,
            state,
            place,
            Some(ProjectCallScope { module, modules }),
        ),
        ScalarExpression::Call {
            receiver,
            name,
            span,
            type_arguments,
            arguments,
            ..
        } => {
            if let Some(value) = aggregate_transfer::emit_call(
                context,
                state,
                expression,
                arguments,
                Some((module, modules)),
            )? {
                return Ok(value);
            }
            let selected = state.prepared_call(expression)?;
            let (receiver, name) = match &selected {
                Some(PreparedCall::Core(operation)) => {
                    (Some("core"), initializer_core_name(*operation))
                }
                Some(target) => {
                    return emit_prepared_call(
                        context,
                        state,
                        target,
                        expression,
                        *span,
                        receiver.as_deref(),
                        name,
                        arguments,
                        Some(ProjectCallScope { module, modules }),
                    );
                }
                None => (receiver.as_deref(), name.as_str()),
            };
            if matches!(selected, Some(PreparedCall::Core(CoreOperationId::Free)))
                && emit_anchored_checked_free(context, state, expression, arguments, Some(ProjectCallScope { module, modules }))?
            {
                return Ok(EmitValue::Unit);
            }
            if uses_invalidation_event(state, &selected, *span)? {
                return emit_core_invalidation(
                    context,
                    state,
                    *span,
                    arguments,
                    Some(ProjectCallScope { module, modules }),
                );
            }
            if receiver == Some("core") && name == "free_all" {
                return emit_core_free_all(context, state, expression, arguments, *span, ExpressionPath::Project { module, modules });
            }
            if receiver == Some("core") && name == "global_region" {
                return emit_core_global_region(context, state);
            }
            if receiver == Some("core") && name == "alloc" {
                return emit_core_alloc_project(context, state, arguments, module, modules);
            }
            if receiver == Some("core") && name == "free" {
                if finish_fallible_module_object(context, state, expression, arguments, Some(ProjectCallScope { module, modules }))? {
                    return Ok(EmitValue::Unit);
                }
                return emit_core_free_project(context, state, arguments, module, modules);
            }
            if receiver == Some("core") && name == "array_len" {
                return emit_core_array_len(context, state, arguments, Some(ProjectCallScope { module, modules }));
            }
            if receiver == Some("core") && name == "system_panic" {
                return emit_core_system_panic(context, state, arguments);
            }
            if receiver == Some("core") {
                if matches!(name, "size_of" | "align_of") {
                    return emit_core_layout_query(context, state, name, type_arguments, arguments);
                }
                if let Some(intrinsic) = CoreOperationId::from_name(name).and_then(CoreOperationId::float_rounding_intrinsic) {
                    return emit_core_float_rounding(context, state, arguments, intrinsic, ExpressionPath::Project { module, modules });
                }
                if let Some(operator) = CoreOperationId::from_name(name).and_then(CoreOperationId::integer_arithmetic) {
                    return emit_core_integer_arithmetic(context, state, &operator, type_arguments,
                        arguments, Some(ProjectCallScope { module, modules }));
                }
            }
            if receiver == Some("core") && matches!(name, "int_trunc" | "int_extend") {
                return emit_int_conversion_project(
                    context,
                    state,
                    name,
                    type_arguments,
                    arguments,
                    module,
                    modules,
                );
            }
            if receiver == Some("core")
                && matches!(
                    name,
                    "uint_to_float"
                        | "sint_to_float"
                        | "float_to_sint_trunc"
                        | "float_to_uint_trunc"
                        | "float_trunc"
                        | "float_extend"
                )
            {
                return emit_float_conversion_project(
                    context,
                    state,
                    name,
                    type_arguments,
                    arguments,
                    module,
                    modules,
                );
            }
            if receiver == Some("core") && name == "bitcast" {
                return emit_bitcast_project(
                    context,
                    state,
                    name,
                    type_arguments,
                    arguments,
                    module,
                    modules,
                );
            }
            if receiver == Some("core") && name == "pointer_cast" {
                return emit_core_pointer_cast_project(
                    context,
                    state,
                    name,
                    type_arguments,
                    arguments,
                    module,
                    modules,
                );
            }
            if receiver == Some("core") && name == "offset" {
                return emit_core_offset_project(
                    context,
                    state,
                    type_arguments,
                    arguments,
                    module,
                    modules,
                );
            }
            if receiver == Some("core") && name == "store" {
                return emit_core_store(context, state, type_arguments, arguments, ExpressionPath::Project { module, modules });
            }
            if receiver == Some("core") && name == "load" {
                return emit_core_load_project(
                    context,
                    state,
                    type_arguments,
                    arguments,
                    module,
                    modules,
                );
            }
            if selected.is_some() {
                return Err("unknown LLVM extern binding core".to_owned());
            }
            let qualified = if let Some(binding) = receiver {
                let names = state.project_names.expect("project emission names");
                let scope = names.for_module(module);
                if let Some(source) = scope.namespaces.get(binding) {
                    if !names.positions.contains_key(*source) {
                        return Err(format!("unknown LLVM namespace {binding}"));
                    }
                    project_function_name(source, name)
                } else {
                    let declaration = scope.externs
                        .get(binding)
                        .ok_or_else(|| format!("unknown LLVM extern binding {binding}"))?;
                    let crate::scalar::ScalarExternModule::Valid(import_module) =
                        &declaration.actual_module
                    else {
                        return Err(format!("invalid LLVM extern module for {binding}"));
                    };
                    project_extern_lookup_key(&module.source, binding, import_module, name)
                }
            } else {
                project_function_name(&module.source, name)
            };
            let target = state
                .raw_call_symbol(expression, &qualified, type_arguments)?
                .ok_or_else(|| format!("unknown LLVM callable {qualified}"))?
                .clone();
            let ScalarType::Callable { parameters, .. } = state
                .signatures
                .get(&target)
                .ok_or_else(|| format!("unknown LLVM callable signature {qualified}"))?
            else {
                return Err(format!(
                    "LLVM callable {qualified} has no callable signature"
                ));
            };
            let values = emit_contextual_arguments(
                context, state, arguments, parameters, Some(ProjectCallScope { module, modules }),
            )?;
            let result = emit_call_values(context, state, &target, values.values)?;
            release_argument_frame_roots(state, values.roots)?;
            Ok(result)
        }
        ScalarExpression::Name { .. } => emit_expression(context, state, expression),
        ScalarExpression::Integer { value, .. } => Ok(EmitValue::Basic(
            context
                .i32_type()
                .const_int(
                    i32::try_from(value.clone()).map_err(|_| "invalid i32 literal")? as u64,
                    true,
                )
                .into(),
        )),
        ScalarExpression::InvalidInteger { .. } => Err("invalid integer literal".to_owned()),
        ScalarExpression::Float { value, .. } => {
            let ty = checked_float_type(state, expression)
                .ok_or_else(|| "floating-point literal requires an expected type".to_owned())?;
            Ok(EmitValue::Basic(float_constant(context, ty, *value)?.into()))
        }
        ScalarExpression::InvalidFloat { .. } => Err("invalid floating-point literal".to_owned()),
        ScalarExpression::Boolean { value, .. } => Ok(EmitValue::Basic(
            context
                .bool_type()
                .const_int(u64::from(*value), false)
                .into(),
        )),
        ScalarExpression::Char { value, .. } => Ok(EmitValue::Basic(
            context
                .i32_type()
                .const_int(u64::from(*value as u32), false)
                .into(),
        )),
        ScalarExpression::Utf8 { .. } => {
            Err("string literal requires an expected std.utf8 type".to_owned())
        }
        ScalarExpression::Unary {
            operator, operand, ..
        } => {
            let value = take_basic(emit_project_expression(
                context, state, operand, module, modules,
            )?)?;
            emit_unary_value(state, operator, value)
        }
        ScalarExpression::Binary {
            operator,
            left,
            right,
            ..
        } => {
            let path = ExpressionPath::Project { module, modules };
            if let BinaryOperator::IntegerMode(kind, mode) = operator {
                return emit_checked_integer_mode(context, state, expression, (*kind, *mode), [left, right], path);
            }
            emit_binary_expression(context, state, operator, left, right, path)
        }
        ScalarExpression::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => {
            emit_authored_if(context, state, condition, then_branch, else_branch,
                ExpressionPath::Project { module, modules }, |state, block|
                    emit_project_block(context, state, block, module, modules))
        }
        ScalarExpression::UnitIf {
            condition,
            then_branch,
            ..
        } => {
            let choice = proved_boolean_choice(state, condition);
            let condition = emit_project_expression(context, state, condition, module, modules)?;
            if let Some(taken) = choice {
                take_basic(condition)?.into_int_value();
                if taken { emit_project_block(context, state, then_branch, module, modules)?; }
                return Ok(EmitValue::Unit);
            }
            emit_project_unit_if(context, state, condition, then_branch, module, modules)
        }
        ScalarExpression::Block(block) => {
            emit_project_block(context, state, block, module, modules)
        }
        ScalarExpression::RawAddress { place, .. }
        | ScalarExpression::CheckedAddress { place, .. } => {
            if packed_bits::PackedField::of_place(state, place).is_some() {
                return Err("a packed field has no independent address; borrow the backing value instead".into());
            }
            let checked = matches!(expression, ScalarExpression::CheckedAddress { .. });
            let project = Some(ProjectCallScope { module, modules });
            let slot = if checked {
                memory::authored_indexing_place_pointer(context, state, place, project)?
            } else {
                place_pointer(context, state, place, project)?
            };
            let address = if checked
                && (state.storage.fallible_slots.contains(&slot)
                    || state.globals.1.contains(&slot)
                    || state.project_names.is_some_and(|names|
                        names.scopes.iter().any(|scope| scope.globals.1.contains(&slot))))
            {
                checked_fallible_array_address(context, state, slot)?
            } else { slot };
            Ok(EmitValue::Basic(address.into()))
        }
        ScalarExpression::StructLiteral { .. } => {
            return Err("struct literal requires an expected struct type".to_owned())
        }
        ScalarExpression::ArrayLiteral { .. } => {
            return Err("array literal requires an expected fixed array type".to_owned())
        }
    }
}

fn initializer_core_name(operation: CoreOperationId) -> &'static str {
    use CoreOperationId::*;
    match operation {
        ArrayLen => "array_len",
        Alloc => "alloc",
        Free => "free",
        Invalidate => "invalidate",
        Rebind => "rebind",
        SystemPanic => "system_panic",
        ThisArtifactId => "this_artifact_id",
        DeclareArtifact => "declare_artifact",
        IntTrunc => "int_trunc",
        IntExtend => "int_extend",
        UintToFloat => "uint_to_float",
        SintToFloat => "sint_to_float",
        FloatToSintTrunc => "float_to_sint_trunc",
        FloatToUintTrunc => "float_to_uint_trunc",
        FloatTrunc => "float_trunc",
        FloatExtend => "float_extend",
        Bitcast => "bitcast",
        Offset => "offset",
        Load => "load",
        Store => "store",
        GlobalRegion => "global_region",
        FreeAll => "free_all",
        PointerCast => "pointer_cast",
        AddWrapping => "add_wrapping",
        SubWrapping => "sub_wrapping",
        MulWrapping => "mul_wrapping",
        DivTrunc => "div_trunc",
        Rem => "rem",
        FloatFloor => "float_floor",
        FloatCeil => "float_ceil",
        FloatRoundNearest => "float_round_nearest",
        SizeOf => "size_of",
        AlignOf => "align_of",
    }
}

fn projected_execution_site(
    state: &EmitState<'_, '_>, expression: &ScalarExpression,
) -> Option<crate::SemanticFlowPoint> {
    state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(expression))
        .map(|ordinal| crate::SemanticFlowPoint::Execute(crate::SemanticNode::Expression(ordinal)))
        .or_else(|| state.projected_callers.startup()?.startup_call_site(state.initializer_nodes?, expression))
}

fn invoke_prepared_descriptor<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    address: PointerValue<'ctx>,
    signature: &ScalarType,
    span: wosy_syntax::ByteSpan,
    arguments: &[ScalarExpression],
    project: Option<ProjectCallScope<'_>>,
) -> Result<EmitValue<'ctx>, String> {
    if let Some((site, lanes)) = projected_execution_site(state, expression)
        .and_then(|site| state.projected_callers.call(site)?.descriptor_lanes(site))
    {
        return callable_value::invoke_projected_descriptor(context, state, address, signature, site, lanes, arguments, project);
    }
    callable_value::invoke(context, state, address, signature, span, arguments, project)
}

fn emit_prepared_call<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    selected: &PreparedCall<'_>,
    expression: &ScalarExpression,
    span: wosy_syntax::ByteSpan,
    receiver: Option<&str>,
    name: &str,
    arguments: &[ScalarExpression],
    project: Option<ProjectCallScope<'_>>,
) -> Result<EmitValue<'ctx>, String> {
    if let PreparedCall::Indirect(call) = selected {
        if let (Some((address, actual @ ScalarType::Callable { .. })), Some((parameters, outputs))) =
            (state.indirect_storage(context, call, receiver, name)?, call.signature())
        {
            let expected = ScalarType::Callable { parameters: parameters.to_vec(), outputs: outputs.clone() };
            let expected = match state.generic_substitutions {
                Some(substitutions) => crate::scalar::substitute_type(&expected, substitutions),
                None => expected,
            };
            if !crate::scalar::scalar_type_equal(&actual, &expected) {
                return Err("indirect callable storage differs from the exact checked signature".into());
            }
            return invoke_prepared_descriptor(context, state, expression, address, &expected, span, arguments, project);
        }
    }
    let Some(target) = selected.symbol() else {
        return Err(match (project, receiver) {
            (Some(project), Some(receiver)) => {
                match project
                    .module
                    .namespace_bindings
                    .iter()
                    .find(|namespace| namespace.binding == receiver)
                {
                    Some(namespace) => format!(
                        "unknown LLVM callable {}",
                        project_function_name(&namespace.target, name)
                    ),
                    None => format!("unknown LLVM extern binding {receiver}"),
                }
            }
            (Some(project), None) => format!(
                "unknown LLVM callable {}",
                project_function_name(&project.module.source, name)
            ),
            (None, Some(receiver)) => format!("unknown LLVM callable {receiver}.{name}"),
            (None, None) => format!("unknown LLVM callable {name}"),
        });
    };
    let Some(ScalarType::Callable { parameters, .. }) = state.signatures.get(target) else {
        return Err(state.missing_prepared_signature(target));
    };
    let values = emit_contextual_arguments(context, state, arguments, parameters, project)?;
    let specialized = state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(expression))
        .and_then(|ordinal| state.scalar_value_forward.filter(|(call, _)| *call == ordinal).map(|(_, entry)| entry))
        .or_else(|| {
            let allowed = state.scalar_value_initializer?;
            let (ordinal, _) = state.initializer_nodes?.bound_call(expression).ok()?;
            allowed.get(&ordinal).copied()
        });
    let result = if let Some(entry) = specialized {
        emit_private_scalar_value_call(context, state, target, entry, values.values)?
    } else {
        {
            let occurrence = projected_execution_site(state, expression);
            emit_call_values_inner(context, state, target, values.values, occurrence)?
        }
    };
    release_argument_frame_roots(state, values.roots)?;
    Ok(result)
}

pub(super) struct ArgumentsWithFrameRoots<'ctx> {
    pub(super) values: Vec<EmitValue<'ctx>>,
    pub(super) roots: Vec<closure_runtime::SelectedFrameRoot<'ctx>>,
}

pub(super) fn release_argument_frame_roots<'ctx>(
    state: &EmitState<'ctx, '_>,
    roots: Vec<closure_runtime::SelectedFrameRoot<'ctx>>,
) -> Result<(), String> {
    if roots.is_empty() { return Ok(()) }
    let lifetime = state.capture_lifetimes.as_ref()
        .ok_or("call operands lost their capture ownership context")?;
    for root in roots.into_iter().rev() {
        lifetime.runtime.release_selected_view(state.builder, root)?;
    }
    Ok(())
}

pub(super) fn emit_contextual_arguments<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    arguments: &[ScalarExpression],
    parameters: &[ScalarType],
    project: Option<ProjectCallScope<'_>>,
) -> Result<ArgumentsWithFrameRoots<'ctx>, String> {
    let mut operands = ArgumentsWithFrameRoots { values: Vec::new(), roots: Vec::new() };
    for (argument, parameter) in arguments.iter().zip(parameters) {
        let value = match project {
            Some(ProjectCallScope { module, modules }) =>
                emit_project_typed_expression(context, state, argument, parameter, module, modules)?,
            None => emit_typed_expression(context, state, argument, parameter)?,
        };
        if let Some(lifetime) = &state.capture_lifetimes {
            if matches!(parameter, ScalarType::Callable { .. }) {
                let descriptor = take_basic(value.clone())?.into_struct_value();
                let view = state.builder.build_extract_value(descriptor, 1, "argument_capture_view")
                    .map_err(builder_error)?.into_pointer_value();
                // Protect the actual selected descriptor *before* evaluating
                // any later operand which can overwrite the argument slot.
                let root = if expression_delivers_capture_root(argument) {
                    lifetime.runtime.adopt_temporary_view(state.builder, view)?
                } else {
                    lifetime.runtime.retain_selected_view(state.builder, view)?
                };
                operands.roots.push(root);
            }
        }
        if matches!(parameter, ScalarType::RuntimeArray { .. }) {
            ownership::transfer_runtime_array_argument(context, state, argument, project)?;
        }
        operands.values.push(value);
    }
    Ok(operands)
}

fn emit_call<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    receiver: Option<&str>,
    name: &str,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
    expression: &ScalarExpression,
) -> Result<EmitValue<'ctx>, String> {
    let qualified =
        receiver.map_or_else(|| name.to_owned(), |receiver| format!("{receiver}.{name}"));
    let target = state
        .raw_call_symbol(expression, &qualified, type_arguments)?
        .ok_or_else(|| format!("unknown LLVM callable {qualified}"))?
        .clone();
    let ScalarType::Callable { parameters, .. } = state
        .signatures
        .get(&target)
        .ok_or_else(|| format!("unknown LLVM callable signature {qualified}"))?
    else {
        return Err(format!(
            "LLVM callable {qualified} has no callable signature"
        ));
    };
    let values = emit_contextual_arguments(context, state, arguments, parameters, None)?;
    let result = emit_call_values(context, state, &target, values.values)?;
    release_argument_frame_roots(state, values.roots)?;
    Ok(result)
}

fn allocation_root_name(place: &crate::ScalarPlace) -> Result<&str, String> {
    match place {
        crate::ScalarPlace::Name { name, .. } => Ok(name),
        crate::ScalarPlace::Index { base, .. } | crate::ScalarPlace::Field { base, .. } => {
            allocation_root_name(base)
        }
        crate::ScalarPlace::Dereference { .. } => {
            Err("core allocation place requires a named owner".to_owned())
        }
    }
}

fn core_effect_owners<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    address: PointerValue<'ctx>,
    candidates: &[InvalidationCandidate],
    project: Option<ProjectCallScope<'_>>,
) -> Result<Vec<(String, inkwell::values::IntValue<'ctx>)>, String> {
    let distinct = candidates
        .iter()
        .map(|candidate| &candidate.place.binding)
        .collect::<BTreeSet<_>>();
    let multiple = distinct.len() > 1;
    let mut owners = BTreeMap::new();
    for candidate in candidates {
        let name = allocation_root_name(&candidate.place.place)?.to_owned();
        let selected = if multiple {
            let pointer = place_pointer(context, state, &candidate.place.place, project)?;
            state
                .builder
                .build_int_compare(IntPredicate::EQ, pointer, address, "core_effect_target")
                .map_err(builder_error)?
        } else {
            context.bool_type().const_int(1, false)
        };
        if let Some((_, previous)) = owners.get_mut(&candidate.place.binding) {
            *previous = state
                .builder
                .build_or(*previous, selected, "core_effect_owner")
                .map_err(builder_error)?;
        } else {
            owners.insert(candidate.place.binding.clone(), (name, selected));
        }
    }
    Ok(owners.into_values().collect())
}

fn finish_fallible_module_object<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>,
    call: &ScalarExpression, arguments: &[ScalarExpression],
    project: Option<ProjectCallScope<'_>>,
) -> Result<bool, String> {
    let Some(nodes) = state.initializer_nodes else { return Ok(false); };
    if !matches!(nodes.target(call), Ok(ModuleInitializationCallTarget::Core(CoreOperationId::Free))) {
        return Ok(false);
    }
    let [ScalarExpression::CheckedAddress { place, .. }] = arguments else { return Ok(false); };
    if nodes.module_place_value(place).is_none() { return Ok(false); }
    let global = match place {
        ScalarPlace::Name { name, .. } => state.globals.get(name).map(|(global, _)| *global),
        ScalarPlace::Field { .. } => match memory::namespace_place_storage(state, place, project) {
            Some(storage) => storage?.0,
            None => None,
        },
        _ => None,
    };
    let Some(global) = global else { return Ok(false); };
    let Some((_, ty, _)) = state.module_nominal_lifetimes.iter()
        .find(|(slot, _, fallible)| *slot == global && *fallible).cloned()
        else { return Ok(false); };
    ownership::finish_module_nominal(context, state, global, &ty)?;
    Ok(true)
}

fn emit_anchored_checked_free<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, expression: &ScalarExpression,
    arguments: &[ScalarExpression], project: Option<ProjectCallScope<'_>>,
) -> Result<bool, String> {
    use crate::{SemanticFlowPoint, SemanticNode};
    let Some(execute) = state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(expression))
        .map(|ordinal| SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal))) else { return Ok(false); };
    let Some(site) = state.projected_callers.authored_release_at(execute) else { return Ok(false); };
    let [argument] = arguments else { return Err("anchored checked free has the wrong argument count".into()); };
    // Honor evaluation at the authored call, but the public checked
    // address is not used to reconstruct the allocation's original base.
    let _ = take_basic(match project {
        Some(scope) => emit_project_expression(context, state, argument, scope.module, scope.modules)?,
        None => emit_expression(context, state, argument)?,
    })?.into_pointer_value();
    let owner = state.projected_callers.call_mut(site).ok_or("missing authored checked free route")?;
    owner.finish_authored_release(context, state.builder, execute)?;
    Ok(true)
}

fn uses_invalidation_event(
    state: &EmitState<'_, '_>,
    selected: &Option<PreparedCall<'_>>,
    span: wosy_syntax::ByteSpan,
) -> Result<bool, String> {
    let Some((operation, _, _)) = state.invalidations.get(&(span.start, span.end)) else {
        return Ok(false);
    };
    if let Some(PreparedCall::Core(selected)) = selected {
        if selected != operation {
            return Err("core invalidation differs from the prepared call target".into());
        }
    }
    Ok(true)
}

fn emit_core_invalidation<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    span: wosy_syntax::ByteSpan,
    arguments: &[ScalarExpression],
    project: Option<ProjectCallScope<'_>>,
) -> Result<EmitValue<'ctx>, String> {
    let (operation, candidates, inputs) = state
        .invalidations
        .get(&(span.start, span.end))
        .cloned()
        .ok_or_else(|| "core invalidation lacks a typed CFG event".to_owned())?;
    let address = take_basic(match project {
        Some(scope) => {
            emit_project_expression(context, state, &arguments[0], scope.module, scope.modules)?
        }
        None => emit_expression(context, state, &arguments[0])?,
    })?
    .into_pointer_value();
    if operation == CoreOperationId::Invalidate {
        if !matches!(inputs, InvalidationInputs::Invalidate) {
            return Err("inconsistent core.invalidate inputs".to_owned());
        }
        let owners = core_effect_owners(context, state, address, &candidates, project)?;
        let multiple = owners.len() > 1;
        for (name, selected) in owners {
            let live = *state
                .runtime_array_live
                .get(&name)
                .ok_or_else(|| format!("missing allocation state for {name}"))?;
            if multiple {
                let (_, ty) = state
                    .storage
                    .get(&name)
                    .cloned()
                    .ok_or_else(|| format!("missing allocation storage for {name}"))?;
                if !matches!(ty, ScalarType::RuntimeArray { .. }) {
                    return Err(format!("invalid allocation target {name}"));
                }
                let block = state
                    .builder
                    .get_insert_block()
                    .ok_or_else(|| "missing invalidation block".to_owned())?;
                let function = block
                    .get_parent()
                    .ok_or_else(|| "missing invalidation function".to_owned())?;
                let update = context.append_basic_block(function, "invalidate.update");
                let next = context.append_basic_block(function, "invalidate.next");
                state
                    .builder
                    .build_conditional_branch(selected, update, next)
                    .map_err(builder_error)?;
                state.builder.position_at_end(update);
                state
                    .builder
                    .build_store(live, context.bool_type().const_zero())
                    .map_err(builder_error)?;
                state
                    .builder
                    .build_unconditional_branch(next)
                    .map_err(builder_error)?;
                state.builder.position_at_end(next);
            } else {
                state
                    .builder
                    .build_store(live, context.bool_type().const_zero())
                    .map_err(builder_error)?;
            }
        }
        return Ok(EmitValue::Unit);
    }
    if operation == CoreOperationId::Free {
        if !matches!(inputs, InvalidationInputs::Free) || arguments.len() != 1 {
            return Err("inconsistent checked core.free inputs".to_owned());
        }
        if let [ScalarExpression::Name { name, .. }] = arguments {
            if let Some(owner) = state.automatic_return_result_owners.get(name) {
                let aggregate = owner.aggregate_type.clone();
                let (slot, _) = state.storage.get(name).cloned()
                    .ok_or("checked result release has no owning storage binding")?;
                let function = state.builder.get_insert_block().and_then(|block| block.get_parent())
                    .ok_or("checked result release outside a function")?;
                let retire = context.append_basic_block(function, "returned.explicit.release");
                let resume = context.append_basic_block(function, "returned.explicit.done");
                let present = state.builder.build_is_not_null(address, "returned_has_address")
                    .map_err(builder_error)?;
                let condition = if let Some(owned) = state.checked_owner_flags.get(name).copied() {
                    state.builder.build_and(present, owned, "returned_has_owner").map_err(builder_error)?
                } else { present };
                state.builder.build_conditional_branch(condition, retire, resume).map_err(builder_error)?;
                state.builder.position_at_end(retire);
                let release = state.checked_release_receipts.get(name).copied()
                    .unwrap_or_else(|| owner_receipt::OwnerReceipt::standard(context, condition).release);
                // The current ABI supplies only whole-object owner receipts.
                // A projected owner must instead supply its original base and
                // type from the allocation site before reaching this routine.
                let backing = owner_receipt::ReturnedBacking::from_allocation(address, &aggregate, release);
                owner_receipt::retire_returned_storage(context, state, backing)?;
                state.builder.build_store(slot, address.get_type().const_null()).map_err(builder_error)?;
                state.builder.build_unconditional_branch(resume).map_err(builder_error)?;
                state.builder.position_at_end(resume);
                return Ok(EmitValue::Unit);
            }
        }
        if let [candidate] = candidates.as_slice() {
            if candidate.place.projections.is_empty()
                && candidate.place.binding.kind == ReferenceBindingKind::ModuleStorage
            {
                let storage = match &candidate.place.place {
                    ScalarPlace::Name { name, .. } =>
                        state.globals.get(name).map(|(global, ty)| (*global, ty.clone())),
                    target @ ScalarPlace::Field { .. } =>
                        memory::namespace_place_storage(state, target, project)
                            .transpose()?.and_then(|(global, ty)| global.map(|slot| (slot, ty))),
                    _ => None,
                };
                if let Some((global, ty)) = storage {
                    let anchor = global.as_pointer_value();
                    if state.globals.2.contains(&anchor) || state.project_names.is_some_and(|names|
                        names.scopes.iter().any(|scope| scope.globals.2.contains(&anchor)))
                    {
                        ownership::finish_module_nominal(context, state, global, &ty)?;
                        return Ok(EmitValue::Unit);
                    }
                }
            }
        }
        let projected = candidates.iter().filter(|candidate| !candidate.place.projections.is_empty())
            .find_map(|candidate| match memory::qualified_projected_place_type(state, &candidate.place.place, project) {
                Ok(Some(ty @ ScalarType::RuntimeArray { .. })) => Some(Ok(ty)),
                Ok(_) => None,
                Err(error) => Some(Err(error)),
            }).transpose()?;
        if let Some(ty) = projected {
            for candidate in &candidates {
                let selected = memory::qualified_projected_place_type(state, &candidate.place.place, project)?;
                if !selected.is_some_and(|selected| crate::scalar::scalar_type_equal(&ty, &selected)) {
                    return Err("checked array release has inconsistent candidate storage".into());
                }
            }
            // Use the already evaluated checked reference once. Rebuilding
            // a projected place could evaluate an authored index twice.
            runtime_array::drop_inline_owners(context, state, address, &ty)?;
            return Ok(EmitValue::Unit);
        }
        let owners = core_effect_owners(context, state, address, &candidates, project)?;
        let multiple = owners.len() > 1;
        for (name, selected) in owners {
            let (slot, ty) = state.storage.get(&name).cloned()
                .ok_or_else(|| format!("missing checked release storage for {name}"))?;
            let object = state.storage.named_object_owners.get(&slot).copied();
            if object.is_none()
                && (!matches!(ty, ScalarType::RuntimeArray { .. })
                    || state.runtime_array_owners.get(&name) != Some(&true))
            {
                return Err(format!("checked core.free requires an owning allocation: {name}"));
            }
            let live_slot = state.runtime_array_live.get(&name).copied();
            let next = if multiple {
                let function = state.builder.get_insert_block().and_then(|block| block.get_parent())
                    .ok_or("missing checked release function")?;
                let update = context.append_basic_block(function, "checked_release.selected");
                let next = context.append_basic_block(function, "checked_release.next");
                state.builder.build_conditional_branch(selected, update, next).map_err(builder_error)?;
                state.builder.position_at_end(update);
                Some((function, next))
            } else {
                None
            };
            if let Some((object, live)) = object {
                object.finish(context, state, live, &ty)?;
                if let Some((_, next)) = next {
                    state.builder.build_unconditional_branch(next).map_err(builder_error)?;
                    state.builder.position_at_end(next);
                }
                continue;
            }
            let descriptor = state.builder.build_load(
                super::runtime_array::descriptor_type(context), slot, "checked_release_descriptor",
            ).map_err(builder_error)?.into_struct_value();
            let backing = super::runtime_array::data_named(state.builder, descriptor.into(), "checked_release_backing")?;
            if let Some((function, next)) = next {
                let live = if let Some(slot) = live_slot {
                    state.builder.build_load(context.bool_type(), slot, "checked_release_live")
                        .map_err(builder_error)?.into_int_value()
                } else {
                    state.builder.build_is_not_null(backing, "checked_release_live").map_err(builder_error)?
                };
                let release = context.append_basic_block(function, "checked_release.live");
                state.builder.build_conditional_branch(live, release, next).map_err(builder_error)?;
                state.builder.position_at_end(release);
            }
            super::runtime_array::release_backing(context, state, backing, Some(descriptor))?;
            state.builder.build_store(slot, descriptor.get_type().const_zero()).map_err(builder_error)?;
            if let Some(slot) = live_slot {
                state.builder.build_store(slot, context.bool_type().const_zero()).map_err(builder_error)?;
            }
            if let Some((_, next)) = next {
                state.builder.build_unconditional_branch(next).map_err(builder_error)?;
                state.builder.position_at_end(next);
            }
        }
        return Ok(EmitValue::Unit);
    }
    let InvalidationInputs::Rebind {
        raw_address,
        length,
        ..
    } = inputs
    else {
        return Err("inconsistent core.rebind inputs".to_owned());
    };
    if operation != CoreOperationId::Rebind
        || arguments.len() != 3
        || arguments[1] != raw_address
        || arguments[2] != length
    {
        return Err("core.rebind inputs differ from resolved CFG event".to_owned());
    }
    let raw = take_basic(match project {
        Some(scope) => {
            emit_project_expression(context, state, &arguments[1], scope.module, scope.modules)?
        }
        None => emit_expression(context, state, &arguments[1])?,
    })?
    .into_pointer_value();
    let length = take_basic(match project {
        Some(scope) => emit_project_typed_expression(
            context,
            state,
            &arguments[2],
            &ScalarType::U64,
            scope.module,
            scope.modules,
        )?,
        None => emit_typed_expression(context, state, &arguments[2], &ScalarType::U64)?,
    })?
    .into_int_value();
    let pointer = raw;
    let owners = core_effect_owners(context, state, address, &candidates, project)?;
    let multiple = owners.len() > 1;
    for (name, selected) in owners {
        let (slot, ty) = state
            .storage
            .get(&name)
            .cloned()
            .ok_or_else(|| format!("missing rebind storage for {name}"))?;
        if !matches!(ty, ScalarType::RuntimeArray { .. })
            || state.runtime_array_allocations.get(&name) != Some(&false)
        {
            return Err(format!(
                "core.rebind requires writable runtime allocation {name}"
            ));
        }
        let descriptor = super::runtime_array::descriptor(context, state.builder, pointer, length)?;
        if multiple {
            let current = state
                .builder
                .get_insert_block()
                .ok_or_else(|| "missing rebind block".to_owned())?;
            let function = current
                .get_parent()
                .ok_or_else(|| "missing rebind function".to_owned())?;
            let update = context.append_basic_block(function, "rebind.update");
            let next = context.append_basic_block(function, "rebind.next");
            state
                .builder
                .build_conditional_branch(selected, update, next)
                .map_err(builder_error)?;
            state.builder.position_at_end(update);
            state
                .builder
                .build_store(slot, descriptor)
                .map_err(builder_error)?;
            state
                .builder
                .build_unconditional_branch(next)
                .map_err(builder_error)?;
            state.builder.position_at_end(next);
        } else {
            state
                .builder
                .build_store(slot, descriptor)
                .map_err(builder_error)?;
        }
    }
    Ok(EmitValue::Unit)
}

fn emit_core_free_all<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    call: &ScalarExpression,
    arguments: &[ScalarExpression],
    span: wosy_syntax::ByteSpan,
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    let [allocator] = arguments else { return Err("checked core.free_all lost its allocator".into()); };
    let project = match path {
        ExpressionPath::Single => None,
        ExpressionPath::Project { module, modules } => Some(ProjectCallScope { module, modules }),
    };
    let ty = if let Some(ty) = state.body_call_nodes
        .and_then(|nodes| nodes.checked_expression_type(allocator)) {
        ty.clone()
    } else if let Some(ty) = state.initializer_nodes
        .and_then(|nodes| nodes.checked_argument_types(call))
        .and_then(|types| match types { [ty] => Some(ty), _ => None }) {
        ty.clone()
    } else {
        match allocator {
            ScalarExpression::Name { name, .. } => state.storage.get(name).map(|(_, ty)| ty.clone())
                .or_else(|| state.globals.get(name).map(|(_, ty)| ty.clone())),
            ScalarExpression::Member { receiver, name, .. } => struct_member_place(state, receiver, name)?
                .and_then(|place| memory::qualified_projected_place_type(state, &place, project).ok().flatten()),
            ScalarExpression::Dereference { place, .. } => assignment_place_type(state, place),
            ScalarExpression::Call { .. } => state.prepared_call_output(allocator)?,
            _ => None,
        }.ok_or("missing checked allocator operand type")?
    };
    let ScalarType::Struct(id) = ty else { return Err("checked core.free_all lost its allocator type".into()); };
    let record = structure(state.structs, id)?;
    let field = crate::scalar::allocator_protocol_field(record, "free_all")
        .ok_or("checked allocator lost its exact free_all field")?;
    let (field_id, signature) = (field.id.clone(), field.ty.clone());
    let base = take_basic(path.emit(context, state, allocator)?)?.into_pointer_value();
    ownership::finish_region_members(context, state, base)?;
    let location = memory::resolved_field_pointer(context, state, base, &field_id)?;
    callable_value::invoke(context, state, location, &signature, span, &[], project)
}

// Native and Wasi have one global storage domain within the target
// executable. The token is opaque; only region constructors can produce it.
fn emit_core_global_region<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
) -> Result<EmitValue<'ctx>, String> {
    let anchor = state.module.get_global(CORE_GLOBAL_REGION_SYMBOL).unwrap_or_else(|| {
        let anchor = state.module.add_global(context.i8_type(), None, CORE_GLOBAL_REGION_SYMBOL);
        anchor.set_initializer(&context.i8_type().const_zero());
        anchor.set_constant(true);
        anchor.set_linkage(Linkage::Internal);
        anchor
    });
    Ok(EmitValue::Basic(anchor.as_pointer_value().into()))
}

fn emit_core_alloc<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    arguments: &[ScalarExpression],
) -> Result<EmitValue<'ctx>, String> {
    declare_core_runtime(context, state.module);
    let [size, alignment, region] = arguments else {
        return Err("core.alloc has invalid argument arity".to_owned());
    };
    let size = take_basic(emit_typed_expression(
        context,
        state,
        size,
        &ScalarType::U64,
    )?)?;
    let alignment = take_basic(emit_typed_expression(
        context,
        state,
        alignment,
        &ScalarType::U64,
    )?)?;
    // Preserve evaluation of the supplied region before the allocation,
    // even though the Native/Wasi runtime already operates on this domain.
    let _domain = take_basic(emit_expression(context, state, region)?)?.into_pointer_value();
    emit_core_alloc_values(context, state, size, alignment)
}

fn emit_core_alloc_project<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    arguments: &[ScalarExpression],
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    declare_core_runtime(context, state.module);
    let [size, alignment, region] = arguments else {
        return Err("core.alloc has invalid argument arity".to_owned());
    };
    let size = take_basic(emit_project_typed_expression(
        context,
        state,
        size,
        &ScalarType::U64,
        module,
        modules,
    )?)?;
    let alignment = take_basic(emit_project_typed_expression(
        context,
        state,
        alignment,
        &ScalarType::U64,
        module,
        modules,
    )?)?;
    // Preserve evaluation of the supplied region before the allocation,
    // even though the Native/Wasi runtime already operates on this domain.
    let _domain = take_basic(emit_project_expression(context, state, region, module, modules)?)?.into_pointer_value();
    emit_core_alloc_values(context, state, size, alignment)
}

fn emit_core_alloc_values<'ctx, 'module>(
    _context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    size: BasicValueEnum<'ctx>,
    alignment: BasicValueEnum<'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    let allocator = state
        .module
        .get_function(CORE_ALLOC_SYMBOL)
        .ok_or_else(|| "core allocation runtime declaration is missing".to_owned())?;
    let pointer = state
        .builder
        .build_call(allocator, &[size.into(), alignment.into()], "allocation")
        .map_err(builder_error)?
        .try_as_basic_value()
        .basic()
        .ok_or_else(|| "core allocation runtime returned no pointer".to_owned())?
        .into_pointer_value();
    Ok(EmitValue::Basic(pointer.into()))
}

fn emit_core_free<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    arguments: &[ScalarExpression],
) -> Result<EmitValue<'ctx>, String> {
    declare_core_runtime(context, state.module);
    if let [pointer, region] = arguments {
        let value = if matches!(pointer, ScalarExpression::Name { name, .. } if name == "null") {
            emit_typed_expression(context, state, pointer, &ScalarType::RawPointer(Box::new(ScalarType::U8)))?
        } else {
            emit_expression(context, state, pointer)?
        };
        let address = take_basic(value)?.into_pointer_value();
        let _domain = take_basic(emit_expression(context, state, region)?)?.into_pointer_value();
        return emit_core_free_value(context, state, address);
    }
    let [pointer] = arguments else {
        return Err("core.free has invalid argument arity".to_owned());
    };
    let target = pointer_target_type(state, pointer, None);
    let value = take_basic(emit_expression(context, state, pointer)?)?.into_pointer_value();
    if let Some(ty @ ScalarType::RuntimeArray { .. }) = target {
        super::runtime_array::drop_inline_owners(context, state, value, &ty)?;
        return Ok(EmitValue::Unit);
    }
    emit_core_free_value(context, state, value)
}

fn emit_core_free_project<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    arguments: &[ScalarExpression],
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    declare_core_runtime(context, state.module);
    if let [pointer, region] = arguments {
        let value = if matches!(pointer, ScalarExpression::Name { name, .. } if name == "null") {
            emit_project_typed_expression(context, state, pointer, &ScalarType::RawPointer(Box::new(ScalarType::U8)), module, modules)?
        } else {
            emit_project_expression(context, state, pointer, module, modules)?
        };
        let address = take_basic(value)?.into_pointer_value();
        let _domain = take_basic(emit_project_expression(context, state, region, module, modules)?)?.into_pointer_value();
        return emit_core_free_value(context, state, address);
    }
    let [pointer] = arguments else {
        return Err("core.free has invalid argument arity".to_owned());
    };
    let target = pointer_target_type(state, pointer, Some(ProjectCallScope { module, modules }));
    let value = take_basic(emit_project_expression(
        context, state, pointer, module, modules,
    )?)?
    .into_pointer_value();
    if let Some(ty @ ScalarType::RuntimeArray { .. }) = target {
        super::runtime_array::drop_inline_owners(context, state, value, &ty)?;
        return Ok(EmitValue::Unit);
    }
    emit_core_free_value(context, state, value)
}

fn emit_core_free_value<'ctx, 'module>(
    _context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    value: PointerValue<'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    let deallocator = state
        .module
        .get_function(CORE_FREE_SYMBOL)
        .ok_or_else(|| "core free runtime declaration is missing".to_owned())?;
    let pointer = value;
    state
        .builder
        .build_call(deallocator, &[pointer.into()], "free")
        .map_err(builder_error)?;
    Ok(EmitValue::Unit)
}

fn emit_core_array_len<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    arguments: &[ScalarExpression],
    project: Option<ProjectCallScope<'_>>,
) -> Result<EmitValue<'ctx>, String> {
    let [reference] = arguments else { return Err("invalid array_len argument count".into()) };
    let target = pointer_target_type(state, reference, project)
        .ok_or("missing typed array_len reference")?;
    let address = take_basic(match project {
        Some(scope) => emit_project_expression(context, state, reference, scope.module, scope.modules)?,
        None => emit_expression(context, state, reference)?,
    })?.into_pointer_value();
    if !matches!(reference, ScalarExpression::CheckedAddress { .. }) {
        emit_checked_access_call(state, CHECKED_NON_NULL, &[address.into()], &[address.get_type().into()])?;
    }
    let extent = match target {
        ScalarType::Array { length, .. } => context.i64_type().const_int(length, false),
        ScalarType::RuntimeArray { .. } => {
            let descriptor = state.builder.build_load(
                super::runtime_array::descriptor_type(context), address, "len_array",
            ).map_err(builder_error)?;
            super::runtime_array::extent(state.builder, descriptor)?
        }
        _ => return Err("array_len reference has no array target".into()),
    };
    Ok(EmitValue::Basic(extent.into()))
}

fn emit_core_system_panic<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    arguments: &[ScalarExpression],
) -> Result<EmitValue<'ctx>, String> {
    if !arguments.is_empty() {
        return Err("core.system_panic has invalid argument arity".to_owned());
    }
    declare_core_runtime(context, state.module);
    let panic = state
        .module
        .get_function(CORE_SYSTEM_PANIC_SYMBOL)
        .ok_or_else(|| "core system-panic runtime declaration is missing".to_owned())?;
    state
        .builder
        .build_call(panic, &[], "system_panic")
        .map_err(builder_error)?;
    Ok(EmitValue::Unit)
}

fn emit_int_conversion<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    operation: &str,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
) -> Result<EmitValue<'ctx>, String> {
    let [type_argument] = type_arguments else {
        return Err(format!("core.{operation} has invalid type argument arity"));
    };
    let [value] = arguments else {
        return Err(format!("core.{operation} has invalid argument arity"));
    };
    let source = integer_conversion_source_type(state, value, None)?;
    let destination = &type_argument.ty;
    let value =
        take_basic(emit_typed_expression(context, state, value, &source)?)?.into_int_value();
    let converted = if operation == "int_trunc" {
        state
            .builder
            .build_int_truncate(value, integer_type(context, destination)?, "int_trunc")
    } else if is_signed_integer_type(&source) {
        state
            .builder
            .build_int_s_extend(value, integer_type(context, destination)?, "int_extend")
    } else {
        state
            .builder
            .build_int_z_extend(value, integer_type(context, destination)?, "int_extend")
    }
    .map_err(builder_error)?;
    Ok(EmitValue::Basic(converted.into()))
}

fn is_bitcast_scalar_type(ty: &ScalarType) -> bool {
    integer_width(ty).is_some()
        || matches!(
            ty,
            ScalarType::Char | ScalarType::Bool | ScalarType::F32 | ScalarType::F64
        )
}

fn llvm_packed_bitcast_backing<'a>(state: &EmitState<'_, 'a>, ty: &ScalarType) -> Option<&'a ScalarType> {
    let ScalarType::Struct(id) = ty else { return None };
    state.structs.iter().copied().find(|entry| entry.id == *id)?.bit_backing.as_ref()
}

fn emit_bitcast_value<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    value: BasicValueEnum<'ctx>,
    source: &ScalarType,
    destination: &ScalarType,
) -> Result<EmitValue<'ctx>, String> {
    if let Some(backing) = llvm_packed_bitcast_backing(state, source) {
        if !crate::scalar::scalar_type_equal(backing, destination) {
            return Err("packed bit cast destination does not match its backing integer".into());
        }
        let raw = state.builder.build_load(
            integer_type(context, backing)?, value.into_pointer_value(), "packed_bitcast_read",
        ).map_err(builder_error)?;
        return Ok(EmitValue::Basic(raw));
    }
    if let Some(backing) = llvm_packed_bitcast_backing(state, destination) {
        if !crate::scalar::scalar_type_equal(backing, source) {
            return Err("packed bit cast source does not match its backing integer".into());
        }
        let slot = entry_storage_alloca(context, state, destination, "packed_bitcast_storage")?;
        state.builder.build_store(slot, value).map_err(builder_error)?;
        return Ok(EmitValue::Basic(slot.into()));
    }
    let converted = state.builder.build_bit_cast(
        value, basic_type(context, destination, state.target_layout)?, "bitcast",
    ).map_err(builder_error)?;
    Ok(EmitValue::Basic(converted))
}

fn bitcast_source_type(
    state: &EmitState<'_, '_>,
    expression: &ScalarExpression,
    project_module: Option<&ScalarModule>,
) -> Result<ScalarType, String> {
    let ty = match expression {
        ScalarExpression::Member { .. }
            if state.prepared_render && state.initializer_nodes.is_some() =>
        {
            prepared_initializer_member(state, expression)?.map(|member| member.ty.clone())
        }
        ScalarExpression::Name { name, .. } => state
            .storage
            .get(name)
            .map(|(_, ty)| ty.clone())
            .or_else(|| state.globals.get(name).map(|(_, ty)| ty.clone())),
        ScalarExpression::Member { receiver, name, .. } => {
            match struct_member_place(state, receiver, name)? {
                Some(crate::ScalarPlace::Field {
                    field: ScalarFieldReference::Resolved(field),
                    ..
                }) => structure(state.structs, field.structure.clone())?
                    .fields
                    .get(field.index)
                    .filter(|candidate| candidate.id == field)
                    .map(|field| field.ty.clone()),
                Some(_) | None => None,
            }
        }
        ScalarExpression::Dereference { place, .. } => assignment_place_type(state, place),
        ScalarExpression::Integer { .. } => Some(ScalarType::I32),
        ScalarExpression::Char { .. } => Some(ScalarType::Char),
        ScalarExpression::Boolean { .. } => Some(ScalarType::Bool),
        ScalarExpression::Float { .. } => Some(ScalarType::F64),
        ScalarExpression::Unary { operand, .. } => {
            bitcast_source_type(state, operand, project_module).ok()
        }
        ScalarExpression::Binary { left, .. } => {
            bitcast_source_type(state, left, project_module).ok()
        }
        ScalarExpression::Call { .. } if state.has_prepared_calls() => {
            state.prepared_call_output(expression)?
        }
        ScalarExpression::Call {
            receiver,
            name,
            type_arguments,
            ..
        } if receiver.as_deref() == Some("core")
            && matches!(
                name.as_str(),
                "int_trunc"
                    | "int_extend"
                    | "uint_to_float"
                    | "sint_to_float"
                    | "float_to_sint_trunc"
                    | "float_to_uint_trunc"
                    | "float_trunc"
                    | "float_extend"
                    | "bitcast"
            ) =>
        {
            type_arguments.first().map(|argument| argument.ty.clone())
        }
        ScalarExpression::Call {
            receiver,
            name,
            type_arguments,
            ..
        } => {
            let qualified = receiver.as_ref().map_or_else(
                || {
                    project_module.map_or_else(
                        || name.clone(),
                        |module| project_function_name(&module.source, name),
                    )
                },
                |receiver| format!("{receiver}.{name}"),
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
                .map(|output| output.ty.clone())
        }
        _ => None,
    };
    ty.filter(|ty| is_bitcast_scalar_type(ty) || llvm_packed_bitcast_backing(state, ty).is_some())
        .ok_or_else(|| "core bitcast has an unknown source type".to_owned())
}

fn emit_bitcast<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    operation: &str,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
) -> Result<EmitValue<'ctx>, String> {
    let [type_argument] = type_arguments else {
        return Err(format!("core.{operation} has invalid type argument arity"));
    };
    let [value] = arguments else {
        return Err(format!("core.{operation} has invalid argument arity"));
    };
    let source = bitcast_source_type(state, value, None)?;
    let destination = &type_argument.ty;
    let value = take_basic(emit_typed_expression(context, state, value, &source)?)?;
    emit_bitcast_value(context, state, value, &source, destination)
}
fn emit_int_conversion_project<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    operation: &str,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    let [type_argument] = type_arguments else {
        return Err(format!("core.{operation} has invalid type argument arity"));
    };
    let [value] = arguments else {
        return Err(format!("core.{operation} has invalid argument arity"));
    };
    let source = integer_conversion_source_type(state, value, Some(module))?;
    let destination = &type_argument.ty;
    let value = take_basic(emit_project_typed_expression(
        context, state, value, &source, module, modules,
    )?)?
    .into_int_value();
    let converted = if operation == "int_trunc" {
        state
            .builder
            .build_int_truncate(value, integer_type(context, destination)?, "int_trunc")
    } else if is_signed_integer_type(&source) {
        state
            .builder
            .build_int_s_extend(value, integer_type(context, destination)?, "int_extend")
    } else {
        state
            .builder
            .build_int_z_extend(value, integer_type(context, destination)?, "int_extend")
    }
    .map_err(builder_error)?;
    Ok(EmitValue::Basic(converted.into()))
}

fn emit_bitcast_project<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    operation: &str,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    let [type_argument] = type_arguments else {
        return Err(format!("core.{operation} has invalid type argument arity"));
    };
    let [value] = arguments else {
        return Err(format!("core.{operation} has invalid argument arity"));
    };
    let source = bitcast_source_type(state, value, Some(module))?;
    let destination = &type_argument.ty;
    let value = take_basic(emit_project_typed_expression(
        context, state, value, &source, module, modules,
    )?)?;
    emit_bitcast_value(context, state, value, &source, destination)
}
fn emit_core_pointer_cast<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    operation: &str,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
) -> Result<EmitValue<'ctx>, String> {
    let [type_argument] = type_arguments else {
        return Err(format!("core.{operation} has invalid type argument arity"));
    };
    let [value] = arguments else {
        return Err(format!("core.{operation} has invalid argument arity"));
    };
    emit_pointer_cast_operand(context, state, value, &type_argument.ty, ExpressionPath::Single)
}

fn emit_core_pointer_cast_project<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    operation: &str,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    let [type_argument] = type_arguments else {
        return Err(format!("core.{operation} has invalid type argument arity"));
    };
    let [value] = arguments else {
        return Err(format!("core.{operation} has invalid argument arity"));
    };
    emit_pointer_cast_operand(context, state, value, &type_argument.ty, ExpressionPath::Project { module, modules })
}

fn emit_pointer_cast_operand<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    value: &ScalarExpression,
    destination: &ScalarType,
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    let data_cast = match (value, destination) {
        (ScalarExpression::RawAddress { place, .. }, ScalarType::RawPointer(inner))
            if !matches!(inner.as_ref(), ScalarType::RuntimeArray { .. }) => {
            let project = match path {
                ExpressionPath::Single => None,
                ExpressionPath::Project { module, modules } => Some(ProjectCallScope { module, modules }),
            };
            matches!(memory::qualified_projected_place_type(state, place, project)?,
                Some(ScalarType::RuntimeArray { .. }))
        }
        _ => false,
    };
    let mut address = take_basic(path.emit(context, state, value)?)?;
    if data_cast {
        // In an explicit array-to-raw-storage conversion, the storage is
        // the actual elements, not the compiler's private length receipt.
        let descriptor = state.builder.build_load(
            runtime_array::descriptor_type(context), address.into_pointer_value(), "raw_array_storage",
        ).map_err(builder_error)?;
        address = runtime_array::data(state.builder, descriptor)?.into();
    }
    emit_core_pointer_cast_values(context, state, address, destination)
}

fn emit_core_pointer_cast_values<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    value: BasicValueEnum<'ctx>,
    destination: &ScalarType,
) -> Result<EmitValue<'ctx>, String> {
    let converted = state
        .builder
        .build_bit_cast(
            value,
            basic_type(context, destination, state.target_layout)?,
            "pointer_cast",
        )
        .map_err(builder_error)?;
    Ok(EmitValue::Basic(converted))
}
fn emit_float_conversion<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    operation: &str,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
) -> Result<EmitValue<'ctx>, String> {
    let [type_argument] = type_arguments else {
        return Err(format!("core.{operation} has invalid type argument arity"));
    };
    let [value] = arguments else {
        return Err(format!("core.{operation} has invalid argument arity"));
    };
    let destination = &type_argument.ty;
    match operation {
        "uint_to_float" | "sint_to_float" => {
            let source = integer_conversion_source_type(state, value, None)?;
            let value = take_basic(emit_typed_expression(context, state, value, &source)?)?
                .into_int_value();
            let converted = if is_signed_integer_type(&source) {
                state.builder.build_signed_int_to_float(
                    value,
                    float_type(context, destination)?,
                    operation,
                )
            } else {
                state.builder.build_unsigned_int_to_float(
                    value,
                    float_type(context, destination)?,
                    operation,
                )
            }
            .map_err(builder_error)?;
            Ok(EmitValue::Basic(converted.into()))
        }
        "float_to_sint_trunc" | "float_to_uint_trunc" => {
            let source = float_conversion_source_type(state, value, None)?;
            let value = take_basic(emit_typed_expression(context, state, value, &source)?)?
                .into_float_value();
            let converted = if is_signed_integer_type(destination) {
                state.builder.build_float_to_signed_int(
                    value,
                    integer_type(context, destination)?,
                    operation,
                )
            } else {
                state.builder.build_float_to_unsigned_int(
                    value,
                    integer_type(context, destination)?,
                    operation,
                )
            }
            .map_err(builder_error)?;
            Ok(EmitValue::Basic(converted.into()))
        }
        "float_trunc" => {
            let source = float_conversion_source_type(state, value, None)?;
            let value = take_basic(emit_typed_expression(context, state, value, &source)?)?
                .into_float_value();
            let converted = state
                .builder
                .build_float_trunc(value, float_type(context, destination)?, operation)
                .map_err(builder_error)?;
            Ok(EmitValue::Basic(converted.into()))
        }
        "float_extend" => {
            let source = float_conversion_source_type(state, value, None)?;
            let value = take_basic(emit_typed_expression(context, state, value, &source)?)?
                .into_float_value();
            let converted = state
                .builder
                .build_float_ext(value, float_type(context, destination)?, operation)
                .map_err(builder_error)?;
            Ok(EmitValue::Basic(converted.into()))
        }
        _ => Err(format!(
            "core.{operation} is not a floating-point conversion"
        )),
    }
}

fn emit_float_conversion_project<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    operation: &str,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    let [type_argument] = type_arguments else {
        return Err(format!("core.{operation} has invalid type argument arity"));
    };
    let [value] = arguments else {
        return Err(format!("core.{operation} has invalid argument arity"));
    };
    let destination = &type_argument.ty;
    match operation {
        "uint_to_float" | "sint_to_float" => {
            let source = integer_conversion_source_type(state, value, Some(module))?;
            let value = take_basic(emit_project_typed_expression(
                context, state, value, &source, module, modules,
            )?)?
            .into_int_value();
            let converted = if is_signed_integer_type(&source) {
                state.builder.build_signed_int_to_float(
                    value,
                    float_type(context, destination)?,
                    operation,
                )
            } else {
                state.builder.build_unsigned_int_to_float(
                    value,
                    float_type(context, destination)?,
                    operation,
                )
            }
            .map_err(builder_error)?;
            Ok(EmitValue::Basic(converted.into()))
        }
        "float_to_sint_trunc" | "float_to_uint_trunc" => {
            let source = float_conversion_source_type(state, value, Some(module))?;
            let value = take_basic(emit_project_typed_expression(
                context, state, value, &source, module, modules,
            )?)?
            .into_float_value();
            let converted = if is_signed_integer_type(destination) {
                state.builder.build_float_to_signed_int(
                    value,
                    integer_type(context, destination)?,
                    operation,
                )
            } else {
                state.builder.build_float_to_unsigned_int(
                    value,
                    integer_type(context, destination)?,
                    operation,
                )
            }
            .map_err(builder_error)?;
            Ok(EmitValue::Basic(converted.into()))
        }
        "float_trunc" => {
            let source = float_conversion_source_type(state, value, Some(module))?;
            let value = take_basic(emit_project_typed_expression(
                context, state, value, &source, module, modules,
            )?)?
            .into_float_value();
            let converted = state
                .builder
                .build_float_trunc(value, float_type(context, destination)?, operation)
                .map_err(builder_error)?;
            Ok(EmitValue::Basic(converted.into()))
        }
        "float_extend" => {
            let source = float_conversion_source_type(state, value, Some(module))?;
            let value = take_basic(emit_project_typed_expression(
                context, state, value, &source, module, modules,
            )?)?
            .into_float_value();
            let converted = state
                .builder
                .build_float_ext(value, float_type(context, destination)?, operation)
                .map_err(builder_error)?;
            Ok(EmitValue::Basic(converted.into()))
        }
        _ => Err(format!(
            "core.{operation} is not a floating-point conversion"
        )),
    }
}

fn emit_core_offset<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
) -> Result<EmitValue<'ctx>, String> {
    let [type_argument] = type_arguments else {
        return Err("core.offset has invalid type argument arity".to_owned());
    };
    let [pointer, count] = arguments else {
        return Err("core.offset has invalid argument arity".to_owned());
    };
    let pointer = take_basic(emit_expression(context, state, pointer)?)?.into_pointer_value();
    let count = take_basic(emit_typed_expression(
        context,
        state,
        count,
        &ScalarType::I64,
    )?)?
    .into_int_value();
    emit_core_offset_values(context, state, pointer, count, &type_argument.ty)
}

fn emit_core_offset_project<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    let [type_argument] = type_arguments else {
        return Err("core.offset has invalid type argument arity".to_owned());
    };
    let [pointer, count] = arguments else {
        return Err("core.offset has invalid argument arity".to_owned());
    };
    let pointer = take_basic(emit_project_expression(
        context, state, pointer, module, modules,
    )?)?
    .into_pointer_value();
    let count = take_basic(emit_project_typed_expression(
        context,
        state,
        count,
        &ScalarType::I64,
        module,
        modules,
    )?)?
    .into_int_value();
    emit_core_offset_values(context, state, pointer, count, &type_argument.ty)
}

fn emit_core_offset_values<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    pointer: PointerValue<'ctx>,
    count: inkwell::values::IntValue<'ctx>,
    pointee: &ScalarType,
) -> Result<EmitValue<'ctx>, String> {
    let element = storage_type(context, pointee, state.layouts, state.target_layout)?;
    let base = pointer;
    let advanced = unsafe {
        state
            .builder
            .build_in_bounds_gep(element, base, &[count], "offset")
    }
    .map_err(builder_error)?;
    Ok(EmitValue::Basic(advanced.into()))
}

fn emit_core_store<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    let [type_argument] = type_arguments else {
        return Err("checked core.store lost its pointee type".into());
    };
    let [pointer, value] = arguments else {
        return Err("checked core.store lost its pointer or value".into());
    };
    let ty = match state.generic_substitutions {
        Some(types) => crate::scalar::substitute_type(&type_argument.ty, types),
        None => type_argument.ty.clone(),
    };
    let pointer = take_basic(path.emit(context, state, pointer)?)?.into_pointer_value();
    let value = match path {
        ExpressionPath::Single => emit_typed_expression(context, state, value, &ty)?,
        ExpressionPath::Project { module, modules } =>
            emit_project_typed_expression(context, state, value, &ty, module, modules)?,
    };
    // A raw store uses the author's address directly. Ordinary value typing
    // and move transport are unchanged; no checked-place guard is inserted.
    store_value(context, state, pointer, &ty, value)?;
    Ok(EmitValue::Unit)
}

fn emit_core_load<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
) -> Result<EmitValue<'ctx>, String> {
    let [type_argument] = type_arguments else {
        return Err("core.load has invalid type argument arity".to_owned());
    };
    let [pointer] = arguments else {
        return Err("core.load has invalid argument arity".to_owned());
    };
    let pointer = take_basic(emit_expression(context, state, pointer)?)?.into_pointer_value();
    emit_core_load_values(context, state, pointer, &type_argument.ty)
}

fn emit_core_load_project<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    let [type_argument] = type_arguments else {
        return Err("core.load has invalid type argument arity".to_owned());
    };
    let [pointer] = arguments else {
        return Err("core.load has invalid argument arity".to_owned());
    };
    let pointer = take_basic(emit_project_expression(
        context, state, pointer, module, modules,
    )?)?
    .into_pointer_value();
    emit_core_load_values(context, state, pointer, &type_argument.ty)
}

fn emit_value_field<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    receiver: &ScalarExpression,
    project: Option<(&ScalarModule, &[&ScalarModule])>,
) -> Result<EmitValue<'ctx>, String> {
    let (field, ty) = if let Some(nodes) = state.body_call_nodes {
        let field = nodes.checked_value_field(expression)
            .ok_or_else(|| "missing checked value field identity".to_owned())?;
        let ty = nodes.checked_expression_type(expression)
            .ok_or_else(|| "missing checked value field type".to_owned())?;
        (field, ty)
    } else {
        state.initializer_nodes.and_then(|nodes| nodes.checked_value_projection(expression))
            .ok_or_else(|| "missing checked initializer field projection".to_owned())?
    };
    let base = aggregate_transfer::emit_value_field_receiver(context, state, receiver, &field.structure, project)?;
    let ScalarExpression::ValueField { indices, .. } = expression else {
        unreachable!("checked value projection belongs to its receiver");
    };
    if let Some(packed) = packed_bits::PackedField::of(state, field) {
        if !indices.is_empty() {
            return Err("a packed integer field is not an array".into());
        }
        return packed.load(context, state, base);
    }
    let mut pointer = resolved_field_pointer(context, state, base, field)?;
    if !indices.is_empty() {
        let structure = structure(state.structs, field.structure.clone())?;
        let mut array = &structure.fields.get(field.index)
            .filter(|candidate| &candidate.id == field)
            .ok_or("missing checked array field")?.ty;
        let project = project.map(|(module, modules)| ProjectCallScope { module, modules });
        for index in indices {
            let ScalarType::Array { element, .. } = array else {
                return Err("indexed value field has no checked array extent".to_owned());
            };
            pointer = memory::checked_value_field_element_pointer(context, state, array, pointer, index, project)?;
            array = element;
        }
        if !crate::scalar::scalar_type_equal(array, ty) {
            return Err("indexed value field has inconsistent checked type".to_owned());
        }
    }
    load_place_value(context, state, pointer, ty)
}

fn emit_core_load_values<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    pointer: PointerValue<'ctx>,
    pointee: &ScalarType,
) -> Result<EmitValue<'ctx>, String> {
    let base = pointer;
    if matches!(
        pointee,
        ScalarType::Struct(_) | ScalarType::Array { .. } | ScalarType::RuntimeArray { .. }
    ) {
        return Ok(EmitValue::Basic(base.into()));
    }
    let value = state
        .builder
        .build_load(
            basic_type(context, pointee, state.target_layout)?,
            base,
            "load",
        )
        .map_err(builder_error)?;
    Ok(EmitValue::Basic(value))
}

fn is_signed_integer_type(ty: &ScalarType) -> bool {
    matches!(
        ty,
        ScalarType::I8 | ScalarType::I16 | ScalarType::I32 | ScalarType::I64 | ScalarType::I128
    )
}

fn is_float_type(ty: &ScalarType) -> bool {
    matches!(ty, ScalarType::F32 | ScalarType::F64)
}

fn float_type<'ctx>(
    context: &'ctx Context,
    ty: &ScalarType,
) -> Result<inkwell::types::FloatType<'ctx>, String> {
    match ty {
        ScalarType::F32 => Ok(context.f32_type()),
        ScalarType::F64 => Ok(context.f64_type()),
        _ => Err("expected floating-point type".to_owned()),
    }
}

fn emit_core_layout_query<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    operation: &str,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
) -> Result<EmitValue<'ctx>, String> {
    let [ty] = type_arguments else {
        return Err("checked core layout query lost its type argument".into());
    };
    if !arguments.is_empty() {
        return Err("checked core layout query has unexpected value arguments".into());
    }
    let ty = match state.generic_substitutions {
        Some(types) => crate::scalar::substitute_type(&ty.ty, types),
        None => ty.ty.clone(),
    };
    let layout = query_target_layout(&ty, state)?;
    let value = if operation == "size_of" { layout.size } else { layout.alignment };
    Ok(EmitValue::Basic(context.i64_type().const_int(value, false).into()))
}

fn query_target_layout(ty: &ScalarType, state: &EmitState<'_, '_>) -> Result<crate::ScalarLayout, String> {
    match ty {
        ScalarType::Struct(id) => state.layouts.aggregate(id).and_then(|layout| layout.layout.clone())
            .ok_or_else(|| "struct has no checked target layout".into()),
        ScalarType::Enum(id) => state.layouts.enumeration(id).map(|layout| layout.layout.clone())
            .ok_or_else(|| "enum has no checked target layout".into()),
        ScalarType::Array { element, length, .. } => {
            let element = query_target_layout(element, state)?;
            let size = element.size.checked_mul(*length).ok_or("array layout exceeds the target size")?;
            Ok(crate::ScalarLayout { size, alignment: element.alignment })
        }
        _ => crate::scalar::primitive_layout_for_query(ty, state.target_layout)
            .ok_or_else(|| "core layout query requires a complete sized type".into()),
    }
}

fn emit_core_float_rounding<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    arguments: &[ScalarExpression],
    intrinsic: &str,
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    let [operand] = arguments else {
        return Err("checked core float rounding lost its operand".into());
    };
    let BasicValueEnum::FloatValue(value) = take_basic(path.emit(context, state, operand)?)? else {
        return Err("checked core float rounding did not produce a float".into());
    };
    if state.target_layout == ScalarTargetLayout::NATIVE64 {
        return emit_native_float_rounding(context, state, value, intrinsic);
    }
    let function = inkwell::intrinsics::Intrinsic::find(intrinsic)
        .and_then(|function| function.get_declaration(state.module, &[value.get_type().into()]))
        .ok_or_else(|| format!("LLVM rounding intrinsic is unavailable: {intrinsic}"))?;
    state.builder.build_call(function, &[value.into()], "round")
        .map_err(builder_error)?.try_as_basic_value().basic()
        .map(EmitValue::Basic)
        .ok_or_else(|| format!("LLVM rounding intrinsic has no result: {intrinsic}"))
}

// Native builders need not link libm or assume SSE4.1. Convert only values
// whose fraction can be nonzero, then restore the sign of a zero result.
fn emit_native_float_rounding<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    value: inkwell::values::FloatValue<'ctx>,
    intrinsic: &str,
) -> Result<EmitValue<'ctx>, String> {
    let builder = &state.builder;
    let float = value.get_type();
    let (bit_type, integral_at, sign_bit) = if float == context.f32_type() {
        (context.i32_type(), 8_388_608.0, 1u64 << 31)
    } else {
        (context.i64_type(), 4_503_599_627_370_496.0, 1u64 << 63)
    };
    let number = |value| float.const_float(value);
    let select = |condition, yes, no, name| builder.build_select(condition, yes, no, name)
        .map(|result| result.into_float_value()).map_err(builder_error);
    let compare = |predicate, left, right, name| builder.build_float_compare(predicate, left, right, name)
        .map_err(builder_error);
    let and = |left, right, name| builder.build_and(left, right, name).map_err(builder_error);
    let or = |left, right, name| builder.build_or(left, right, name).map_err(builder_error);
    let fits = and(
        compare(FloatPredicate::OGT, value, number(-integral_at), "round_above_minimum")?,
        compare(FloatPredicate::OLT, value, number(integral_at), "round_below_maximum")?,
        "round_may_have_fraction",
    )?;
    let effective = select(fits, value, number(0.0), "round_convertible_input")?;
    let truncated = builder.build_float_to_signed_int(effective, context.i64_type(), "round_integer")
        .map_err(builder_error)?;
    let integral = builder.build_signed_int_to_float(truncated, float, "round_integral")
        .map_err(builder_error)?;
    let up = || builder.build_float_add(integral, number(1.0), "round_up").map_err(builder_error);
    let down = || builder.build_float_sub(integral, number(1.0), "round_down").map_err(builder_error);
    let rounded = match intrinsic {
        "llvm.floor" => select(
            compare(FloatPredicate::OLT, effective, integral, "round_has_negative_fraction")?,
            down()?, integral, "round_floor",
        )?,
        "llvm.ceil" => select(
            compare(FloatPredicate::OGT, effective, integral, "round_has_positive_fraction")?,
            up()?, integral, "round_ceil",
        )?,
        "llvm.roundeven" => {
            let fraction = builder.build_float_sub(effective, integral, "round_fraction").map_err(builder_error)?;
            let parity = and(truncated, context.i64_type().const_int(1, false), "round_parity")?;
            let odd = builder.build_int_compare(IntPredicate::NE, parity, context.i64_type().const_zero(), "round_odd")
                .map_err(builder_error)?;
            let increment = or(
                compare(FloatPredicate::OGT, fraction, number(0.5), "round_above_half")?,
                and(compare(FloatPredicate::OEQ, fraction, number(0.5), "round_positive_tie")?, odd, "round_positive_odd")?,
                "round_increment",
            )?;
            let decrement = or(
                compare(FloatPredicate::OLT, fraction, number(-0.5), "round_below_half")?,
                and(compare(FloatPredicate::OEQ, fraction, number(-0.5), "round_negative_tie")?, odd, "round_negative_odd")?,
                "round_decrement",
            )?;
            let adjusted = select(increment, up()?, integral, "round_positive_adjustment")?;
            select(decrement, down()?, adjusted, "round_nearest_even")?
        }
        _ => return Err(format!("unexpected native rounding operation: {intrinsic}")),
    };
    let bitcast = |input: inkwell::values::FloatValue<'ctx>, name| {
        builder.build_bit_cast(input, bit_type, name).map(|value| value.into_int_value()).map_err(builder_error)
    };
    let sign = and(bitcast(value, "round_input_bits")?, bit_type.const_int(sign_bit, false), "round_original_sign")?;
    let bits = builder.build_select(
        compare(FloatPredicate::OEQ, rounded, number(0.0), "round_is_zero")?,
        sign, bitcast(rounded, "round_result_bits")?, "round_signed_bits",
    ).map_err(builder_error)?.into_int_value();
    let signed = builder.build_bit_cast(bits, float, "round_signed_zero").map_err(builder_error)?.into_float_value();
    Ok(EmitValue::Basic(select(fits, signed, value, "round_result")?.into()))
}

fn emit_core_integer_arithmetic<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    operator: &BinaryOperator,
    type_arguments: &[crate::scalar::ScalarTypeArgument],
    arguments: &[ScalarExpression],
    project: Option<ProjectCallScope<'_>>,
) -> Result<EmitValue<'ctx>, String> {
    let [requested] = type_arguments else {
        return Err("checked core integer operation lost its type argument".to_owned());
    };
    let ty = match state.generic_substitutions {
        Some(substitutions) => crate::scalar::substitute_type(&requested.ty, substitutions),
        None => requested.ty.clone(),
    };
    if integer_width(&ty).is_none() {
        return Err("specialized core arithmetic requires a concrete integer type".into());
    }
    let [left, right] = arguments else {
        return Err("checked core integer operation lost its operands".to_owned());
    };
    let mut operand = |expr| match project {
        Some(project) => emit_project_typed_expression(
            context, state, expr, &ty, project.module, project.modules,
        ),
        None => emit_typed_expression(context, state, expr, &ty),
    };
    let left = operand(left)?;
    let right = operand(right)?;
    let unsigned = matches!(ty, ScalarType::U8 | ScalarType::U16 | ScalarType::U32
        | ScalarType::U64 | ScalarType::U128);
    emit_binary_values(state, operator, left, right, unsigned)
}

fn integer_conversion_source_type(
    state: &EmitState<'_, '_>,
    expression: &ScalarExpression,
    project_module: Option<&ScalarModule>,
) -> Result<ScalarType, String> {
    let checked = state.body_call_nodes
        .and_then(|nodes| nodes.checked_expression_type(expression))
        .or_else(|| state.initializer_nodes
            .and_then(|nodes| nodes.checked_integer_conversion_source(expression)));
    if let Some(ty) = checked.filter(|ty| integer_width(ty).is_some()) {
        return Ok(ty.clone());
    }
    // Detached legacy emission may not have checked occurrence facts.
    let ty = match expression {
        ScalarExpression::Member { .. }
            if state.prepared_render && state.initializer_nodes.is_some() =>
        {
            prepared_initializer_member(state, expression)?.map(|member| member.ty.clone())
        }
        ScalarExpression::Name { name, .. } => state
            .storage
            .get(name)
            .map(|(_, ty)| ty.clone())
            .or_else(|| state.globals.get(name).map(|(_, ty)| ty.clone())),
        ScalarExpression::Member { receiver, name, .. } => {
            match struct_member_place(state, receiver, name)? {
                Some(crate::ScalarPlace::Field {
                    field: ScalarFieldReference::Resolved(field),
                    ..
                }) => structure(state.structs, field.structure.clone())?
                    .fields
                    .get(field.index)
                    .filter(|candidate| candidate.id == field)
                    .map(|field| field.ty.clone()),
                Some(_) | None => None,
            }
        }
        ScalarExpression::Dereference { place, .. } => assignment_place_type(state, place),
        ScalarExpression::Integer { .. } => Some(ScalarType::I32),
        ScalarExpression::Unary { operand, .. } => {
            integer_conversion_source_type(state, operand, project_module).ok()
        }
        ScalarExpression::Binary { left, .. } => {
            integer_conversion_source_type(state, left, project_module).ok()
        }
        ScalarExpression::Call { .. } if state.has_prepared_calls() => {
            state.prepared_call_output(expression)?
        }
        ScalarExpression::Call {
            receiver,
            name,
            type_arguments,
            ..
        } if receiver.as_deref() == Some("core")
            && matches!(
                name.as_str(),
                "int_trunc"
                    | "int_extend"
                    | "uint_to_float"
                    | "sint_to_float"
                    | "float_to_sint_trunc"
                    | "float_to_uint_trunc"
                    | "float_trunc"
                    | "float_extend"
            ) =>
        {
            type_arguments.first().map(|argument| argument.ty.clone())
        }
        ScalarExpression::Call {
            receiver,
            name,
            type_arguments,
            ..
        } => {
            let qualified = receiver.as_ref().map_or_else(
                || {
                    project_module.map_or_else(
                        || name.clone(),
                        |module| project_function_name(&module.source, name),
                    )
                },
                |receiver| format!("{receiver}.{name}"),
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
                .map(|output| output.ty.clone())
        }
        _ => None,
    };
    ty.filter(|ty| integer_width(ty).is_some())
        .ok_or_else(|| "core integer conversion has an unknown source type".to_owned())
}

fn float_conversion_source_type(
    state: &EmitState<'_, '_>,
    expression: &ScalarExpression,
    project_module: Option<&ScalarModule>,
) -> Result<ScalarType, String> {
    if let Some(ty) = checked_float_type(state, expression) {
        return Ok(ty.clone());
    }
    let ty = match expression {
        ScalarExpression::Member { .. }
            if state.prepared_render && state.initializer_nodes.is_some() =>
        {
            prepared_initializer_member(state, expression)?.map(|member| member.ty.clone())
        }
        ScalarExpression::Name { name, .. } => state
            .storage
            .get(name)
            .map(|(_, ty)| ty.clone())
            .or_else(|| state.globals.get(name).map(|(_, ty)| ty.clone())),
        ScalarExpression::Member { receiver, name, .. } => {
            match struct_member_place(state, receiver, name)? {
                Some(crate::ScalarPlace::Field {
                    field: ScalarFieldReference::Resolved(field),
                    ..
                }) => structure(state.structs, field.structure.clone())?
                    .fields
                    .get(field.index)
                    .filter(|candidate| candidate.id == field)
                    .map(|field| field.ty.clone()),
                Some(_) | None => None,
            }
        }
        ScalarExpression::Dereference { place, .. } => assignment_place_type(state, place),
        ScalarExpression::Integer { .. } => Some(ScalarType::I32),
        ScalarExpression::Float { .. } => Some(ScalarType::F64),
        ScalarExpression::Unary { operand, .. } => {
            float_conversion_source_type(state, operand, project_module).ok()
        }
        ScalarExpression::Binary { left, .. } => {
            float_conversion_source_type(state, left, project_module).ok()
        }
        ScalarExpression::Call { .. } if state.has_prepared_calls() => {
            state.prepared_call_output(expression)?
        }
        ScalarExpression::Call {
            receiver,
            name,
            type_arguments,
            ..
        } if receiver.as_deref() == Some("core")
            && matches!(
                name.as_str(),
                "int_trunc"
                    | "int_extend"
                    | "uint_to_float"
                    | "sint_to_float"
                    | "float_to_sint_trunc"
                    | "float_to_uint_trunc"
                    | "float_trunc"
                    | "float_extend"
            ) =>
        {
            type_arguments.first().map(|argument| argument.ty.clone())
        }
        ScalarExpression::Call {
            receiver,
            name,
            type_arguments,
            ..
        } => {
            let qualified = receiver.as_ref().map_or_else(
                || {
                    project_module.map_or_else(
                        || name.clone(),
                        |module| project_function_name(&module.source, name),
                    )
                },
                |receiver| format!("{receiver}.{name}"),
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
                .map(|output| output.ty.clone())
        }
        _ => None,
    };
    ty.filter(|ty| integer_width(ty).is_some() || is_float_type(ty))
        .ok_or_else(|| "core float conversion has an unknown source type".to_owned())
}

fn emit_private_scalar_value_call<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    target: &str,
    entry: inkwell::values::FunctionValue<'ctx>,
    values: Vec<EmitValue<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    let Some(ScalarType::Callable { outputs, .. }) = state.signatures.get(target) else {
        return Err("missing checked scalar call contract".into());
    };
    let [crate::ScalarOutput { ty: ScalarType::CheckedReference { inner, .. }, .. }] = outputs.outputs.as_slice()
        else { return Err("proved private result lost its checked scalar type".into()); };
    let arguments = values.into_iter().map(|value| match value {
        EmitValue::Basic(value) => Ok(BasicMetadataValueEnum::from(value)),
        _ => Err("invalid private scalar call argument".to_owned()),
    }).collect::<Result<Vec<_>, _>>()?;
    let returned = state.builder.build_call(entry, &arguments, "scalar_value_call")
        .map_err(builder_error)?.try_as_basic_value().basic()
        .ok_or("private scalar call returned no value")?.into_struct_value();
    let scalar = state.builder.build_extract_value(returned, 0, "scalar_value").map_err(builder_error)?;
    let valid = state.builder.build_extract_value(returned, 1, "scalar_value_valid").map_err(builder_error)?.into_int_value();
    // Bridge the existing pointer-typed emitter using caller stack storage.
    // The occurrence proof excludes everything other than a read or null test.
    let slot = entry_storage_alloca(context, state, inner, "scalar_value_storage")?;
    state.builder.build_store(slot, scalar).map_err(builder_error)?;
    let pointer = state.builder.build_select(valid, slot, slot.get_type().const_null(), "scalar_value_reference")
        .map_err(builder_error)?;
    state.call_owner_receipts.clear();
    // A private value result never owns dynamically allocated storage in the caller.
    state.call_owner_receipts.insert(0, owner_receipt::CallOwnerReceipt::PrivateScalar(context.bool_type().const_zero()));
    Ok(EmitValue::Basic(pointer))
}

fn emit_call_values<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    name: &str,
    values: Vec<EmitValue<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    emit_call_values_inner(context, state, name, values, None)
}

fn emit_call_values_inner<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    name: &str,
    values: Vec<EmitValue<'ctx>>,
    occurrence: Option<crate::SemanticFlowPoint>,
) -> Result<EmitValue<'ctx>, String> {
    let function = *state
        .functions
        .get(name)
        .ok_or_else(|| format!("unknown LLVM callable {name}"))?;
    if function.get_linkage() == Linkage::Internal {
        return Err(format!(
            "closed aggregate callable {name} requires its bound transfer"
        ));
    }
    let mut arguments = values
        .into_iter()
        .map(|value| match value {
            EmitValue::Basic(value) => Ok(BasicMetadataValueEnum::from(value)),
            EmitValue::Unit => Err("unit argument is invalid".into()),
            EmitValue::Aggregate { .. } => Err("aggregate argument is invalid".into()),
        })
        .collect::<Result<Vec<_>, String>>()?;
    let ScalarType::Callable { parameters, .. } = state
        .signatures
        .get(name)
        .ok_or_else(|| format!("unknown LLVM callable signature {name}"))?
    else {
        return Err(format!("LLVM callable {name} has no callable signature"));
    };
    if let Some(projected) = occurrence.and_then(|site| state.projected_callers.call(site))
    {
        if !projected.matches_named(name) || !projected.staged.is_empty() {
            return Err("prepared projected call does not match its producer or still has a pending receipt".into());
        }
        let slots = projected.stage_slots(context, state, &mut arguments)?;
        if arguments.len() != function.count_params() as usize {
            return Err("projected call does not match the declared result resource ABI".into());
        }
        let call = state.builder.build_call(function, &arguments, "call").map_err(builder_error)?;
        state.call_owner_receipts.clear();
        occurrence.and_then(|site| state.projected_callers.call_mut(site)).expect("same prepared caller").staged = slots;
        let ScalarType::Callable { outputs, .. } = &state.signatures[name] else {
            return Err("projected result lost its checked outputs".into());
        };
        return ordinary_call_result(call.try_as_basic_value(), outputs);
    }
    let owner_outputs = if function.count_params() as usize > parameters.len() {
        state
            .dynamic_owner_outputs
            .get(name)
            .map(|proven| &proven.dynamic)
            .ok_or_else(|| format!("missing owner signature for {name}"))?
    } else {
        &BTreeSet::new()
    };
    let owner_slots = stage_checked_return_sidecars(context, state, owner_outputs, &mut arguments)?;
    let call = state
        .builder
        .build_call(function, &arguments, "call")
        .map_err(builder_error)?;
    publish_checked_return_sidecars(context, state, owner_slots)?;
    let outputs = match state.signatures.get(name) {
        Some(ScalarType::Callable { outputs, .. }) => outputs,
        _ => return Err(format!("unknown LLVM callable signature {name}")),
    };
    let returned = call.try_as_basic_value();
    if let Some(BasicTypeEnum::ArrayType(expected)) = function.get_type().get_return_type() {
        let (ValueKind::Basic(BasicValueEnum::ArrayValue(bytes)), [output]) =
            (returned, outputs.outputs.as_slice()) else {
                return Err("fixed copy callable result has an invalid ABI".into());
            };
        let storage = storage_type(context, &output.ty, state.layouts, state.target_layout)?;
        if !owner_outputs.is_empty() || !matches!(output.ty, ScalarType::Struct(_) | ScalarType::Enum(_) | ScalarType::Array { .. }) || bytes.get_type() != expected
            || storage != BasicTypeEnum::ArrayType(expected)
        {
            return Err("inline callable result does not match its declared aggregate layout".into());
        }
        let slot = entry_storage_alloca(context, state, &output.ty, "inline_result_storage")?;
        state.builder.build_store(slot, bytes).map_err(builder_error)?;
        return Ok(EmitValue::Basic(slot.into()));
    }
    ordinary_call_result(returned, outputs)
}

pub(super) fn stage_checked_return_sidecars<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    owner_outputs: &BTreeSet<usize>,
    arguments: &mut Vec<BasicMetadataValueEnum<'ctx>>,
) -> Result<BTreeMap<usize, owner_receipt::BoundOwnerResultSlot<'ctx>>, String> {
    stage_owner_result_slots(context, state,
        owner_outputs.iter().map(|&output| (output, crate::scalar::OwnerResultSlot::Whole)), arguments)
}

pub(super) fn stage_owner_result_slots<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>,
    outputs: impl IntoIterator<Item = (usize, crate::scalar::OwnerResultSlot)>,
    arguments: &mut Vec<BasicMetadataValueEnum<'ctx>>,
) -> Result<BTreeMap<usize, owner_receipt::BoundOwnerResultSlot<'ctx>>, String> {
    let mut slots = BTreeMap::new();
    owner_receipt::ordered_transport_slots(outputs, &mut slots, |output, shape|
        owner_receipt::BoundOwnerResultSlot::stage(context, state, shape, arguments,
            &format!("checked_return_owner_{output}"))
    )?;
    Ok(slots)
}

pub(super) fn publish_checked_return_sidecars<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    owner_slots: BTreeMap<usize, owner_receipt::BoundOwnerResultSlot<'ctx>>,
) -> Result<(), String> {
    state.call_owner_receipts.clear();
    for (output, slot) in owner_slots {
        let receipt = owner_receipt::OwnerReceipt::read(context, state.builder, slot.whole()?)?;
        state.call_owner_receipts.insert(output, owner_receipt::CallOwnerReceipt::Transferred(receipt));
    }
    Ok(())
}

pub(super) fn ordinary_call_result<'ctx>(
    value: ValueKind<'ctx>,
    outputs: &crate::ScalarOutputSequence,
) -> Result<EmitValue<'ctx>, String> {
    match (value, outputs.outputs.as_slice()) {
        (ValueKind::Basic(value), [output]) => {
            if output.ty == ScalarType::Unit {
                return Err("unit callable produced a value".to_owned());
            }
            Ok(EmitValue::Basic(value))
        }
        (ValueKind::Basic(value), outputs) if outputs.len() > 1 => Ok(EmitValue::Aggregate {
            value: value.into_struct_value(),
            outputs: outputs.iter().map(|output| output.ty.clone()).collect(),
        }),
        (ValueKind::Instruction(_), []) | (ValueKind::Instruction(_), [_]) => Ok(EmitValue::Unit),
        (ValueKind::Instruction(_), _) => Err("aggregate callable produced no value".to_owned()),
        (ValueKind::Basic(_), []) | (ValueKind::Basic(_), &[_, _, ..]) => {
            Err("LLVM callable result shape does not match its signature".to_owned())
        }
    }
}

fn emit_binary<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    operator: &BinaryOperator,
    left: &ScalarExpression,
    right: &ScalarExpression,
) -> Result<EmitValue<'ctx>, String> {
    emit_binary_expression(context, state, operator, left, right, ExpressionPath::Single)
}

fn prepared_initializer_unsigned(
    state: &EmitState<'_, '_>,
    expression: &ScalarExpression,
) -> Result<Option<bool>, String> {
    match expression {
        ScalarExpression::Member { .. } => Ok(prepared_initializer_member(state, expression)?.map(
            |member| {
                matches!(
                    member.ty,
                    ScalarType::U8
                        | ScalarType::U16
                        | ScalarType::U32
                        | ScalarType::U64
                        | ScalarType::U128
                )
            },
        )),
        ScalarExpression::Unary { operand, .. } => prepared_initializer_unsigned(state, operand),
        ScalarExpression::Binary { left, .. } => prepared_initializer_unsigned(state, left),
        _ => Ok(None),
    }
}

fn expression_is_unsigned<'ctx, 'module>(
    state: &EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
) -> bool {
    match expression {
        ScalarExpression::Member { receiver, name, .. } => {
            if let Ok(Some(crate::ScalarPlace::Field { field, .. })) =
                struct_member_place(state, receiver, name)
            {
                if let ScalarFieldReference::Resolved(field) = field {
                    if let Ok(structure) = structure(state.structs, field.structure.clone()) {
                        if let Some(field) = structure.fields.get(field.index) {
                            return matches!(
                                &field.ty,
                                ScalarType::U8
                                    | ScalarType::U16
                                    | ScalarType::U32
                                    | ScalarType::U64
                                    | ScalarType::U128
                            );
                        }
                    }
                }
            }
            false
        }
        ScalarExpression::Name { name, .. } => match state.storage.get(name) {
            Some((_, ty)) => matches!(
                ty,
                ScalarType::U8
                    | ScalarType::U16
                    | ScalarType::U32
                    | ScalarType::U64
                    | ScalarType::U128
            ),
            None => match state.globals.get(name) {
                Some((_, ty)) => matches!(
                    ty,
                    ScalarType::U8
                        | ScalarType::U16
                        | ScalarType::U32
                        | ScalarType::U64
                        | ScalarType::U128
                ),
                None => false,
            },
        },
        ScalarExpression::Unary { operand, .. } => expression_is_unsigned(state, operand),
        ScalarExpression::Binary { left, .. } => expression_is_unsigned(state, left),
        _ => false,
    }
}

fn project_expression_is_unsigned<'ctx, 'module>(
    state: &EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    module: &ScalarModule,
) -> bool {
    match expression {
        ScalarExpression::Member { receiver, name, .. } => {
            let names = state.project_names.expect("project emission names");
            if let Ok(target) = project_namespace_target(names, module, receiver) {
                return target.members.get(name.as_str()).is_some_and(|member| member.unsigned);
            }
            expression_is_unsigned(state, expression)
        }
        ScalarExpression::Unary { operand, .. } => {
            project_expression_is_unsigned(state, operand, module)
        }
        ScalarExpression::Binary { left, .. } => {
            project_expression_is_unsigned(state, left, module)
        }
        _ => expression_is_unsigned(state, expression),
    }
}

#[derive(Clone, Copy)]
pub(super) enum ExpressionPath<'a> {
    Single,
    Project {
        module: &'a ScalarModule,
        modules: &'a [&'a ScalarModule],
    },
}

impl ExpressionPath<'_> {
    fn emit<'ctx, 'module>(
        self,
        context: &'ctx Context,
        state: &mut EmitState<'ctx, 'module>,
        expression: &ScalarExpression,
    ) -> Result<EmitValue<'ctx>, String> {
        let value = match self {
            Self::Single => emit_expression(context, state, expression),
            Self::Project { module, modules } => {
                emit_project_expression(context, state, expression, module, modules)
            }
        }?;
        if matches!(expression, ScalarExpression::Assignment(_)) {
            super::evaluate_scalar_assignment_output(context, state, expression, value)
        } else { Ok(value) }
    }

    fn emit_block<'ctx, 'module>(
        self,
        context: &'ctx Context,
        state: &mut EmitState<'ctx, 'module>,
        block: &ScalarBlock,
        emission: BlockEmission<'_, 'ctx>,
    ) -> Result<EmitValue<'ctx>, String> {
        match self {
            Self::Single => emit_block_at(context, state, block, emission),
            Self::Project { module, modules } => {
                emit_project_block_at(context, state, block, module, modules, emission)
            }
        }
    }
}

fn checked_float_type<'a>(
    state: &EmitState<'_, 'a>,
    expression: &ScalarExpression,
) -> Option<&'a ScalarType> {
    state
        .body_call_nodes
        .and_then(|nodes| nodes.checked_expression_type(expression))
        .filter(|ty| matches!(ty, ScalarType::F32 | ScalarType::F64))
        .or_else(|| {
            state
                .initializer_nodes
                .and_then(|nodes| nodes.checked_float_type(expression))
        })
}

fn emit_checked_integer_mode<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    expression: &ScalarExpression,
    mode: (IntegerArithmeticKind, IntegerArithmeticMode),
    operands: [&ScalarExpression; 2],
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    let ty = state.body_call_nodes
        .and_then(|nodes| nodes.checked_expression_type(expression))
        .or_else(|| state.initializer_nodes.and_then(|nodes| nodes.checked_integer_mode_type(expression)))
        .cloned()
        .ok_or_else(|| "arithmetic mode is missing its checked operand type".to_owned())?;
    emit_integer_mode(context, state, &ty, mode, operands, path)
}

fn emit_integer_mode<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    ty: &ScalarType,
    (kind, mode): (IntegerArithmeticKind, IntegerArithmeticMode),
    [left, right]: [&ScalarExpression; 2],
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    let left = take_basic(emit_contextual_numeric(context, state, left, ty, path)?)?;
    let right = take_basic(emit_contextual_numeric(context, state, right, ty, path)?)?;
    let spec = integer_modes::ModeHelper::new(ty, kind, mode)?;
    let symbol = spec.symbol();
    let ty = integer_type(context, ty)?;
    let signature = ty.fn_type(&[ty.into(), ty.into()], false);
    let function = state.module.get_function(&symbol)
        .unwrap_or_else(|| state.module.add_function(&symbol, signature, None));
    if function.get_type() != signature || function.count_basic_blocks() != 0 {
        return Err(format!("reserved arithmetic mode helper collision: {symbol}"));
    }
    let call = state.builder.build_call(function, &[left.into(), right.into()], "std_mode")
        .map_err(builder_error)?;
    call.try_as_basic_value().basic()
        .map(EmitValue::Basic)
        .ok_or_else(|| format!("arithmetic mode helper has no result: {symbol}"))
}

pub(super) fn emit_contextual_numeric<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    expected: &ScalarType,
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    let float = matches!(expected, ScalarType::F32 | ScalarType::F64);
    let integer = !float && integer_width(expected).is_some();
    if let ScalarExpression::Binary { operator, left, right, .. } = expression {
        if let Some(value) = emit_raw_pointer_binary(context, state, operator, left, right, path)? {
            return Ok(value);
        }
    }
    match expression {
        ScalarExpression::Integer { value, .. } if integer => {
            Ok(EmitValue::Basic(integer_constant(context, expected, value)?.into()))
        }
        ScalarExpression::Float { value, .. } if float => {
            Ok(EmitValue::Basic(float_constant(context, expected, *value)?.into()))
        }
        ScalarExpression::Unary { operator, operand, .. }
            if matches!(operator, crate::scalar::UnaryOperator::Negate) && (float || integer)
                || matches!(operator, crate::scalar::UnaryOperator::BitwiseNot) && integer =>
        {
            let operand = take_basic(emit_contextual_numeric(context, state, operand, expected, path)?)?;
            emit_unary_value(state, operator, operand)
        }
        ScalarExpression::Binary { operator: BinaryOperator::IntegerMode(kind, mode), left, right, .. }
            if integer =>
        {
            emit_integer_mode(context, state, expected, (*kind, *mode), [left, right], path)
        }
        ScalarExpression::Binary { operator, left, right, .. }
            if (float || integer) && matches!(operator, BinaryOperator::Add | BinaryOperator::Subtract
                | BinaryOperator::Multiply | BinaryOperator::Divide | BinaryOperator::Remainder)
                || integer && matches!(operator, BinaryOperator::BitAnd | BinaryOperator::BitOr
                    | BinaryOperator::BitXor | BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight) =>
        {
            let left = emit_contextual_numeric(context, state, left, expected, path)?;
            let right = emit_contextual_numeric(context, state, right, expected, path)?;
            let unsigned = matches!(expected, ScalarType::U8 | ScalarType::U16 | ScalarType::U32
                | ScalarType::U64 | ScalarType::U128);
            emit_binary_values(state, operator, left, right, unsigned)
        }
        ScalarExpression::If { condition, then_branch, else_branch, .. } => {
            emit_authored_if(context, state, condition, then_branch, else_branch, path, |state, block| {
                path.emit_block(context, state, block, BlockEmission::ContextualNumeric(expected))
            })
        }
        ScalarExpression::Block(block) => {
            path.emit_block(context, state, block, BlockEmission::ContextualNumeric(expected))
        }
        _ => path.emit(context, state, expression),
    }
}

fn emit_raw_pointer_binary<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    operator: &BinaryOperator,
    left: &ScalarExpression,
    right: &ScalarExpression,
    path: ExpressionPath<'_>,
) -> Result<Option<EmitValue<'ctx>>, String> {
    if matches!(operator, BinaryOperator::Add | BinaryOperator::Subtract) {
        let project = match path {
            ExpressionPath::Single => None,
            ExpressionPath::Project { module, modules } => Some(ProjectCallScope { module, modules }),
        };
        if let Some(element) = pointer_target_type(state, left, project) {
            let element = storage_type(context, &element, state.layouts, state.target_layout)?;
            let left = take_basic(path.emit(context, state, left)?)?.into_pointer_value();
            let offset_signed = match path {
                ExpressionPath::Single => !expression_is_unsigned(state, right),
                ExpressionPath::Project { module, .. } => !project_expression_is_unsigned(state, right, module),
            };
            let right = take_basic(path.emit(context, state, right)?)?;
            let value = match right {
                BasicValueEnum::PointerValue(rhs) if matches!(operator, BinaryOperator::Subtract) => {
                    let difference = state.builder.build_ptr_diff(element, left, rhs, "pointer_distance").map_err(builder_error)?;
                    difference.into()
                }
                BasicValueEnum::IntValue(offset) => {
                    let offset = state.builder.build_int_cast_sign_flag(
                        offset, pointer_integer_type(context, state.target_layout), offset_signed, "pointer_offset",
                    ).map_err(builder_error)?;
                    let offset = if matches!(operator, BinaryOperator::Subtract) {
                        state.builder.build_int_neg(offset, "pointer_offset_neg").map_err(builder_error)?
                    } else {
                        offset
                    };
                    // The source unsafe block owns the address-domain contract.
                    // Do not add an inbounds assertion or a runtime check.
                    unsafe { state.builder.build_gep(element, left, &[offset], "pointer_offset_address") }
                        .map_err(builder_error)?.into()
                }
                _ => return Err("checked raw pointer arithmetic lost its compatible operand".into()),
            };
            return Ok(Some(EmitValue::Basic(value)));
        }
    }
    Ok(None)
}

fn emit_binary_expression<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    operator: &BinaryOperator,
    left: &ScalarExpression,
    right: &ScalarExpression,
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    if let ScalarExpression::Float { value, .. } = left {
        if checked_float_type(state, left).is_none()
            && !matches!(operator, BinaryOperator::And | BinaryOperator::Or)
        {
            let right = path.emit(context, state, right)?;
            let EmitValue::Basic(BasicValueEnum::FloatValue(right)) = right else {
                return Err("floating-point literal requires an expected type".to_owned());
            };
            let ty = if right.get_type() == context.f32_type() { ScalarType::F32 } else { ScalarType::F64 };
            let left = EmitValue::Basic(float_constant(context, &ty, *value)?.into());
            return emit_binary_values(state, operator, left, EmitValue::Basic(right.into()), false);
        }
    }
    if let Some(value) = emit_raw_pointer_binary(context, state, operator, left, right, path)? {
        return Ok(value);
    }
    let ordered_integer_unsigned = if state.prepared_render
        && matches!(operator, BinaryOperator::Less | BinaryOperator::LessEqual
            | BinaryOperator::Greater | BinaryOperator::GreaterEqual)
    {
        state.body_call_nodes.and_then(|nodes| nodes.checked_expression_type(left))
            .or_else(|| state.initializer_nodes.and_then(|nodes| nodes.checked_ordered_comparison_operand(left)))
            .and_then(|ty| match ty {
                ScalarType::U8 | ScalarType::U16 | ScalarType::U32 | ScalarType::U64 | ScalarType::U128 => Some(true),
                _ if is_signed_integer_type(ty) => Some(false),
                _ => None,
            })
    } else {
        None
    };
    let unsigned = if let Some(unsigned) = ordered_integer_unsigned {
        unsigned
    } else {
        match prepared_initializer_unsigned(state, left)? {
            Some(unsigned) => unsigned,
            None => match path {
                ExpressionPath::Single => expression_is_unsigned(state, left),
                ExpressionPath::Project { module, .. } => project_expression_is_unsigned(state, left, module),
            },
        }
    };
    let short_circuit_choice = matches!(operator, BinaryOperator::And | BinaryOperator::Or)
        .then(|| proved_boolean_choice(state, left)).flatten();
    let left = path.emit(context, state, left)?;
    if let Some(taken) = short_circuit_choice {
        return if taken == matches!(operator, BinaryOperator::And) {
            Ok(EmitValue::Basic(take_basic(path.emit(context, state, right)?)?.into_int_value().into()))
        } else {
            Ok(EmitValue::Basic(take_basic(left)?.into_int_value().into()))
        };
    }
    emit_binary_with_rhs(context, state, operator, left, right, path, unsigned)
}

fn contextual_integer_literal(expression: &ScalarExpression) -> bool {
    match expression {
        ScalarExpression::Integer { .. } => true,
        ScalarExpression::Unary {
            operator: crate::scalar::UnaryOperator::Negate,
            operand,
            ..
        } => matches!(operand.as_ref(), ScalarExpression::Integer { .. }),
        _ => false,
    }
}

fn emit_binary_with_rhs<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    operator: &BinaryOperator,
    left: EmitValue<'ctx>,
    right: &ScalarExpression,
    path: ExpressionPath<'_>,
    unsigned: bool,
) -> Result<EmitValue<'ctx>, String> {
    if !matches!(operator, BinaryOperator::And | BinaryOperator::Or) {
        let right = match path {
            ExpressionPath::Single => match right {
                _ if contextual_integer_literal(right) => match &left {
                    EmitValue::Basic(BasicValueEnum::IntValue(value)) => {
                        let ty = integer_scalar_type(value.get_type().get_bit_width())?;
                        emit_typed_expression(context, state, right, &ty)?
                    }
                    _ => emit_expression(context, state, right)?,
                },
                ScalarExpression::Float { .. } => match &left {
                    EmitValue::Basic(BasicValueEnum::FloatValue(value)) => {
                        let ty = if value.get_type() == context.f32_type() {
                            ScalarType::F32
                        } else {
                            ScalarType::F64
                        };
                        emit_typed_expression(context, state, right, &ty)?
                    }
                    _ => emit_expression(context, state, right)?,
                },
                _ => emit_expression(context, state, right)?,
            },
            ExpressionPath::Project { module, modules } => match right {
                _ if contextual_integer_literal(right) => match &left {
                    EmitValue::Basic(BasicValueEnum::IntValue(value)) => {
                        let ty = integer_scalar_type(value.get_type().get_bit_width())?;
                        emit_project_typed_expression(context, state, right, &ty, module, modules)?
                    }
                    _ => emit_project_expression(context, state, right, module, modules)?,
                },
                ScalarExpression::Float { .. } => match &left {
                    EmitValue::Basic(BasicValueEnum::FloatValue(value)) => {
                        let ty = if value.get_type() == context.f32_type() {
                            ScalarType::F32
                        } else {
                            ScalarType::F64
                        };
                        emit_project_typed_expression(context, state, right, &ty, module, modules)?
                    }
                    _ => emit_project_expression(context, state, right, module, modules)?,
                },
                _ => emit_project_expression(context, state, right, module, modules)?,
            },
        };
        return emit_binary_values(state, operator, left, right, unsigned);
    }

    let left = take_basic(left)?.into_int_value();
    let function = state
        .builder
        .get_insert_block()
        .ok_or_else(|| "missing insertion block".to_owned())?
        .get_parent()
        .ok_or_else(|| "missing function".to_owned())?;
    let rhs_block = context.append_basic_block(function, "short_circuit.rhs");
    let merge = context.append_basic_block(function, "short_circuit.merge");
    let left_block = state
        .builder
        .get_insert_block()
        .ok_or_else(|| "missing insertion block".to_owned())?;
    let (true_block, false_block) = match operator {
        BinaryOperator::And => (rhs_block, merge),
        BinaryOperator::Or => (merge, rhs_block),
        _ => return Err("invalid short-circuit operator".to_owned()),
    };
    state
        .builder
        .build_conditional_branch(left, true_block, false_block)
        .map_err(builder_error)?;

    state.builder.position_at_end(rhs_block);
    let right = match path {
        ExpressionPath::Single => emit_expression(context, state, right)?,
        ExpressionPath::Project { module, modules } => {
            emit_project_expression(context, state, right, module, modules)?
        }
    };
    let right = take_basic(right)?.into_int_value();
    state
        .builder
        .build_unconditional_branch(merge)
        .map_err(builder_error)?;
    let rhs_end = state.builder.get_insert_block().expect("RHS block");
    state.builder.position_at_end(merge);

    let skipped = left
        .get_type()
        .const_int(u64::from(matches!(operator, BinaryOperator::Or)), false);
    let phi = state
        .builder
        .build_phi(left.get_type(), "short_circuit")
        .map_err(builder_error)?;
    phi.add_incoming(&[(&skipped, left_block), (&right, rhs_end)]);
    Ok(EmitValue::Basic(phi.as_basic_value()))
}

pub(super) fn emit_binary_values<'ctx, 'module>(
    state: &mut EmitState<'ctx, 'module>,
    operator: &BinaryOperator,
    left: EmitValue<'ctx>,
    right: EmitValue<'ctx>,
    unsigned: bool,
) -> Result<EmitValue<'ctx>, String> {
    let left = take_basic(left)?;
    let right = take_basic(right)?;
    if let (BasicValueEnum::FloatValue(left), BasicValueEnum::FloatValue(right)) = (left, right) {
        if matches!(operator, BinaryOperator::And | BinaryOperator::Or) {
            return Err("short-circuit operators require expression lowering".to_owned());
        }
        return match operator {
            BinaryOperator::Add => state
                .builder
                .build_float_add(left, right, "add")
                .map(|value| EmitValue::Basic(value.into())),
            BinaryOperator::Subtract => state
                .builder
                .build_float_sub(left, right, "sub")
                .map(|value| EmitValue::Basic(value.into())),
            BinaryOperator::Multiply => state
                .builder
                .build_float_mul(left, right, "mul")
                .map(|value| EmitValue::Basic(value.into())),
            BinaryOperator::Divide => state
                .builder
                .build_float_div(left, right, "div")
                .map(|value| EmitValue::Basic(value.into())),
            BinaryOperator::IntegerMode(..) => {
                return Err("integer arithmetic mode used with floating-point values".into());
            }
            BinaryOperator::Remainder => state
                .builder
                .build_float_rem(left, right, "rem")
                .map(|value| EmitValue::Basic(value.into())),
            BinaryOperator::Equal => state
                .builder
                .build_float_compare(FloatPredicate::OEQ, left, right, "eq")
                .map(|value| EmitValue::Basic(value.into())),
            BinaryOperator::NotEqual => state
                .builder
                .build_float_compare(FloatPredicate::ONE, left, right, "ne")
                .map(|value| EmitValue::Basic(value.into())),
            BinaryOperator::Less => state
                .builder
                .build_float_compare(FloatPredicate::OLT, left, right, "lt")
                .map(|value| EmitValue::Basic(value.into())),
            BinaryOperator::LessEqual => state
                .builder
                .build_float_compare(FloatPredicate::OLE, left, right, "le")
                .map(|value| EmitValue::Basic(value.into())),
            BinaryOperator::Greater => state
                .builder
                .build_float_compare(FloatPredicate::OGT, left, right, "gt")
                .map(|value| EmitValue::Basic(value.into())),
            BinaryOperator::GreaterEqual => state
                .builder
                .build_float_compare(FloatPredicate::OGE, left, right, "ge")
                .map(|value| EmitValue::Basic(value.into())),
            BinaryOperator::And
            | BinaryOperator::Or
            | BinaryOperator::BitAnd
            | BinaryOperator::BitOr
            | BinaryOperator::BitXor
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight => {
                return Err("integer operator used with floating-point values".to_owned())
            }
        }
        .map_err(builder_error);
    }
    if let (BasicValueEnum::PointerValue(a), BasicValueEnum::PointerValue(b)) = (left, right) {
        let predicate = match operator {
            BinaryOperator::Equal => IntPredicate::EQ,
            BinaryOperator::NotEqual => IntPredicate::NE,
            _ => return Err("non-equality operator on pointer operands".into()),
        };
        return state.builder.build_int_compare(predicate, a, b, "pointer_cmp")
            .map(|v| EmitValue::Basic(v.into())).map_err(builder_error);
    }
    let left = left.into_int_value();
    let right = right.into_int_value();
    let value = match operator {
        BinaryOperator::Add => state
            .builder
            .build_int_add(left, right, "add")
            .map_err(builder_error)?
            .into(),
        BinaryOperator::Subtract => state
            .builder
            .build_int_sub(left, right, "sub")
            .map_err(builder_error)?
            .into(),
        BinaryOperator::Multiply => state
            .builder
            .build_int_mul(left, right, "mul")
            .map_err(builder_error)?
            .into(),
        BinaryOperator::Divide => if unsigned {
            state.builder.build_int_unsigned_div(left, right, "div")
        } else {
            state.builder.build_int_signed_div(left, right, "div")
        }
        .map_err(builder_error)?
        .into(),
        BinaryOperator::IntegerMode(..) => {
            return Err("integer arithmetic mode was not lowered through std".into());
        }
        BinaryOperator::Remainder => if unsigned {
            state.builder.build_int_unsigned_rem(left, right, "rem")
        } else {
            state.builder.build_int_signed_rem(left, right, "rem")
        }
        .map_err(builder_error)?
        .into(),
        BinaryOperator::And | BinaryOperator::Or => {
            return Err("short-circuit operators require expression lowering".to_owned())
        }
        BinaryOperator::Equal => state
            .builder
            .build_int_compare(IntPredicate::EQ, left, right, "eq")
            .map_err(builder_error)?
            .into(),
        BinaryOperator::NotEqual => state
            .builder
            .build_int_compare(IntPredicate::NE, left, right, "ne")
            .map_err(builder_error)?
            .into(),
        BinaryOperator::Less => state
            .builder
            .build_int_compare(
                if unsigned {
                    IntPredicate::ULT
                } else {
                    IntPredicate::SLT
                },
                left,
                right,
                "lt",
            )
            .map_err(builder_error)?
            .into(),
        BinaryOperator::LessEqual => state
            .builder
            .build_int_compare(
                if unsigned {
                    IntPredicate::ULE
                } else {
                    IntPredicate::SLE
                },
                left,
                right,
                "le",
            )
            .map_err(builder_error)?
            .into(),
        BinaryOperator::Greater => state
            .builder
            .build_int_compare(
                if unsigned {
                    IntPredicate::UGT
                } else {
                    IntPredicate::SGT
                },
                left,
                right,
                "gt",
            )
            .map_err(builder_error)?
            .into(),
        BinaryOperator::GreaterEqual => state
            .builder
            .build_int_compare(
                if unsigned {
                    IntPredicate::UGE
                } else {
                    IntPredicate::SGE
                },
                left,
                right,
                "ge",
            )
            .map_err(builder_error)?
            .into(),
        BinaryOperator::BitAnd => state
            .builder
            .build_and(left, right, "and")
            .map_err(builder_error)?
            .into(),
        BinaryOperator::BitOr => state
            .builder
            .build_or(left, right, "or")
            .map_err(builder_error)?
            .into(),
        BinaryOperator::BitXor => state
            .builder
            .build_xor(left, right, "xor")
            .map_err(builder_error)?
            .into(),
        BinaryOperator::ShiftLeft => state
            .builder
            .build_left_shift(left, right, "shl")
            .map_err(builder_error)?
            .into(),
        BinaryOperator::ShiftRight => state
            .builder
            .build_right_shift(left, right, !unsigned, "shr")
            .map_err(builder_error)?
            .into(),
    };
    Ok(EmitValue::Basic(value))
}

pub(super) fn emit_unary_value<'ctx, 'module>(
    state: &EmitState<'ctx, 'module>,
    operator: &crate::scalar::UnaryOperator,
    value: BasicValueEnum<'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    use crate::scalar::UnaryOperator::{BitwiseNot, LogicalNot, Negate};
    let result = match (operator, value) {
        (LogicalNot | BitwiseNot, BasicValueEnum::IntValue(value)) => state.builder
            .build_not(value, "not")
            .map(BasicValueEnum::from),
        (Negate, BasicValueEnum::IntValue(value)) => state.builder
            .build_int_sub(value.get_type().const_zero(), value, "neg")
            .map(BasicValueEnum::from),
        (Negate, BasicValueEnum::FloatValue(value)) => state.builder
            .build_float_neg(value, "neg")
            .map(BasicValueEnum::from),
        _ => return Err("invalid unary LLVM operand".to_owned()),
    };
    result.map(EmitValue::Basic).map_err(builder_error)
}

/// Lower the authored selector before using an independent Build fact.
/// Contextual, qualified, and tail forms share the same exact admission.
pub(super) fn emit_authored_if<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>, condition: &ScalarExpression,
    then_branch: &ScalarBlock, else_branch: &ScalarBlock, path: ExpressionPath<'_>,
    emit_arm: impl Fn(&mut EmitState<'ctx, 'module>, &ScalarBlock) -> Result<EmitValue<'ctx>, String>,
) -> Result<EmitValue<'ctx>, String> {
    let choice = proved_boolean_choice(state, condition);
    let condition = take_basic(path.emit(context, state, condition)?)?.into_int_value();
    if let Some(taken) = choice {
        return emit_arm(state, if taken { then_branch } else { else_branch });
    }
    emit_if_value(context, state, condition, then_branch, else_branch, emit_arm)
}

pub(super) fn emit_ordered_branch_outputs<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    outputs: &crate::ScalarOutputSequence,
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    emit_ordered_branch(context, state, expression, path, |state, block| {
        path.emit_block(context, state, block, BlockEmission::TailArm(outputs))
    })
}

fn runtime_branch_ordinal(state: &EmitState<'_, '_>, selector: &ScalarExpression) -> Option<usize> {
    match state.body_call_nodes {
        Some(nodes) => nodes.expression_ordinal(selector),
        None => state.initializer_nodes?.expression_ordinal(selector),
    }
}

fn proved_boolean_choice(state: &EmitState<'_, '_>, condition: &ScalarExpression) -> Option<bool> {
    let occurrence = runtime_branch_ordinal(state, condition)?;
    match state.runtime_branches?.booleans.get(&occurrence).copied()? {
        1 => Some(true),
        2 => Some(false),
        _ => None,
    }
}

fn excluded_match_arms<'module>(state: &EmitState<'_, 'module>, scrutinee: &ScalarExpression) -> Option<&'module BTreeSet<(usize, u32)>> {
    state.runtime_branches?.match_arms.get(&runtime_branch_ordinal(state, scrutinee)?)
}

fn emit_ordered_branch<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    path: ExpressionPath<'_>,
    emit_arm: impl Fn(&mut EmitState<'ctx, 'module>, &ScalarBlock) -> Result<EmitValue<'ctx>, String>,
) -> Result<EmitValue<'ctx>, String> {
    if let ScalarExpression::If { condition, then_branch, else_branch, .. } = expression {
        return emit_authored_if(context, state, condition, then_branch, else_branch, path, emit_arm);
    }
    let ScalarExpression::Match { scrutinee, arms, scrutinee_type, .. } = expression else {
        unreachable!("expected an ordered match expression");
    };
    let excluded = excluded_match_arms(state, scrutinee);
    let value = path.emit(context, state, scrutinee)?;
    let ty = scrutinee_type.as_deref().ok_or("match scrutinee type was not resolved")?;
    emit_match_value(context, state, value, ty, arms, excluded, emit_arm)
}

/// Evaluate the selected arm's complete checked result before selecting the
/// receiver prefix. Do the discarded-result cleanup inside that arm, where
/// its result ownership (and any effects used to compute it) is still known.
pub(super) fn emit_projected_branch_outputs<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    retained: usize,
    path: ExpressionPath<'_>,
) -> Result<Option<EmitValue<'ctx>>, String> {
    let span = match expression {
        ScalarExpression::Match { span, .. } | ScalarExpression::If { span, .. } => *span,
        _ => return Ok(None),
    };
    let types = state.body_call_nodes.and_then(|nodes| nodes.checked_branch_outputs(expression))
        .or_else(|| state.initializer_nodes.and_then(|nodes| nodes.checked_branch_outputs(expression)));
    let Some(types) = types.filter(|types| types.len() > retained && types.len() > 1) else {
        return Ok(None);
    };
    let all = crate::ScalarOutputSequence {
        span,
        outputs: types.iter().cloned().map(|ty| crate::scalar::ScalarOutput { ty, span }).collect(),
    };
    let selected = crate::ScalarOutputSequence {
        span,
        outputs: all.outputs[..retained].to_vec(),
    };
    emit_ordered_branch(context, state, expression, path, |state, block| {
        let full = path.emit_block(context, state, block, BlockEmission::TailArm(&all))?;
        let mut values = Vec::with_capacity(retained);
        for (position, output) in all.outputs.iter().enumerate() {
            let value = memory::extract_output(state, &full, position)?;
            if position < retained {
                values.push(value);
            } else if matches!(output.ty, ScalarType::RuntimeArray { .. }) {
                let slot = entry_storage_alloca(context, state, &output.ty, "discarded_branch_array")?;
                store_value(context, state, slot, &output.ty, value)?;
                runtime_array::drop_inline_owners(context, state, slot, &output.ty)?;
            } else if memory::uses_address_value(&output.ty, state.layouts) {
                runtime_array::drop_inline_owners(context, state, take_basic(value)?.into_pointer_value(), &output.ty)?;
            }
        }
        if retained < 2 {
            Ok(values.pop().unwrap_or(EmitValue::Unit))
        } else {
            build_aggregate(context, state, &selected, values)
        }
    }).map(Some)
}

pub(super) fn emit_contextual_match<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    expected: &ScalarType,
    path: ExpressionPath<'_>,
) -> Result<EmitValue<'ctx>, String> {
    if let Some(result) = emit_projected_branch_outputs(context, state, expression, 1, path)? {
        return Ok(result);
    }
    let ScalarExpression::Match { scrutinee, arms, scrutinee_type, .. } = expression else {
        unreachable!("expected a typed match expression");
    };
    let excluded = excluded_match_arms(state, scrutinee);
    let value = path.emit(context, state, scrutinee)?;
    let ty = scrutinee_type.as_deref().ok_or("match scrutinee type was not resolved")?;
    let emission = if integer_width(expected).is_some() || matches!(expected, ScalarType::F32 | ScalarType::F64) {
        BlockEmission::ContextualNumeric(expected)
    } else {
        BlockEmission::ContextualAggregate(expected)
    };
    emit_match_value(context, state, value, ty, arms, excluded, |state, block| {
        path.emit_block(context, state, block, emission)
    })
}

fn emit_match_value<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    value: EmitValue<'ctx>,
    ty: &ScalarType,
    arms: &[crate::scalar::ScalarMatchArm],
    excluded: Option<&BTreeSet<(usize, u32)>>,
    emit: impl Fn(&mut EmitState<'ctx, 'module>, &ScalarBlock) -> Result<EmitValue<'ctx>, String>,
) -> Result<EmitValue<'ctx>, String> {
    let (enumeration, borrowed) = match ty {
        ScalarType::Enum(id) => (id, false),
        ScalarType::CheckedReference { inner, .. } => match inner.as_ref() {
            ScalarType::Enum(id) => (id, true),
            _ => return Err("match scrutinee does not refer to an enum".into()),
        },
        _ => return Err("match scrutinee is not an enum".into()),
    };
    let layout = state.layouts.enumeration(enumeration).ok_or("match enum layout is absent")?;
    let raw = take_basic(value)?;
    let place = (borrowed || layout.layout.size != 4 || layout.layout.alignment != 4)
        .then(|| raw.into_pointer_value());
    if borrowed {
        let address = place.ok_or("borrowed match has no addressable enum")?;
        emit_checked_access_call(state, CHECKED_NON_NULL, &[address.into()], &[address.get_type().into()])?;
    }
    let tag = match place {
        Some(place) => state.builder.build_load(context.i32_type(), place, "match.tag")
            .map_err(builder_error)?.into_int_value(),
        None => raw.into_int_value(),
    };
    let function = state.builder.get_insert_block().and_then(|entry| entry.get_parent())
        .ok_or("match has no containing function")?;
    let invalid = context.append_basic_block(function, "match.invalid");
    let merge = context.append_basic_block(function, "match.merge");
    let reachable = |index, arm: &crate::scalar::ScalarMatchArm, excluded: &BTreeSet<_>|
        arm.tag.is_none_or(|tag| !excluded.contains(&(index, tag)));
    // A proof that every arm is dead does not choose an arbitrary arm.
    let excluded = excluded.filter(|rows| arms.iter().enumerate().any(|(index, arm)| reachable(index, arm, rows)));
    let real_arms = arms.iter().enumerate().filter_map(|(index, arm)|
        excluded.is_none_or(|rows| reachable(index, arm, rows)).then_some(arm));
    let cases = real_arms.clone().map(|arm| {
        let tag = arm.tag.ok_or("match arm has no checked variant")?;
        let label = context.i32_type().const_int(u64::from(tag), false);
        Ok((label, context.append_basic_block(function, "match.arm")))
    }).collect::<Result<Vec<_>, String>>()?;
    state.builder.build_switch(tag, invalid, &cases).map_err(builder_error)?;
    state.builder.position_at_end(invalid);
    state.builder.build_unreachable().map_err(builder_error)?;

    let owners = state.return_owner_flags.clone();
    let mut values = Vec::with_capacity(cases.len());
    for (arm, (_, basic_block)) in real_arms.zip(cases) {
        state.return_owner_flags = owners.clone();
        state.builder.position_at_end(basic_block);
        let storage = state.storage.enter_scope();
        let outer_owners = state.runtime_array_owners.clone();
        let outer_allocation = state.runtime_array_allocations.clone();
        let offsets = layout.variant_fields.get(arm.tag.ok_or("match arm tag is absent")? as usize)
            .ok_or("match arm is outside its enum layout")?;
        if arm.bindings.len() != offsets.len() || arm.payload_types.len() != offsets.len() {
            return Err("match arm payload does not match its enum layout".into());
        }
        for (((name, token), ty), offset) in arm.bindings.iter().zip(&arm.payload_types).zip(offsets) {
            let slot = entry_storage_alloca(context, state, ty, name)
                .map_err(|err| format!("match payload {name}: {err}"))?;
            if let Some(place) = place {
                let field = memory::byte_layout_field_pointer(context, state, place, *offset, "match.field")?;
                if borrowed {
                    state.builder.build_store(slot, field).map_err(builder_error)?;
                } else {
                    let value = memory::load_place_value(context, state, field, ty)?;
                    store_value(context, state, slot, ty, value)?;
                    if matches!(ty, ScalarType::RuntimeArray { .. }) {
                        runtime_array::clear_inline_owners(context, state, field, ty)?;
                        state.runtime_array_owners.insert(name.clone(), true);
                        state.runtime_array_allocations.insert(name.clone(), false);
                    }
                }
            }
            // A by-value tag-only enum has no payload bytes. Its zero-sized
            // field still binds a correctly typed local place.
            state.storage.insert_with_token(name.clone(), (slot, ty.clone()), Some(*token));
        }
        let value = emit(state, &arm.body).map_err(|err| format!("match arm {}: {err}", arm.variant))?;
        if !borrowed {
            ownership::release_scope_inline_array_owners(context, state, &arm.body, &storage)?;
            ownership::release_scope_runtime_array_owners(context, state, &outer_owners)?;
        }
        state.storage.leave_scope(storage);
        state.runtime_array_owners = outer_owners;
        state.runtime_array_allocations = outer_allocation;
        let end = state.builder.get_insert_block().ok_or("match arm has no exit")?;
        state.builder.build_unconditional_branch(merge).map_err(builder_error)?;
        values.push((value, end, state.return_owner_flags.clone()));
    }
    state.builder.position_at_end(merge);
    state.return_owner_flags = owners;
    for output in state.return_owner_slots.keys().copied().collect::<Vec<_>>() {
        let inputs = values.iter().filter_map(|(_, end, owners)| owners.get(&output).map(|flag| (flag, *end)))
            .collect::<Vec<_>>();
        if inputs.len() == values.len() && !inputs.is_empty() {
            let phi = state.builder.build_phi(context.bool_type(), &format!("match.owner.{output}"))
                .map_err(builder_error)?;
            let inputs = inputs.iter().map(|(flag, end)| (*flag as &dyn BasicValue<'ctx>, *end)).collect::<Vec<_>>();
            phi.add_incoming(&inputs);
            state.return_owner_flags.insert(output, phi.as_basic_value().into_int_value());
        }
    }
    let Some((first, _, _)) = values.first() else { return Err("match has no arms".into()); };
    match first {
        EmitValue::Unit if values.iter().all(|(value, _, _)| matches!(value, EmitValue::Unit)) => Ok(EmitValue::Unit),
        EmitValue::Basic(first) => {
            let phi = state.builder.build_phi(first.get_type(), "match.result").map_err(builder_error)?;
            let inputs = values.iter().map(|(value, end, _)| match value {
                EmitValue::Basic(value) if value.get_type() == first.get_type() =>
                    Ok((value as &dyn BasicValue<'ctx>, *end)),
                _ => Err("match arms do not produce the same LLVM value type"),
            }).collect::<Result<Vec<_>, _>>()?;
            phi.add_incoming(&inputs);
            Ok(EmitValue::Basic(phi.as_basic_value()))
        }
        EmitValue::Aggregate { value: first, outputs } => {
            let phi = state.builder.build_phi(first.get_type(), "match.results").map_err(builder_error)?;
            let inputs = values.iter().map(|(value, end, _)| match value {
                EmitValue::Aggregate { value, outputs: actual } if actual == outputs =>
                    Ok((value as &dyn BasicValue<'ctx>, *end)),
                _ => Err("match arms do not produce the same LLVM output sequence"),
            }).collect::<Result<Vec<_>, _>>()?;
            phi.add_incoming(&inputs);
            Ok(EmitValue::Aggregate { value: phi.as_basic_value().into_struct_value(), outputs: outputs.clone() })
        }
        _ => Err("match arms do not agree on unit output".into()),
    }
}

fn emit_if<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    condition: &ScalarExpression,
    then_branch: &ScalarBlock,
    else_branch: &ScalarBlock,
) -> Result<EmitValue<'ctx>, String> {
    let condition = take_basic(emit_expression(context, state, condition)?)?.into_int_value();
    emit_if_value(
        context,
        state,
        condition,
        then_branch,
        else_branch,
        |state, block| emit_block(context, state, block),
    )
}
fn emit_unit_if<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    condition: &ScalarExpression,
    then_branch: &ScalarBlock,
) -> Result<EmitValue<'ctx>, String> {
    let condition = take_basic(emit_expression(context, state, condition)?)?.into_int_value();
    let function = state
        .builder
        .get_insert_block()
        .ok_or_else(|| "missing insertion block".to_owned())?
        .get_parent()
        .ok_or_else(|| "missing function".to_owned())?;
    let then_block = context.append_basic_block(function, "if.then");
    let merge = context.append_basic_block(function, "if.merge");
    state
        .builder
        .build_conditional_branch(condition, then_block, merge)
        .map_err(builder_error)?;
    state.builder.position_at_end(then_block);
    emit_block(context, state, then_branch)?;
    state
        .builder
        .build_unconditional_branch(merge)
        .map_err(builder_error)?;
    state.builder.position_at_end(merge);
    Ok(EmitValue::Unit)
}

fn emit_project_unit_if<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    condition: EmitValue<'ctx>,
    then_branch: &ScalarBlock,
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    let condition = take_basic(condition)?.into_int_value();
    let function = state
        .builder
        .get_insert_block()
        .ok_or_else(|| "missing insertion block".to_owned())?
        .get_parent()
        .ok_or_else(|| "missing function".to_owned())?;
    let then_block = context.append_basic_block(function, "if.then");
    let merge = context.append_basic_block(function, "if.merge");
    state
        .builder
        .build_conditional_branch(condition, then_block, merge)
        .map_err(builder_error)?;
    state.builder.position_at_end(then_block);
    emit_project_block(context, state, then_branch, module, modules)?;
    state
        .builder
        .build_unconditional_branch(merge)
        .map_err(builder_error)?;
    state.builder.position_at_end(merge);
    Ok(EmitValue::Unit)
}

pub(super) fn emit_if_value<'ctx, 'module, F>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    condition: inkwell::values::IntValue<'ctx>,
    then_branch: &ScalarBlock,
    else_branch: &ScalarBlock,
    emit: F,
) -> Result<EmitValue<'ctx>, String>
where
    F: Fn(&mut EmitState<'ctx, 'module>, &ScalarBlock) -> Result<EmitValue<'ctx>, String>,
{
    let function = state
        .builder
        .get_insert_block()
        .ok_or_else(|| "missing insertion block".to_owned())?
        .get_parent()
        .ok_or_else(|| "missing function".to_owned())?;
    let then_block = context.append_basic_block(function, "if.then");
    let else_block = context.append_basic_block(function, "if.else");
    let merge = context.append_basic_block(function, "if.merge");
    state
        .builder
        .build_conditional_branch(condition, then_block, else_block)
        .map_err(builder_error)?;
    state.builder.position_at_end(then_block);
    let incoming_owners = state.return_owner_flags.clone();
    state.return_owner_flags = incoming_owners.clone();
    let then_value = emit(state, then_branch)?;
    let then_owners = state.return_owner_flags.clone();
    state
        .builder
        .build_unconditional_branch(merge)
        .map_err(builder_error)?;
    let then_end = state.builder.get_insert_block().expect("then block");
    state.builder.position_at_end(else_block);
    state.return_owner_flags = incoming_owners.clone();
    let else_value = emit(state, else_branch)?;
    let else_owners = state.return_owner_flags.clone();
    state
        .builder
        .build_unconditional_branch(merge)
        .map_err(builder_error)?;
    let else_end = state.builder.get_insert_block().expect("else block");
    state.builder.position_at_end(merge);
    state.return_owner_flags = incoming_owners;
    for output in state.return_owner_slots.keys().copied().collect::<Vec<_>>() {
        match (then_owners.get(&output), else_owners.get(&output)) {
            (Some(then_owner), Some(else_owner)) => {
                let phi = state
                    .builder
                    .build_phi(context.bool_type(), &format!("return_owner_{output}"))
                    .map_err(builder_error)?;
                phi.add_incoming(&[(then_owner, then_end), (else_owner, else_end)]);
                state
                    .return_owner_flags
                    .insert(output, phi.as_basic_value().into_int_value());
            }
            (None, None) => {}
            _ => {
                return Err(format!(
                    "conditional return lacks owner for output {output}"
                ))
            }
        }
    }
    match (then_value, else_value) {
        (EmitValue::Unit, EmitValue::Unit) => Ok(EmitValue::Unit),
        (EmitValue::Basic(then_value), EmitValue::Basic(else_value)) => {
            let phi = state
                .builder
                .build_phi(then_value.get_type(), "if")
                .map_err(builder_error)?;
            phi.add_incoming(&[(&then_value, then_end), (&else_value, else_end)]);
            Ok(EmitValue::Basic(phi.as_basic_value()))
        }
        (
            EmitValue::Aggregate {
                value: then_value,
                outputs,
            },
            EmitValue::Aggregate {
                value: else_value,
                outputs: else_outputs,
            },
        ) if outputs == else_outputs => {
            let phi = state
                .builder
                .build_phi(then_value.get_type(), "if")
                .map_err(builder_error)?;
            phi.add_incoming(&[(&then_value, then_end), (&else_value, else_end)]);
            Ok(EmitValue::Aggregate {
                value: phi.as_basic_value().into_struct_value(),
                outputs,
            })
        }
        _ => Err("conditional branches have different LLVM values".into()),
    }
}
