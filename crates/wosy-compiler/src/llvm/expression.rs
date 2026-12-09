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
    let value = emit_expression_inner(context, state, expression)?;
    super::checked_retirement::track_selected_release_expression(context, state, expression, &value)?;
    Ok(value)
}

fn emit_expression_inner<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
) -> Result<EmitValue<'ctx>, String> {
    match expression {
        ScalarExpression::Contextual { binding, ty, .. } => {
            let &(slot, ref stored) = state.contextual_storage.get(binding)
                .ok_or_else(|| "missing prepared LLVM contextual storage".to_owned())?;
            if stored != ty {
                return Err("invalid prepared LLVM contextual storage type".to_owned());
            }
            memory::load_place_value(context, state, slot, ty)
        }
        ScalarExpression::RuntimeMatch(_) => Err("legacy runtime match lacks a native tagged-union receipt".to_owned()),
        ScalarExpression::AnonymousCallable { .. } => Err("unprepared inline callable".into()),
        ScalarExpression::CallableLiteral(literal) => super::closure_cells::emit_literal(context, state, literal),
        ScalarExpression::Match { scrutinee, arms, scrutinee_type, .. } => {
            if let Some(result) = emit_projected_branch_outputs(context, state, expression, 1, ExpressionPath::Single)? {
                return Ok(result);
            }
            let value = emit_expression(context, state, scrutinee)?;
            emit_match_value(context, state, value,
                scrutinee_type.as_ref().ok_or("match scrutinee type was not resolved")?, arms,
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
                state.globals.is_nominal_indirect(&global.as_pointer_value()))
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
        ScalarExpression::IndexedInvoke { .. } => Err("indexed invocation requires prepared lexical callable storage".into()),
        ScalarExpression::GeneratedArray { factory, count, span } => {
            let ty = state.body_call_nodes.and_then(|nodes| nodes.checked_expression_type(expression))
                .or_else(|| state.initializer_nodes.and_then(|nodes| nodes.checked_generated_array_type(expression)))
                .ok_or("generated array is missing its checked type")?;
            memory::emit_generated_array_attempt(context, state, ty, factory, count, *span, ExpressionPath::Single, None, false)
        }
        ScalarExpression::IndexedCall { place, arguments, span } =>
            emit_indexed_callable(context, state, place, arguments, *span, ExpressionPath::Single),
        ScalarExpression::IndexedRead { place, .. } => emit_place_value(context, state, place),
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
            if let Some(probe) = super::automatic_presence::direct(state, expression) {
                return super::automatic_presence::emit(context, state, probe, None);
            }
            if let Some(value) = super::ownership::guarded_scalar_condition(state, expression)? {
                return Ok(value);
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
            if matches!(selected, Some(PreparedCall::Core(CoreOperationId::ArrayLen))) {
                return super::memory::emit_array_len(context, state, expression, arguments, None);
            }
            if emit_module_array_effect(context, state, &selected, arguments, None)? {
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
                if matches!(arguments.as_slice(), [ScalarExpression::CheckedAddress { place: crate::ScalarPlace::Name { name, .. }, .. }]
                    if state.storage.get(name).is_some_and(|(_, ty)| matches!(ty, ScalarType::Array { .. }))
                        || state.runtime_array_lengths.contains_key(name))
                {
                    return emit_local_array_length(context, state, arguments);
                }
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
        } => emit_if(context, state, expression, condition, then_branch, else_branch),
        ScalarExpression::UnitIf {
            condition,
            then_branch,
            ..
        } => emit_unit_if(context, state, expression, condition, then_branch),
        ScalarExpression::Block(block) => emit_block(context, state, block),
        ScalarExpression::RawAddress { place, .. }
        | ScalarExpression::CheckedAddress { place, .. } => {
            if packed_bits::PackedField::of_place(state, place).is_some() {
                return Err("a packed field has no independent address; borrow the backing value instead".into());
            }
            let slot = place_pointer(context, state, place, None)?;
            let address = if matches!(expression, ScalarExpression::CheckedAddress { .. })
                && (state.storage.fallible_slots.contains(&slot)
                    || state.globals.is_fallible_array(&slot)
                    || state.project_names.is_some_and(|names|
                        names.scopes.iter().any(|scope| scope.globals.is_fallible_array(&slot))))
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
    let location = place_pointer(context, state, place, project)?;
    callable_value::invoke(context, state, location, &signature, span, arguments, project)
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
            let condition = take_basic(path.emit(context, state, condition)?)?.into_int_value();
            emit_if_value(context, state, condition, then_branch, else_branch, expression, |state, block| {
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
            let condition = take_basic(path.emit(context, state, condition)?)?.into_int_value();
            return emit_if_value(context, state, condition, then_branch, else_branch, expression, |state, block| {
                path.emit_block(context, state, block, BlockEmission::QualifiedArray(expected, allocator))
            });
        }
        ScalarExpression::Block(block) if allocator.is_some() => {
            return path.emit_block(context, state, block, BlockEmission::QualifiedArray(expected, allocator.expect("qualified result")));
        }
        ScalarExpression::Match { scrutinee, arms, scrutinee_type, .. } => {
            if let Some(allocator) = allocator {
                let value = path.emit(context, state, scrutinee)?;
                let ty = scrutinee_type.as_deref().ok_or("match scrutinee type was not resolved")?;
                return emit_match_value(context, state, value, ty, arms, |state, block| {
                    path.emit_block(context, state, block, BlockEmission::QualifiedArray(expected, allocator))
                });
            }
            return emit_contextual_match(context, state, expression, expected, path);
        }
        ScalarExpression::If { .. } | ScalarExpression::Block(_) =>
            return emit_contextual_aggregate(context, state, expression, expected, path),
        ScalarExpression::GeneratedArray { factory, count, span } =>
            return memory::emit_generated_array_attempt(context, state, expected, factory, count, *span, path, allocator, false),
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
    if aggregate_transfer::fallible_allocation_expression_at(state, expression)
        || aggregate_transfer::ordinary_fallible_allocation_expression_at(state, expression)
    {
        return emit_contextual_numeric(context, state, expression, expected, ExpressionPath::Project { module, modules });
    }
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
            if matches!(expected, ScalarType::Struct(_) | ScalarType::Callable { .. }) =>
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
        ScalarExpression::StructLiteral { .. } => {
            emit_struct_literal(context, state, expected, expression, ExpressionPath::Project { module, modules })
        }
        ScalarExpression::ArrayLiteral { elements, .. } => {
            emit_array_literal(context, state, expected, elements, ExpressionPath::Project { module, modules })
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
    let value = emit_project_expression_inner(context, state, expression, module, modules)?;
    super::checked_retirement::track_selected_release_expression(context, state, expression, &value)?;
    Ok(value)
}

fn emit_project_expression_inner<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    if matches!(expression, ScalarExpression::Name { .. }) {
        super::aggregate_transfer::publish_checked_forwarded_absence(context, state, expression)?;
    }
    match expression {
        ScalarExpression::RuntimeMatch(_) | ScalarExpression::Contextual { .. } =>
            emit_expression(context, state, expression),
        ScalarExpression::Name { name, .. } if name == "null" => {
            super::projected_owner::capture_indexed_null(context, state, expression)?;
            Ok(EmitValue::Basic(context.ptr_type(AddressSpace::default()).const_null().into()))
        }
        ScalarExpression::AnonymousCallable { .. } => Err("unprepared inline callable".into()),
        ScalarExpression::CallableLiteral(literal) => super::closure_cells::emit_literal(context, state, literal),
        ScalarExpression::Match { scrutinee, arms, scrutinee_type, .. } => {
            if let Some(result) = emit_projected_branch_outputs(context, state, expression, 1, ExpressionPath::Project { module, modules })? {
                return Ok(result);
            }
            let value = emit_project_expression(context, state, scrutinee, module, modules)?;
            emit_match_value(context, state, value,
                scrutinee_type.as_ref().ok_or("match scrutinee type was not resolved")?, arms,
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
        ScalarExpression::IndexedInvoke { selected, arguments, .. } => {
            if let Some(value) = super::aggregate_transfer::try_emit_indexed_checked_backing(
                context, state, expression, arguments, (module, modules),
            )? {
                return Ok(value);
            }
            super::local_callable::invoke_indexed(context, state, selected, arguments, ProjectCallScope { module, modules })
        }
        ScalarExpression::GeneratedArray { factory, count, span } => {
            let ty = state.body_call_nodes.and_then(|nodes| nodes.checked_expression_type(expression))
                .or_else(|| state.initializer_nodes.and_then(|nodes| nodes.checked_generated_array_type(expression)))
                .ok_or("generated array is missing its checked type")?;
            memory::emit_generated_array_attempt(context, state, ty, factory, count, *span, ExpressionPath::Project { module, modules }, None, false)
        }
        ScalarExpression::IndexedCall { place, arguments, span } =>
            emit_indexed_callable(context, state, place, arguments, *span, ExpressionPath::Project { module, modules }),
        ScalarExpression::IndexedRead { place, .. } => emit_place_value_in_project(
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
            if matches!(selected, Some(PreparedCall::Core(CoreOperationId::ArrayLen))) {
                return super::memory::emit_array_len(context, state, expression, arguments,
                    Some(ProjectCallScope { module, modules }));
            }
            if emit_module_array_effect(context, state, &selected, arguments,
                Some(ProjectCallScope { module, modules }))?
            {
                return Ok(EmitValue::Unit);
            }
            if super::projected_owner::release_indexed_root(context, state, expression)?
                || super::projected_owner::release_indexed_child(context, state, expression)? {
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
                if matches!(arguments.as_slice(), [ScalarExpression::CheckedAddress { place: crate::ScalarPlace::Name { name, .. }, .. }]
                    if state.storage.get(name).is_some_and(|(_, ty)| matches!(ty, ScalarType::Array { .. }))
                        || state.runtime_array_lengths.contains_key(name))
                {
                    return emit_local_array_length(context, state, arguments);
                }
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
            if let Some(probe) = super::automatic_presence::direct(state, expression) {
                return super::automatic_presence::emit(context, state, probe, Some((module, modules)));
            }
            if let Some(value) = super::ownership::guarded_scalar_condition(state, expression)? {
                return Ok(value);
            }
            emit_binary_expression(context, state, operator, left, right, path)
        }
        ScalarExpression::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => {
            let condition = emit_project_expression(context, state, condition, module, modules)?;
            emit_project_if(
                context,
                state,
                expression,
                condition,
                then_branch,
                else_branch,
                module,
                modules,
            )
        }
        ScalarExpression::UnitIf {
            condition,
            then_branch,
            ..
        } => {
            let condition = emit_project_expression(context, state, condition, module, modules)?;
            emit_project_unit_if(context, state, expression, condition, then_branch, module, modules)
        }
        ScalarExpression::Block(block) => {
            emit_project_block(context, state, block, module, modules)
        }
        ScalarExpression::RawAddress { place, .. }
        | ScalarExpression::CheckedAddress { place, .. } => {
            if packed_bits::PackedField::of_place(state, place).is_some() {
                return Err("a packed field has no independent address; borrow the backing value instead".into());
            }
            let slot = match super::projected_owner::capture_indexed_address(context, state, expression)? {
                Some(address) => address,
                None => place_pointer(context, state, place, Some(ProjectCallScope { module, modules }))?,
            };
            let address = if matches!(expression, ScalarExpression::CheckedAddress { .. })
                && (state.storage.fallible_slots.contains(&slot)
                    || state.globals.is_fallible_array(&slot)
                    || state.project_names.is_some_and(|names|
                        names.scopes.iter().any(|scope| scope.globals.is_fallible_array(&slot))))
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
        Alloc => "alloc",
        Free => "free",
        Invalidate => "invalidate",
        Rebind => "rebind",
        ArrayLen => "array_len",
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

pub(super) fn emit_module_array_initializer<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    binding: &crate::ScalarBinding,
    project: Option<ProjectCallScope<'_>>,
) -> Result<Option<EmitValue<'ctx>>, String> {
    let Some((global, _)) = state.globals.get(&binding.name) else { return Ok(None); };
    if let Some(nodes) = state.initializer_nodes {
        let alias = wosy_syntax::SourceSpan::new(nodes.source().clone(), binding.name_span);
        if let Some(target) = state.module_scalar_alias_target(&alias) {
            if nodes.module_callable_value(&binding.value) != Some(target) {
                return Err("module scalar alias lost its prepared function value".into());
            }
            let symbol = state.module_array_constructor_symbol(target)?;
            let function = state.functions[symbol];
            state.module_callable_selections.insert(alias, HashMap::from([(target.clone(), BTreeSet::new())]));
            return Ok(Some(EmitValue::Basic(function.as_global_value().as_pointer_value().into())));
        }
    }
    if let Some(declaration) = state.globals.4.get(&global.as_pointer_value()) {
        let target = state.module_array_constructor_symbol(declaration)?;
        let function = state.functions.get(target)
            .filter(|_| state.globals.returned_extent(target).is_some())
            .ok_or("module array alias lost its counted constructor")?;
        let nodes = state.initializer_nodes.ok_or("module array alias lacks prepared initialization")?;
        if nodes.module_callable_value(&binding.value) != Some(declaration) {
            return Err("module array alias lost its prepared function value".into());
        }
        let alias = wosy_syntax::SourceSpan::new(nodes.source().clone(), binding.name_span);
        state.module_callable_selections.insert(alias, HashMap::from([(declaration.clone(), BTreeSet::new())]));
        return Ok(Some(EmitValue::Basic(function.as_global_value().as_pointer_value().into())));
    }
    let Some(origin) = state.globals.2.get(&global.as_pointer_value()).cloned() else {
        return Ok(None);
    };
    let count = state.globals.runtime_extent(*global).ok_or("missing module call extent slot")?;
    let ScalarExpression::Call { arguments, .. } = &binding.value else {
        return Err("module array initializer lost its checked call".into());
    };
    let selected = state.prepared_call(&binding.value)?;
    let target = match &origin {
        crate::scalar::ModuleArrayExtentSource::Alias { binding: alias, routes } => {
            let nodes = state.initializer_nodes.ok_or("module array alias lacks prepared initialization")?;
            if !matches!(nodes.target(&binding.value)?, crate::scalar::control::ModuleInitializationCallTarget::CallableBinding(declaration)
                if declaration == alias)
            {
                return Err("module array alias changed its prepared declaration".into());
            }
            let (constructor, _) = routes.first().ok_or("module array alias lost its constructor")?;
            state.module_array_constructor_symbol(constructor)?
        }
        _ => selected.as_ref().and_then(PreparedCall::symbol)
            .ok_or("module array initializer lost its prepared target")?,
    };
    let Some(ScalarType::Callable { parameters, .. }) = state.signatures.get(target) else {
        return Err(state.missing_prepared_signature(target));
    };
    let alias_callee = if let crate::scalar::ModuleArrayExtentSource::Alias { binding: alias, routes } = &origin {
        let ScalarExpression::Call { receiver, name, .. } = &binding.value else {
            return Err("module array alias call is outside its prepared module".into());
        };
        let globals = if receiver.is_some() {
            let project = state.project_names.ok_or("qualified module array alias lacks project scope")?;
            let position = *project.positions.get(&alias.source).ok_or("unknown module array alias scope")?;
            &project.scopes[position].globals
        } else {
            state.globals
        };
        let (storage, _) = globals.get(name).ok_or("missing module array callable alias storage")?;
        if globals.4.get(&storage.as_pointer_value()) != routes.first().map(|(target, _)| target) {
            return Err("module array callable alias changed its prepared storage".into());
        }
        Some(state.builder.build_load(context.ptr_type(AddressSpace::default()),
            storage.as_pointer_value(), "module_array_constructor").map_err(builder_error)?.into_pointer_value())
    } else {
        None
    };
    let ArgumentsWithFrameRoots { values, roots } = emit_contextual_arguments(context, state, arguments, parameters, project)?;
    let result = match origin {
        crate::scalar::ModuleArrayExtentSource::Argument(argument) => {
            let Some(EmitValue::Basic(BasicValueEnum::IntValue(extent))) = values.get(argument) else {
                return Err("module array initializer lost its evaluated extent argument".into());
            };
            let extent = *extent;
            let result = emit_call_values(context, state, target, values)?;
            state.builder.build_store(count.as_pointer_value(), extent).map_err(builder_error)?;
            result
        }
        crate::scalar::ModuleArrayExtentSource::Returned(routes)
            if routes.first().is_some_and(|(_, site)| state.globals.returned_extent(target) == Some(site)) =>
        {
            emit_call_values_with_extent(context, state, target, values, Some(count.as_pointer_value()))?
        }
        crate::scalar::ModuleArrayExtentSource::Alias { binding: alias, routes }
            if routes.first().is_some_and(|(_, site)| state.globals.returned_extent(target) == Some(site)) =>
        {
            state.require_selected_module_owners(&alias, arguments)?;
            let callee = alias_callee.ok_or("missing loaded module array constructor")?;
            let mut inputs = values.into_iter().map(|value| take_basic(value).map(BasicMetadataValueEnum::from))
                .collect::<Result<Vec<_>, _>>()?;
            inputs.push(count.as_pointer_value().into());
            let call = state.builder.build_indirect_call(state.functions[target].get_type(), callee,
                &inputs, "module_array_constructor_call").map_err(builder_error)?;
            let ValueKind::Basic(result) = call.try_as_basic_value() else {
                return Err("module array callable alias changed its owning result".into());
            };
            EmitValue::Basic(result)
        }
        _ => return Err("module array initializer lost its exact extent route".into()),
    };
    release_argument_frame_roots(state, roots)?;
    if !matches!(result, EmitValue::Basic(BasicValueEnum::PointerValue(_))) {
        return Err("module array initializer lost its ordinary owning result".into());
    }
    Ok(Some(result))
}

pub(super) fn emit_module_array_alias_assignment<'ctx>(
    state: &mut EmitState<'ctx, '_>, assignment: &crate::scalar::ScalarAssignment,
) -> Result<bool, String> {
    let ([destination], [value]) = (assignment.targets.as_slice(), assignment.values.as_slice()) else {
        return Ok(false);
    };
    let crate::ScalarPlace::Name { name, .. } = &destination.place else { return Ok(false); };
    if state.storage.get(name).is_some() { return Ok(false); }
    let Some((slot, _)) = state.globals.get(name) else { return Ok(false); };
    if let Some(nodes) = state.body_call_nodes {
        if let Some(alias) = nodes.module_direct_destination(&destination.place)
        {
            if let Some(targets) = state.module_scalar_alias_targets(alias) {
                let replacement = nodes.callable_value_declaration(value)
                    .filter(|replacement| targets.contains(replacement))
                    .ok_or("module callable write lost its exact constructor")?;
                let initial = state.module_array_constructor_symbol(&targets[0])?;
                let target = state.module_array_constructor_symbol(replacement)?;
                let function = state.functions.get(target).filter(|function|
                    function.get_type() == state.functions[initial].get_type())
                    .ok_or("module callable write changed its receipt ABI")?;
                state.builder.build_store(slot.as_pointer_value(), function.as_global_value().as_pointer_value())
                    .map_err(builder_error)?;
                return Ok(true);
            }
        }
    }
    if let Some((nodes, alias)) = state.initializer_nodes.and_then(|nodes|
        Some((nodes, nodes.module_destination(&destination.place)?))) {
        if let Some(targets) = state.module_scalar_alias_targets(alias) {
            let replacement = nodes.module_callable_value(value)
                .filter(|replacement| targets.contains(replacement))
                .ok_or("module scalar alias write lost its prepared target")?;
            if !state.module_callable_selections.contains_key(alias) {
                return Err("module scalar alias write requires its initialized slot".into());
            }
            let target = state.module_array_constructor_symbol(replacement)?;
            let initial = state.module_array_constructor_symbol(&targets[0])?;
            let function = state.functions.get(target).filter(|function|
                function.get_type() == state.functions[initial].get_type())
                .ok_or("module scalar alias replacement changed its LLVM signature")?;
            state.builder.build_store(slot.as_pointer_value(), function.as_global_value().as_pointer_value())
                .map_err(builder_error)?;
            state.module_callable_selections.insert(alias.clone(), HashMap::from([(replacement.clone(), BTreeSet::new())]));
            return Ok(true);
        }
    }
    let Some(initial) = state.globals.4.get(&slot.as_pointer_value()) else { return Ok(false); };
    let nodes = state.initializer_nodes.ok_or("module array callable write lacks prepared initialization")?;
    let alias = nodes.module_destination(&destination.place)
        .ok_or("module array callable write lost its prepared storage")?;
    if !state.module_callable_selections.contains_key(alias) {
        return Err("module array callable write requires its initialized slot".into());
    }
    let replacement = nodes.module_callable_value(value)
        .ok_or("module array callable write lost its prepared target")?;
    let target = state.module_array_constructor_symbol(replacement)?;
    let initial = state.module_array_constructor_symbol(initial)?;
    let function = state.functions.get(target).filter(|function|
        state.globals.returned_extent(target).is_some() && function.get_type() == state.functions[initial].get_type())
        .ok_or("module array callable replacement changed its counted result ABI")?;
    state.builder.build_store(slot.as_pointer_value(), function.as_global_value().as_pointer_value())
        .map_err(builder_error)?;
    state.module_callable_selections.insert(alias.clone(), HashMap::from([(replacement.clone(), BTreeSet::new())]));
    Ok(true)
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
    if matches!(selected, PreparedCall::Indirect(_)) {
        if let Some(nodes) = state.initializer_nodes {
            if let crate::scalar::control::ModuleInitializationCallTarget::CallableBinding(alias) =
                nodes.target(expression)?
            {
                if let Some(declaration) = state.module_scalar_alias_target(alias) {
                    let ScalarExpression::Call { span, .. } = expression else { unreachable!("prepared call"); };
                    if receiver.is_some() || &alias.source != nodes.source() || span.start <= alias.range.end {
                        return Err("module scalar alias call requires its initialized local module slot".into());
                    }
                    let (storage, ScalarType::Callable { parameters, outputs }) =
                        state.globals.get(name).ok_or("missing module scalar alias storage")?
                    else { return Err("invalid module scalar alias storage".into()); };
                    let symbol = state.module_array_constructor_symbol(declaration)?;
                    let abi = state.functions[symbol].get_type();
                    if abi != function_type(context, &ScalarType::Callable { outputs: outputs.clone(), parameters: parameters.clone() }, state.target_layout)? {
                        return Err("module scalar alias has an incompatible LLVM signature".into());
                    }
                    let callee = state.builder.build_load(context.ptr_type(AddressSpace::default()),
                        storage.as_pointer_value(), "module_unit_target").map_err(builder_error)?.into_pointer_value();
                    let ArgumentsWithFrameRoots { values, roots } =
                        emit_contextual_arguments(context, state, arguments, parameters, project)?;
                    let values = values.into_iter().map(|value| take_basic(value).map(Into::into))
                        .collect::<Result<Vec<BasicMetadataValueEnum<'ctx>>, _>>()?;
                    state.require_selected_module_owners(alias, arguments)?;
                    let call = state.builder.build_indirect_call(abi, callee, &values, "")
                        .map_err(builder_error)?;
                    release_argument_frame_roots(state, roots)?;
                    return ordinary_call_result(call.try_as_basic_value(), outputs);
                }
            }
        }
    }
    if matches!(selected, PreparedCall::Indirect(_)) {
        if let Some(nodes) = state.body_call_nodes {
            if let ResolvedCallTarget::ModuleCallable { source, declaration_span, .. } = nodes.target(expression)? {
                let alias = wosy_syntax::SourceSpan::new(source.clone(), *declaration_span);
                if let Some(symbol) = state.closed_module_scalar_alias(&alias) {
                    if receiver.is_some() || project.is_some_and(|scope| &scope.module.source != source) {
                        return Err("scalar callable alias requires its local module slot".into());
                    }
                    let (storage, signature @ ScalarType::Callable { parameters, outputs }) =
                        state.globals.get(name).ok_or("missing scalar callable alias storage")?
                    else { return Err("invalid scalar callable alias storage".into()); };
                    let abi = function_type(context, signature, state.target_layout)?;
                    if state.functions[symbol].get_type() != abi {
                        return Err("scalar callable alias has an incompatible LLVM signature".into());
                    }
                    let ArgumentsWithFrameRoots { values, roots } =
                        emit_contextual_arguments(context, state, arguments, parameters, project)?;
                    let values = values.into_iter().map(|value| take_basic(value).map(Into::into))
                        .collect::<Result<Vec<BasicMetadataValueEnum<'ctx>>, _>>()?;
                    let callee = state.builder.build_load(context.ptr_type(AddressSpace::default()),
                        storage.as_pointer_value(), "module_scalar_target").map_err(builder_error)?.into_pointer_value();
                    let absent = state.builder.build_is_null(callee, "module_scalar_target_uninitialized")
                        .map_err(builder_error)?;
                    super::emit_checked_place_guard(context, state, absent,
                        "module_scalar_call_panic", "module_scalar_call_continue")?;
                    let call = state.builder.build_indirect_call(abi, callee, &values, "module_scalar_call")
                        .map_err(builder_error)?;
                    release_argument_frame_roots(state, roots)?;
                    return ordinary_call_result(call.try_as_basic_value(), outputs);
                }
            }
        }
    }
    if let PreparedCall::Local(key) = selected {
        return super::local_callable::invoke(context, state, *key, arguments, project);
    }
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
            return callable_value::invoke(context, state, address, &expected, span, arguments, project);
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
    if let (ScalarExpression::Call { span, .. }, Some(function)) =
        (expression, state.builder.get_insert_block().and_then(|block| block.get_parent()))
    {
        if matches!(function.get_name().to_str().ok().and_then(|symbol| state.globals.returned_extent(symbol)),
            Some(crate::scalar::ModuleArrayReturnSite::Forward(spans)) if spans.contains(span))
        {
            let Some(BasicValueEnum::PointerValue(destination)) = function.get_last_param() else {
                return Err("module array forwarding call lost its extent destination".into());
            };
            let values = emit_contextual_arguments(context, state, arguments, parameters, project)?;
            let result = emit_call_values_with_extent(context, state, target, values.values, Some(destination))?;
            release_argument_frame_roots(state, values.roots)?;
            return Ok(result);
        }
    }
    if let Some(value) = aggregate_transfer::emit_private_runtime_access_call(
        context, state, expression, target, arguments, parameters, project,
    )? {
        return Ok(value);
    }
    if let Some(value) = aggregate_transfer::emit_borrowed_extent_call(
        context, state, expression, target, arguments, parameters, project,
    )? {
        return Ok(value);
    }
    let backing_route = state.aggregate.as_ref().and_then(|frame| {
        let ordinal = state.body_call_nodes?.expression_ordinal(expression)?;
        let plan = frame.plan();
        if matches!(plan.fixed_view_backing, Some(crate::scalar::FixedViewBacking::Forward { call }) if call == ordinal) {
            Some(None)
        } else {
            plan.fixed_view_sinks.get(&ordinal).map(|array| Some(array.clone()))
        }
    });
    if let Some(backing) = backing_route {
        if arguments.len() != parameters.len() || !matches!(parameters.as_slice(), [] | [ScalarType::U8]) {
            return Err("closed fixed view call changed its scalar inputs".into());
        }
        let ScalarType::Callable { outputs, .. } = &state.signatures[target] else {
            return Err("fixed view callable lost ordinary signature".into());
        };
        let [output] = outputs.outputs.as_slice() else {
            return Err("fixed view callable changed ordinary result arity".into());
        };
        if !matches!(output.ty, ScalarType::Struct(_)) {
            return Err("fixed view callable changed its ordinary result type".into());
        }
        let (record, bytes) = match backing {
            Some(array) => (
                entry_storage_alloca(context, state, &output.ty, "fixed_view.result")?,
                entry_storage_alloca(context, state, &array, "fixed_view.backing")?,
            ),
            None => (
                aggregate_transfer::fixed_view_result_destination(state)?,
                super::fixed_view_backing_parameter(state)?,
            ),
        };
        let callee = state.functions[target];
        let kind = callee.get_type();
        if callee.get_linkage() != Linkage::Internal || kind.get_return_type().is_some()
            || kind.get_param_types().len() != parameters.len() + 2
            || !kind.get_param_types()[parameters.len()..].iter().all(|slot| slot.is_pointer_type())
        {
            return Err("closed fixed view callable changed its destination lanes".into());
        }
        let ArgumentsWithFrameRoots { values, roots } = emit_contextual_arguments(context, state, arguments, parameters, project)?;
        let mut operands = values.into_iter().map(|value| take_basic(value).map(BasicMetadataValueEnum::from))
            .collect::<Result<Vec<_>, _>>()?;
        operands.push(record.into());
        operands.push(bytes.into());
        state.builder.build_call(callee, &operands, "").map_err(builder_error)?;
        release_argument_frame_roots(state, roots)?;
        return Ok(EmitValue::Basic(record.into()));
    }
    let ArgumentsWithFrameRoots { values, roots } = emit_contextual_arguments(context, state, arguments, parameters, project)?;
    if let ScalarExpression::Call { span, .. } = expression {
        if let Some(slots) = state.checked_retirement.as_ref()
            .and_then(|frame| frame.outgoing.get(&(span.start, span.end))).cloned()
        {
            let result = emit_prepared_retirement_call(context, state, target, values, slots)?;
            release_argument_frame_roots(state, roots)?;
            return Ok(result);
        }
    }
    let ordinary_fallible = aggregate_transfer::ordinary_fallible_allocation_call_at(state, expression);
    if ordinary_fallible || aggregate_transfer::fallible_allocation_call_at(state, expression) {
        let result = emit_sealed_allocation_call_values(context, state, target, &values)?;
        release_argument_frame_roots(state, roots)?;
        if !ordinary_fallible {
            return Ok(EmitValue::Basic(result.into()));
        }
        let parent = state.builder.get_insert_block().and_then(|block| block.get_parent())
            .ok_or("missing sealed ordinary allocation caller")?;
        let present = context.append_basic_block(parent, "ordinary.allocation_present");
        let absent = context.append_basic_block(parent, "ordinary.allocation_absent");
        let succeeded = state.builder.build_extract_value(result, 0, "ordinary.allocation_succeeded")
            .map_err(builder_error)?.into_int_value();
        state.builder.build_conditional_branch(succeeded, present, absent).map_err(builder_error)?;
        state.builder.position_at_end(absent);
        emit_terminal_system_panic(context, state)?;
        state.builder.position_at_end(present);
        let payload = state.builder.build_extract_value(result, 1, "ordinary.allocation_payload")
            .map_err(builder_error)?;
        return Ok(EmitValue::Basic(payload));
    }
    if let Some(value) = aggregate_transfer::emit_array_descriptor_call(context, state, expression, target, arguments, &values)? {
        release_argument_frame_roots(state, roots)?;
        return Ok(value);
    }
    let grouped = state.aggregate.as_ref().and_then(|aggregate| {
        let ordinal = state.body_call_nodes?.expression_ordinal(expression)?;
        aggregate.plan().grouped_owning_extent_calls.get(&ordinal).copied()
    });
    if let Some(declaration) = grouped {
        let [argument @ ScalarExpression::Name { name, .. }, ..] = arguments else {
            return Err("grouped owning extent requires a whole lexical owner".into());
        };
        if state.body_call_nodes.and_then(|nodes| nodes.lexical_expression_declaration(argument)) != Some(declaration) {
            return Err("grouped owning extent changed its lexical owner".into());
        }
        let [EmitValue::Basic(owner), tail @ ..] = values.as_slice() else {
            return Err("grouped owning extent lost its backing argument".into());
        };
        let descriptor_type = runtime_array::descriptor_type(context);
        let descriptor = match *owner {
            BasicValueEnum::PointerValue(backing) => {
                let extent = memory::capture_grouped_owning_extent(context, state, name, declaration, backing)?
                    .ok_or("grouped owning call lacks an authenticated array extent")?;
                runtime_array::descriptor(context, state.builder, backing, extent)?
            }
            BasicValueEnum::StructValue(row)
                if row.get_type() == descriptor_type
                    && state.storage.get(name).is_some_and(|(_, ty)|
                        matches!(ty, ScalarType::RuntimeArray { .. })) => row,
            _ => return Err("grouped owning extent lost its authenticated argument representation".into()),
        };
        let mut args = vec![BasicMetadataValueEnum::from(descriptor)];
        for value in tail {
            let EmitValue::Basic(value) = value else {
                return Err("grouped owning transfer lost a scalar input lane".into());
            };
            args.push((*value).into());
        }
        let function = state.functions[target];
        let Some(ScalarType::Callable { outputs, .. }) = state.signatures.get(target) else {
            return Err("missing grouped owning transfer output signature".into());
        };
        if function.get_linkage() != Linkage::Internal || function.count_params() as usize != args.len()
            || function.get_type().get_param_types().first() != Some(&descriptor_type.into())
        {
            return Err("grouped owning transfer changed its private formal ABI".into());
        }
        let call = state.builder.build_call(function, &args, "grouped_array_result").map_err(builder_error)?;
        release_argument_frame_roots(state, roots)?;
        return ordinary_call_result(call.try_as_basic_value(), outputs);
    }
    reject_unpaired_fixed_copy_argument(state, arguments, parameters)?;
    aggregate_transfer::capture_checked_array_argument_extent(state, expression, arguments, &values)?;
    #[cfg(any(test, feature = "internal-checker"))]
    let contextual = state.body_call_nodes.and_then(|nodes| nodes.contextual_argument(expression))
        .map(|(binding, ty)| {
            let &(pointer, ref stored) = state.contextual_storage.get(binding)
                .ok_or("missing live contextual call binding")?;
            if stored != ty { return Err("contextual call binding type mismatch"); }
            Ok(pointer)
        }).transpose()?;
    #[cfg(not(any(test, feature = "internal-checker")))]
    let contextual = None;
    let specialized = state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(expression))
        .and_then(|ordinal| state.scalar_value_forward.filter(|(call, _)| *call == ordinal).map(|(_, entry)| entry))
        .or_else(|| {
            let allowed = state.scalar_value_initializer?;
            let (ordinal, _) = state.initializer_nodes?.bound_call(expression).ok()?;
            allowed.get(&ordinal).copied()
        });
    let result = if let Some(pointer) = contextual {
        if specialized.is_some() { return Err("contextual argument cannot share a private result sidecar".into()); }
        emit_call_values_with_context(context, state, target, values, Some(pointer))?
    } else if let Some(entry) = specialized {
        emit_private_scalar_value_call(context, state, target, entry, values)?
    } else {
        emit_call_values(context, state, target, values)?
    };
    release_argument_frame_roots(state, roots)?;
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

fn emit_prepared_retirement_call<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    target: &str,
    values: Vec<EmitValue<'ctx>>,
    mut flows: Vec<(usize, Vec<InvalidationCandidate>)>,
) -> Result<EmitValue<'ctx>, String> {
    let mut operands = values.iter().cloned().map(|value| take_basic(value).map(BasicMetadataValueEnum::from))
        .collect::<Result<Vec<_>, _>>()?;
    let function = *state.functions.get(target).ok_or("missing prepared checked-release callee")?;
    let count = operands.len();
    let abi = function.get_type().get_param_types();
    let descriptor = super::checked_retirement::owner_sidecar_type(context);
    if abi.len() != count + flows.len() || !abi[count..].iter().all(|ty| ty == &BasicMetadataTypeEnum::StructType(descriptor)) {
        return Err("prepared checked-release callee changed its owner ABI".into());
    }
    flows.sort_by_key(|(formal, _)| *formal);
    for (formal, sites) in flows {
        let distinct: BTreeSet<_> = sites.iter().map(|site| &site.place.binding).collect();
        let owners: BTreeSet<_> = distinct.iter().map(|binding| {
            let span = binding.declaration_span;
            (span.start, span.end)
        }).collect();
        if distinct.len() != owners.len() {
            return Err("ambiguous checked-release binding identity".into());
        }
        let owner = match distinct.len() {
            0 => return Err("missing checked-release owner".into()),
            1 => super::checked_retirement::make_owner_sidecar(context, state.builder,
                super::checked_retirement::original_release_owner(context, state, distinct.first().unwrap().declaration_span)?)?,
            _ => super::checked_retirement::selected_owner_argument(
                state, values.get(formal).ok_or("missing selected checked-release actual")?, &owners,
            ).ok_or("unsealed multi-owner checked-release transport")?,
        };
        operands.push(owner.into());
    }
    let call = state.builder.build_call(function, &operands, "").map_err(builder_error)?;
    let Some(ScalarType::Callable { outputs, .. }) = state.signatures.get(target) else {
        return Err("prepared checked-release callee lost its result signature".into());
    };
    ordinary_call_result(call.try_as_basic_value(), outputs)
}

fn emit_sealed_allocation_call_values<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, target: &str, values: &[EmitValue<'ctx>],
) -> Result<inkwell::values::StructValue<'ctx>, String> {
    let [EmitValue::Basic(BasicValueEnum::IntValue(count))] = values else {
        return Err("invalid sealed fallible allocation call argument".into());
    };
    let callee = state.functions.get(target).ok_or("missing sealed fallible allocation callable")?;
    let Some(ScalarType::Callable { outputs, .. }) = state.signatures.get(target) else {
        return Err("missing sealed fallible allocation callable signature".into());
    };
    let [output] = outputs.outputs.as_slice() else {
        return Err("invalid sealed fallible allocation output signature".into());
    };
    let pair = aggregate_transfer::fallible_allocation_result_type(context, &output.ty)?;
    if callee.get_linkage() != Linkage::Internal
        || callee.get_type() != pair.fn_type(&[context.i64_type().into()], false)
    {
        return Err("invalid sealed fallible allocation callable ABI".into());
    }
    let call = state.builder.build_call(*callee, &[(*count).into()], "fallible.rhs").map_err(builder_error)?;
    let Some(BasicValueEnum::StructValue(result)) = call.try_as_basic_value().basic() else {
        return Err("missing sealed fallible allocation result".into());
    };
    Ok(result)
}

fn reject_unpaired_fixed_copy_argument(
    state: &EmitState<'_, '_>,
    arguments: &[ScalarExpression],
    parameters: &[ScalarType],
) -> Result<(), String> {
    if let ([ScalarExpression::Name { name, .. }], [parameter @ ScalarType::RuntimeArray { .. }]) = (arguments, parameters) {
        let ty = state.storage.get(name).map(|(_, ty)| ty)
            .or_else(|| state.globals.get(name).map(|(_, ty)| ty));
        if ty.is_some_and(|ty| crate::scalar::fixed_copy_to_runtime(parameter, ty).is_some()) {
            return Err("fixed Copy owning argument requires a sealed owning receiver".into());
        }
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
    reject_unpaired_fixed_copy_argument(state, arguments, parameters)?;
    let values = emit_contextual_arguments(context, state, arguments, parameters, None)?;
    let result = emit_call_values(context, state, &target, values.values)?;
    release_argument_frame_roots(state, values.roots)?;
    Ok(result)
}

fn emit_local_array_length<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    arguments: &[ScalarExpression],
) -> Result<EmitValue<'ctx>, String> {
    let [ScalarExpression::CheckedAddress { place, .. }] = arguments else {
        return Err("array_len needs a prepared array owner for this reference".to_owned());
    };
    let crate::ScalarPlace::Name { name, .. } = place else {
        return Err("array_len needs a prepared direct array owner".to_owned());
    };
    let (_, ty) = state.storage.get(name).ok_or_else(|| format!("array_len cannot resolve {name}"))?;
    let value = match ty {
        ScalarType::Array { length, .. } => context.i64_type().const_int(*length, false),
        ScalarType::RuntimeArray { .. } => {
            let slot = *state.runtime_array_lengths.get(name)
                .ok_or_else(|| format!("array_len cannot resolve the extent slot of {name}"))?;
            state.builder.build_load(context.i64_type(), slot, "observed_array_extent")
                .map_err(builder_error)?.into_int_value()
        }
        _ => return Err(format!("array_len owner {name} has no array extent")),
    };
    Ok(EmitValue::Basic(value.into()))
}

fn allocation_root_name(place: &crate::ScalarPlace) -> Result<&str, String> {
    match place {
        crate::ScalarPlace::Contextual { .. } =>
            Err("contextual storage is not an allocation root".to_owned()),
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

fn emit_module_array_effect<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>,
    selected: &Option<PreparedCall<'_>>, arguments: &[ScalarExpression],
    project: Option<ProjectCallScope<'_>>,
) -> Result<bool, String> {
    let Some(PreparedCall::Core(operation @ (CoreOperationId::Free | CoreOperationId::Invalidate | CoreOperationId::Rebind))) = selected
        else { return Ok(false); };
    let [address @ ScalarExpression::CheckedAddress { place: place @ crate::ScalarPlace::Name { name, .. }, .. }, tail @ ..] = arguments
        else { return Ok(false); };
    let initializer = state.initializer_nodes.and_then(|nodes| nodes.module_address_declaration(address)).is_some();
    let replacement = state.body_call_nodes.is_some_and(|nodes| nodes.is_module_array_replacement_place(place));
    let callable = replacement || (*operation == CoreOperationId::Rebind
        && state.body_call_nodes.and_then(|nodes| nodes.module_address_declaration(place)).is_some());
    if !initializer && !callable {
        return Ok(false);
    }
    let Some((slot, ScalarType::RuntimeArray { .. })) = state.globals.get(name) else { return Ok(false); };
    let Some(count) = state.globals.runtime_extent(*slot) else { return Ok(false); };
    let slot = slot.as_pointer_value();
    if (initializer && !state.storage.get(name).is_some_and(|(current, _)| *current == slot))
        || (callable && state.storage.get(name).is_some())
    {
        return Err("module array effect requires an initialized owning binding".into());
    }
    let pointer_type = context.ptr_type(AddressSpace::default());
    let owned = callable || state.runtime_array_owners.get(name) == Some(&true);
    let (backing, length) = match (operation, tail) {
        (CoreOperationId::Free, []) if replacement => {
            let current = state.builder.build_load(pointer_type, slot, "module_array_owner")
                .map_err(builder_error)?.into_pointer_value();
            let absent = state.builder.build_is_null(current, "module_array_release_absent")
                .map_err(builder_error)?;
            super::emit_checked_place_guard(context, state, absent,
                "module_release_unavailable", "module_release_available")?;
            let release = state.module.get_function(CORE_FREE_SYMBOL)
                .ok_or_else(|| "core free runtime declaration is missing".to_owned())?;
            state.builder.build_call(release, &[current.into()], "module_array_release")
                .map_err(builder_error)?;
            (pointer_type.const_null(), context.i64_type().const_zero())
        }
        (CoreOperationId::Free, []) if owned => {
            state.forget_module_callable_owner(name);
            super::ownership::release_runtime_array_owner(context, state, name)?;
            (pointer_type.const_null(), context.i64_type().const_zero())
        }
        (CoreOperationId::Invalidate, []) if owned => {
            state.forget_module_callable_owner(name);
            state.runtime_array_owners.insert(name.clone(), false);
            (pointer_type.const_null(), context.i64_type().const_zero())
        }
        (CoreOperationId::Rebind, [raw, length]) => {
            if owned && !replacement {
                let same_backing = matches!(raw, ScalarExpression::Call { arguments, .. }
                    if matches!(arguments.as_slice(),
                        [ScalarExpression::RawAddress { place: crate::ScalarPlace::Name { name: original, .. }, .. }]
                            if original == name))
                    && matches!(state.prepared_call(raw)?, Some(PreparedCall::Core(CoreOperationId::PointerCast)));
                if !same_backing {
                    return Err("module array rebind may not replace an owner before releasing its backing".into());
                }
            }
            let raw = take_basic(match project {
                Some(scope) => emit_project_expression(context, state, raw, scope.module, scope.modules)?,
                None => emit_expression(context, state, raw)?,
            })?.into_int_value();
            let length = take_basic(match project {
                Some(scope) => emit_project_typed_expression(context, state, length, &ScalarType::U64, scope.module, scope.modules)?,
                None => emit_typed_expression(context, state, length, &ScalarType::U64)?,
            })?.into_int_value();
            let pointer = state.builder.build_int_to_ptr(raw, pointer_type, "module_array_rebound")
                .map_err(builder_error)?;
            let absent = state.builder.build_is_null(pointer, "module_array_rebind_absent")
                .map_err(builder_error)?;
            if replacement {
                let current = state.builder.build_load(pointer_type, slot, "module_array_before_install")
                    .map_err(builder_error)?.into_pointer_value();
                let occupied = state.builder.build_is_not_null(current, "module_array_install_occupied")
                    .map_err(builder_error)?;
                super::emit_checked_place_guard(context, state, occupied,
                    "module_install_occupied", "module_install_available")?;
            }
            if callable {
                super::emit_checked_place_guard(context, state, absent,
                    "module_rebind_unavailable", "module_rebind_available")?;
            }
            let length = state.builder.build_select(absent, context.i64_type().const_zero(), length,
                "module_array_rebound_extent").map_err(builder_error)?.into_int_value();
            if initializer {
                state.runtime_array_owners.insert(name.clone(), true);
            }
            (pointer, length)
        }
        _ => return Err("module array release and rebind lost their prepared ownership order".into()),
    };
    state.builder.build_store(count.as_pointer_value(), length).map_err(builder_error)?;
    state.builder.build_store(slot, backing).map_err(builder_error)?;
    Ok(true)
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
    if operation == CoreOperationId::Free {
        if let Some(incoming) = state.checked_retirement.as_ref().and_then(|frame| {
            frame.release_sites.get(&(span.start, span.end)).and_then(|formal| frame.incoming.get(formal))
        }).copied() {
            match arguments {
                [ScalarExpression::Name { .. }] => (),
                [expression @ ScalarExpression::CheckedAddress { .. }] => {
                    let address = match project {
                        Some(scope) => emit_project_expression(context, state, expression, scope.module, scope.modules)?,
                        None => emit_expression(context, state, expression)?,
                    };
                    if !matches!(address, EmitValue::Basic(BasicValueEnum::IntValue(_))) {
                        return Err("checked projection lost its address at the formal release site".into());
                    }
                }
                _ => return Err("prepared checked-release operation changed its formal occurrence".into()),
            }
            super::checked_retirement::retire_incoming_owner(context, state, incoming)?;
            return Ok(EmitValue::Unit);
        }
    }
    if operation == CoreOperationId::Free && super::aggregate_transfer::retire_nominal_formal(
        context, state, span, arguments, &candidates)?
    {
        return Ok(EmitValue::Unit);
    }
    if operation == CoreOperationId::Free
        && ownership::release_guarded_owner_at(context, state, span, arguments, &candidates)?
    {
        return Ok(EmitValue::Unit);
    }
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
        let bindings: BTreeSet<_> = candidates.iter().map(|candidate| &candidate.place.binding).collect();
        if bindings.len() > 1 && state.checked_retirement.as_ref().is_some_and(|frame|
            frame.local_release_sites.contains(&(span.start, span.end)))
        {
            let owners: BTreeSet<_> = bindings.iter().map(|binding| {
                let span = binding.declaration_span;
                (span.start, span.end)
            }).collect();
            if owners.len() == bindings.len() {
                let actual = EmitValue::Basic(address.into());
                if let Some(receipt) = super::checked_retirement::selected_owner_argument(state, &actual, &owners) {
                    let owner = super::checked_retirement::open_owner_sidecar(context, state.builder, receipt.into())?;
                    super::checked_retirement::retire_incoming_owner(context, state, owner)?;
                    return Ok(EmitValue::Unit);
                }
            }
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
                owner_receipt::retire_returned_storage(context, state, address, &aggregate, release)?;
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
                    if state.globals.is_nominal_indirect(&anchor) || state.project_names.is_some_and(|names|
                        names.scopes.iter().any(|scope| scope.globals.is_nominal_indirect(&anchor)))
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
        declare_core_runtime(context, state.module);
        let deallocator = state
            .module
            .get_function(CORE_FREE_SYMBOL)
            .ok_or_else(|| "core free runtime declaration is missing".to_owned())?;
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
    let pointer = super::ownership::emit_standard_allocation_call(state, size, alignment)?;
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
        emit_authored_std_guard(state, CHECKED_NON_NULL, &[address.into()], &[address.get_type().into()])?;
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

pub(super) fn emit_terminal_system_panic<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
) -> Result<(), String> {
    emit_core_system_panic(context, state, &[])?;
    state.builder.build_unreachable().map_err(builder_error)?;
    Ok(())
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
    state.call_owner_flags.clear();
    state.call_release_receipts.clear();
    // A private value result never owns dynamically allocated storage in the caller.
    state.call_owner_flags.insert(0, context.bool_type().const_zero());
    Ok(EmitValue::Basic(pointer))
}

fn emit_call_values<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>,
    name: &str, values: Vec<EmitValue<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    emit_call_values_with_context(context, state, name, values, None)
}

fn emit_call_values_with_context<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    name: &str,
    values: Vec<EmitValue<'ctx>>,
    contextual_pointer: Option<PointerValue<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    emit_call_values_with_sidecars(context, state, name, values, None, contextual_pointer)
}

fn emit_call_values_with_extent<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    name: &str,
    values: Vec<EmitValue<'ctx>>,
    extent: Option<PointerValue<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    emit_call_values_with_sidecars(context, state, name, values, extent, None)
}

fn emit_call_values_with_sidecars<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    name: &str,
    values: Vec<EmitValue<'ctx>>,
    extent: Option<PointerValue<'ctx>>,
    contextual_pointer: Option<PointerValue<'ctx>>,
) -> Result<EmitValue<'ctx>, String> {
    let function = *state
        .functions
        .get(name)
        .ok_or_else(|| format!("unknown LLVM callable {name}"))?;
    if function.get_linkage() == Linkage::Internal && contextual_pointer.is_none() {
        return Err(format!(
            "internal callable {name} requires its bound transfer"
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
    let ordinary_extent = state.globals.returned_extent(name).is_some();
    if ordinary_extent {
        let destination = extent.unwrap_or_else(|| context.ptr_type(AddressSpace::default()).const_null());
        arguments.push(destination.into());
    } else if extent.is_some() {
        return Err("unexpected module array extent destination".into());
    }
    let owner_outputs = if let Some(pointer) = contextual_pointer {
        if ordinary_extent || function.get_linkage() != Linkage::Internal || function.count_params() as usize != parameters.len() + 1
            || state.dynamic_owner_outputs.get(name).is_some_and(|outputs| !outputs.is_empty())
            || !matches!(function.get_nth_param(parameters.len() as u32), Some(BasicValueEnum::PointerValue(_)))
            || arguments.len() != parameters.len()
        {
            return Err("contextual pointer does not match a scalar ABI".into());
        }
        arguments.push(pointer.into());
        &BTreeSet::new()
    } else if function.count_params() as usize > parameters.len() + usize::from(ordinary_extent) {
        state
            .dynamic_owner_outputs
            .get(name)
            .map(|proven| &proven.dynamic)
            .ok_or_else(|| format!("missing owner signature for {name}"))?
    } else {
        &BTreeSet::new()
    };
    if function.count_params() as usize != arguments.len() + owner_outputs.len() {
        return Err("call sidecar count does not match prepared arguments".into());
    }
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
) -> Result<BTreeMap<usize, PointerValue<'ctx>>, String> {
    let mut owner_slots = BTreeMap::new();
    for output in owner_outputs {
        let slot = owner_receipt::OwnerReceipt::allocate_slot(
            context, state, &format!("checked_return_owner_{output}"),
        )?;
        arguments.push(slot.into());
        owner_slots.insert(*output, slot);
    }
    Ok(owner_slots)
}

pub(super) fn publish_checked_return_sidecars<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    owner_slots: BTreeMap<usize, PointerValue<'ctx>>,
) -> Result<(), String> {
    state.call_owner_flags.clear();
    state.call_release_receipts.clear();
    for (output, slot) in owner_slots {
        let receipt = owner_receipt::OwnerReceipt::read(context, state.builder, slot)?;
        state.call_owner_flags.insert(output, receipt.owned);
        state.call_release_receipts.insert(output, receipt.release);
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

pub(super) fn emit_fallible_numeric_to<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
    expression: &ScalarExpression, payload: &ScalarType, path: ExpressionPath<'_>,
    failure: inkwell::basic_block::BasicBlock<'ctx>,
) -> Result<(BasicValueEnum<'ctx>, Vec<inkwell::basic_block::BasicBlock<'ctx>>), String> {
    use inkwell::basic_block::BasicBlock;
    enum Step<'ctx, 'ast> {
        Emit(&'ast ScalarExpression, &'ast ScalarType),
        Binary(&'ast BinaryOperator, &'ast ScalarType),
        Unary(&'ast crate::scalar::UnaryOperator),
        Call(&'ast ScalarExpression, usize),
        BeginShort { rhs: &'ast ScalarExpression, is_and: bool },
        EndShort { skipped: BasicBlock<'ctx>, join: BasicBlock<'ctx>, is_and: bool },
        BeginIf { left: &'ast ScalarExpression, right: &'ast ScalarExpression, ty: &'ast ScalarType },
        BeginElse { value: &'ast ScalarExpression, ty: &'ast ScalarType, block: BasicBlock<'ctx>, join: BasicBlock<'ctx> },
        EndElse { then_value: BasicValueEnum<'ctx>, then_end: BasicBlock<'ctx>, join: BasicBlock<'ctx> },
    }
    let function = state.builder.get_insert_block().and_then(|block| block.get_parent())
        .ok_or("missing fallible expression function")?;
    let mut absent = Vec::new();
    let take_present = |state: &mut EmitState<'ctx, '_>, tagged: inkwell::values::StructValue<'ctx>,
        ty: &ScalarType, absent: &mut Vec<BasicBlock<'ctx>>| -> Result<EmitValue<'ctx>, String> {
        let pair = aggregate_transfer::fallible_allocation_result_type(context, ty)?;
        if tagged.get_type() != pair { return Err("invalid sealed fallible numeric payload".into()); }
        let test = state.builder.get_insert_block().ok_or("missing fallible operand test block")?;
        let present = context.append_basic_block(function, "fallible.binary_present");
        let succeeded = state.builder.build_extract_value(tagged, 0, "fallible.operand_succeeded")
            .map_err(builder_error)?.into_int_value();
        state.builder.build_conditional_branch(succeeded, present, failure).map_err(builder_error)?;
        absent.push(test);
        state.builder.position_at_end(present);
        let value = state.builder.build_extract_value(tagged, 1, "fallible.operand_payload")
            .map_err(builder_error)?;
        Ok(EmitValue::Basic(value))
    };
    let mut values = Vec::new();
    let mut stack = vec![Step::Emit(expression, payload)];
    while let Some(step) = stack.pop() {
        let (node, ty) = match step {
            Step::Emit(node, ty) => (node, ty),
            Step::Binary(operator, ty) => {
                let right = values.pop().ok_or("missing fallible binary right operand")?;
                let left = values.pop().ok_or("missing fallible binary left operand")?;
                values.push(emit_binary_values(state, operator, left, right, *ty == ScalarType::U64)?);
                continue;
            }
            Step::Unary(operator) => {
                let value = take_basic(values.pop().ok_or("missing fallible unary operand")?)?;
                values.push(emit_unary_value(state, operator, value)?);
                continue;
            }
            Step::Call(call, arity) => {
                let keep = values.len().checked_sub(arity).ok_or("missing sealed staged call arguments")?;
                let arguments = values.split_off(keep);
                let Some(PreparedCall::Symbol(target)) = state.prepared_call(call)? else {
                    return Err("missing sealed direct staged call target".into());
                };
                if !arguments.iter().all(|argument|
                    matches!(argument, EmitValue::Basic(BasicValueEnum::IntValue(value))
                        if value.get_type() == context.i64_type()))
                { return Err("invalid sealed staged call arguments".into()); }
                let value = if aggregate_transfer::fallible_allocation_call_at(state, call) {
                    let tagged = emit_sealed_allocation_call_values(context, state, &target, &arguments)?;
                    take_present(state, tagged, &ScalarType::U64, &mut absent)?
                } else {
                    let callee = state.functions.get(target.as_ref()).ok_or("missing exact ordinary staged call")?;
                    let types = vec![context.i64_type().into(); arity];
                    if callee.get_type() != context.i64_type().fn_type(&types, false) {
                        return Err("invalid sealed ordinary staged call ABI".into());
                    }
                    emit_call_values(context, state, &target, arguments)?
                };
                values.push(value);
                continue;
            }
            Step::BeginShort { rhs, is_and } => {
                let condition = take_basic(values.pop().ok_or("missing short-circuit left operand")?)?.into_int_value();
                let skipped = state.builder.get_insert_block().ok_or("missing short-circuit left block")?;
                let rhs_block = context.append_basic_block(function, "short_circuit.rhs");
                let join = context.append_basic_block(function, "short_circuit.merge");
                let (yes, no) = if is_and { (rhs_block, join) } else { (join, rhs_block) };
                state.builder.build_conditional_branch(condition, yes, no).map_err(builder_error)?;
                state.builder.position_at_end(rhs_block);
                stack.push(Step::EndShort { skipped, join, is_and });
                stack.push(Step::Emit(rhs, &ScalarType::Bool));
                continue;
            }
            Step::EndShort { skipped, join, is_and } => {
                let rhs = take_basic(values.pop().ok_or("missing short-circuit right operand")?)?.into_int_value();
                let rhs_end = state.builder.get_insert_block().ok_or("missing short-circuit right block")?;
                state.builder.build_unconditional_branch(join).map_err(builder_error)?;
                state.builder.position_at_end(join);
                let phi = state.builder.build_phi(context.bool_type(), "short_circuit.value").map_err(builder_error)?;
                let skip_value = context.bool_type().const_int(u64::from(!is_and), false);
                phi.add_incoming(&[(&skip_value, skipped), (&rhs, rhs_end)]);
                values.push(EmitValue::Basic(phi.as_basic_value()));
                continue;
            }
            Step::BeginIf { left, right, ty } => {
                let condition = take_basic(values.pop().ok_or("missing fallible if predicate")?)?.into_int_value();
                let then_block = context.append_basic_block(function, "if.then");
                let else_block = context.append_basic_block(function, "if.else");
                let join = context.append_basic_block(function, "if.merge");
                state.builder.build_conditional_branch(condition, then_block, else_block).map_err(builder_error)?;
                state.builder.position_at_end(then_block);
                stack.push(Step::BeginElse { value: right, ty, block: else_block, join });
                stack.push(Step::Emit(left, ty));
                continue;
            }
            Step::BeginElse { value, ty, block, join } => {
                let then_value = take_basic(values.pop().ok_or("missing fallible then value")?)?;
                let then_end = state.builder.get_insert_block().ok_or("missing fallible then block")?;
                state.builder.build_unconditional_branch(join).map_err(builder_error)?;
                state.builder.position_at_end(block);
                stack.push(Step::EndElse { then_value, then_end, join });
                stack.push(Step::Emit(value, ty));
                continue;
            }
            Step::EndElse { then_value, then_end, join } => {
                let else_value = take_basic(values.pop().ok_or("missing fallible else value")?)?;
                let else_end = state.builder.get_insert_block().ok_or("missing fallible else block")?;
                state.builder.build_unconditional_branch(join).map_err(builder_error)?;
                state.builder.position_at_end(join);
                if then_value.get_type() != else_value.get_type() {
                    return Err("sealed fallible conditional has divergent payload types".into());
                }
                let phi = state.builder.build_phi(then_value.get_type(), "fallible.selected_payload")
                    .map_err(builder_error)?;
                phi.add_incoming(&[(&then_value, then_end), (&else_value, else_end)]);
                values.push(EmitValue::Basic(phi.as_basic_value()));
                continue;
            }
        };
        match node {
            ScalarExpression::Unary { operator, operand, .. }
                if crate::scalar::fallible_total_unary_bound(ty, operator).is_some() =>
            {
                stack.push(Step::Unary(operator));
                stack.push(Step::Emit(operand, ty));
            }
            ScalarExpression::Binary { operator: operator @ (BinaryOperator::And | BinaryOperator::Or), left, right, .. } => {
                stack.push(Step::BeginShort { rhs: right, is_and: *operator == BinaryOperator::And });
                stack.push(Step::Emit(left, &ScalarType::Bool));
            }
            ScalarExpression::Binary { operator, left, right, .. } => {
                stack.push(Step::Binary(operator, ty));
                stack.push(Step::Emit(right, ty));
                stack.push(Step::Emit(left, ty));
            }
            ScalarExpression::If { condition, then_branch, else_branch, .. } => {
                let [ScalarBlockItem::Expression(then_value)] = then_branch.items.as_slice()
                    else { return Err("missing sealed fallible then expression".into()); };
                let [ScalarBlockItem::Expression(else_value)] = else_branch.items.as_slice()
                    else { return Err("missing sealed fallible else expression".into()); };
                stack.push(Step::BeginIf { left: then_value, right: else_value, ty });
                stack.push(Step::Emit(condition, &ScalarType::Bool));
            }
            ScalarExpression::Call { arguments, .. } if state.body_call_nodes.is_some_and(|nodes|
                nodes.prepared_call_has_callful_arguments(node)) => {
                    if *ty != ScalarType::U64 { return Err("invalid sealed staged call result type".into()); }
                    stack.push(Step::Call(node, arguments.len()));
                    for argument in arguments.iter().rev() { stack.push(Step::Emit(argument, &ScalarType::U64)); }
                }
            ScalarExpression::Call { .. } if aggregate_transfer::fallible_allocation_call_at(state, node) => {
                let BasicValueEnum::StructValue(result) = take_basic(path.emit(context, state, node)?)? else {
                    return Err("missing sealed fallible operand result".into());
                };
                values.push(take_present(state, result, ty, &mut absent)?);
            }
            ScalarExpression::Integer { .. } | ScalarExpression::Boolean { .. } | ScalarExpression::Name { .. } | ScalarExpression::Call { .. } =>
                values.push(emit_contextual_numeric(context, state, node, ty, path)?),
            _ => return Err("invalid sealed fallible expression node".into()),
        }
    }
    if values.len() != 1 || absent.is_empty() { return Err("invalid sealed fallible expression result".into()); }
    Ok((take_basic(values.pop().expect("one sealed fallible expression output"))?, absent))
}

fn emit_fallible_numeric<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
    expression: &ScalarExpression, payload: &ScalarType, path: ExpressionPath<'_>, ordinary: bool,
) -> Result<EmitValue<'ctx>, String> {
    let function = state.builder.get_insert_block().and_then(|block| block.get_parent())
        .ok_or("missing fallible expression function")?;
    let merge = context.append_basic_block(function,
        if ordinary { "ordinary.allocation_absent" } else { "fallible.binary_merge" });
    let (value, absent) = emit_fallible_numeric_to(context, state, expression, payload, path, merge)?;
    if ordinary {
        let success = state.builder.get_insert_block().ok_or("missing ordinary expression success block")?;
        state.builder.position_at_end(merge);
        emit_terminal_system_panic(context, state)?;
        state.builder.position_at_end(success);
        return Ok(EmitValue::Basic(value));
    }
    let computed = aggregate_transfer::present_fallible_allocation_result(context, state, value, payload)?;
    let computed_end = state.builder.get_insert_block().ok_or("missing fallible expression present block")?;
    state.builder.build_unconditional_branch(merge).map_err(builder_error)?;
    state.builder.position_at_end(merge);
    let phi = state.builder.build_phi(computed.get_type(), "fallible.binary_result").map_err(builder_error)?;
    let zero = computed.get_type().const_zero();
    for test in absent { phi.add_incoming(&[(&zero, test)]); }
    phi.add_incoming(&[(&computed, computed_end)]);
    Ok(EmitValue::Basic(phi.as_basic_value()))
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
    let ordinary = aggregate_transfer::ordinary_fallible_allocation_expression_at(state, expression);
    if ordinary || aggregate_transfer::fallible_allocation_expression_at(state, expression) {
        return emit_fallible_numeric(context, state, expression, expected, path, ordinary);
    }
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
                || integer && matches!(operator, BinaryOperator::IntegerMode(IntegerArithmeticKind::Add, IntegerArithmeticMode::Wrapping) | BinaryOperator::BitAnd | BinaryOperator::BitOr
                    | BinaryOperator::BitXor | BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight) =>
        {
            let left = emit_contextual_numeric(context, state, left, expected, path)?;
            let right = emit_contextual_numeric(context, state, right, expected, path)?;
            let unsigned = matches!(expected, ScalarType::U8 | ScalarType::U16 | ScalarType::U32
                | ScalarType::U64 | ScalarType::U128);
            emit_binary_values(state, operator, left, right, unsigned)
        }
        ScalarExpression::If { condition, then_branch, else_branch, .. } => {
            let condition = take_basic(path.emit(context, state, condition)?)?.into_int_value();
            emit_if_value(context, state, condition, then_branch, else_branch, expression, |state, block| {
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
    let left = path.emit(context, state, left)?;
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
    Ok(EmitValue::Basic(emit_integer_binary(state.builder, operator, left, right, unsigned)?.into()))
}

pub(super) fn emit_integer_binary<'ctx>(
    builder: &Builder<'ctx>, operator: &BinaryOperator,
    left: inkwell::values::IntValue<'ctx>, right: inkwell::values::IntValue<'ctx>, unsigned: bool,
) -> Result<inkwell::values::IntValue<'ctx>, String> {
    let value = match operator {
        // LLVM integer add without no-wrap flags is arithmetic modulo
        // the bit width. Leave the ordinary addition lowering unchanged.
        BinaryOperator::Add | BinaryOperator::IntegerMode(IntegerArithmeticKind::Add, IntegerArithmeticMode::Wrapping) => builder
            .build_int_add(left, right, "add")
            .map_err(builder_error)?,
        BinaryOperator::Subtract => builder
            .build_int_sub(left, right, "sub")
            .map_err(builder_error)?,
        BinaryOperator::Multiply => builder
            .build_int_mul(left, right, "mul")
            .map_err(builder_error)?,
        BinaryOperator::Divide => if unsigned {
            builder.build_int_unsigned_div(left, right, "div")
        } else {
            builder.build_int_signed_div(left, right, "div")
        }
        .map_err(builder_error)?,
        BinaryOperator::IntegerMode(..) => {
            return Err("integer arithmetic mode was not lowered through std".into());
        }
        BinaryOperator::Remainder => if unsigned {
            builder.build_int_unsigned_rem(left, right, "rem")
        } else {
            builder.build_int_signed_rem(left, right, "rem")
        }
        .map_err(builder_error)?,
        BinaryOperator::And | BinaryOperator::Or => {
            return Err("short-circuit operators require expression lowering".to_owned())
        }
        BinaryOperator::Equal => builder
            .build_int_compare(IntPredicate::EQ, left, right, "eq")
            .map_err(builder_error)?,
        BinaryOperator::NotEqual => builder
            .build_int_compare(IntPredicate::NE, left, right, "ne")
            .map_err(builder_error)?,
        BinaryOperator::Less => builder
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
            .map_err(builder_error)?,
        BinaryOperator::LessEqual => builder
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
            .map_err(builder_error)?,
        BinaryOperator::Greater => builder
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
            .map_err(builder_error)?,
        BinaryOperator::GreaterEqual => builder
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
            .map_err(builder_error)?,
        BinaryOperator::BitAnd => builder
            .build_and(left, right, "and")
            .map_err(builder_error)?,
        BinaryOperator::BitOr => builder
            .build_or(left, right, "or")
            .map_err(builder_error)?,
        BinaryOperator::BitXor => builder
            .build_xor(left, right, "xor")
            .map_err(builder_error)?,
        BinaryOperator::ShiftLeft => builder
            .build_left_shift(left, right, "shl")
            .map_err(builder_error)?,
        BinaryOperator::ShiftRight => builder
            .build_right_shift(left, right, !unsigned, "shr")
            .map_err(builder_error)?,
    };
    Ok(value)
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

fn emit_ordered_branch<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    path: ExpressionPath<'_>,
    emit_arm: impl Fn(&mut EmitState<'ctx, 'module>, &ScalarBlock) -> Result<EmitValue<'ctx>, String>,
) -> Result<EmitValue<'ctx>, String> {
    if let ScalarExpression::If { condition, then_branch, else_branch, .. } = expression {
        let condition = take_basic(path.emit(context, state, condition)?)?.into_int_value();
        return emit_if_value(context, state, condition, then_branch, else_branch, expression, emit_arm);
    }
    let ScalarExpression::Match { scrutinee, arms, scrutinee_type, .. } = expression else {
        unreachable!("expected an ordered match expression");
    };
    let value = path.emit(context, state, scrutinee)?;
    let ty = scrutinee_type.as_deref().ok_or("match scrutinee type was not resolved")?;
    emit_match_value(context, state, value, ty, arms, emit_arm)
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
    let value = path.emit(context, state, scrutinee)?;
    let ty = scrutinee_type.as_deref().ok_or("match scrutinee type was not resolved")?;
    let emission = if integer_width(expected).is_some() || matches!(expected, ScalarType::F32 | ScalarType::F64) {
        BlockEmission::ContextualNumeric(expected)
    } else {
        BlockEmission::ContextualAggregate(expected)
    };
    emit_match_value(context, state, value, ty, arms, |state, block| {
        path.emit_block(context, state, block, emission)
    })
}

fn emit_match_value<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    value: EmitValue<'ctx>,
    ty: &ScalarType,
    arms: &[crate::scalar::ScalarMatchArm],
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
        emit_authored_std_guard(state, CHECKED_NON_NULL, &[address.into()], &[address.get_type().into()])?;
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
    let cases = arms.iter().map(|arm| {
        let tag = arm.tag.ok_or("match arm has no checked variant")?;
        let label = context.i32_type().const_int(u64::from(tag), false);
        Ok((label, context.append_basic_block(function, "match.arm")))
    }).collect::<Result<Vec<_>, String>>()?;
    state.builder.build_switch(tag, invalid, &cases).map_err(builder_error)?;
    state.builder.position_at_end(invalid);
    state.builder.build_unreachable().map_err(builder_error)?;

    let owners = state.return_owner_flags.clone();
    let mut values = Vec::with_capacity(arms.len());
    for (arm, (_, basic_block)) in arms.iter().zip(cases) {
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
    expression: &ScalarExpression,
    condition: &ScalarExpression,
    then_branch: &ScalarBlock,
    else_branch: &ScalarBlock,
) -> Result<EmitValue<'ctx>, String> {
    let condition = take_basic(emit_expression(context, state, condition)?)?.into_int_value();
    emit_if_value_with_route(
        context,
        state,
        condition,
        then_branch,
        else_branch,
        expression,
        true,
        |state, block| emit_block(context, state, block),
    )
}
fn emit_project_if<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    condition: EmitValue<'ctx>,
    then_branch: &ScalarBlock,
    else_branch: &ScalarBlock,
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    let condition = take_basic(condition)?.into_int_value();
    emit_if_value_with_route(
        context,
        state,
        condition,
        then_branch,
        else_branch,
        expression,
        true,
        |state, block| emit_project_block(context, state, block, module, modules),
    )
}

fn emit_unit_if<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    condition: &ScalarExpression,
    then_branch: &ScalarBlock,
) -> Result<EmitValue<'ctx>, String> {
    let condition = take_basic(emit_expression(context, state, condition)?)?.into_int_value();
    let bypass = state
        .builder
        .get_insert_block()
        .ok_or_else(|| "missing insertion block".to_owned())?;
    let function = bypass.get_parent()
        .ok_or_else(|| "missing function".to_owned())?;
    let then_block = context.append_basic_block(function, "if.then");
    let merge = context.append_basic_block(function, "if.merge");
    state
        .builder
        .build_conditional_branch(condition, then_block, merge)
        .map_err(builder_error)?;
    state.builder.position_at_end(then_block);
    let enrolled = aggregate_transfer::begin_literal_array_unit(
        state, expression, then_branch, None, crate::scalar::ArrayWriterSide::Then,
    )?;
    let bypass_module_owners = module_owners_at_join(state);
    let bypass_unit_targets = module_callable_targets_at_join(state);
    emit_block(context, state, then_branch)?;
    join_module_callable_targets(state, bypass_unit_targets);
    join_module_array_owners(state, bypass_module_owners);
    let then_end = state.builder.get_insert_block().ok_or_else(|| "missing if arm terminal".to_owned())?;
    state
        .builder
        .build_unconditional_branch(merge)
        .map_err(builder_error)?;
    state.builder.position_at_end(merge);
    aggregate_transfer::finish_conditional_receipts(context, state, expression, then_end, bypass)?;
    aggregate_transfer::finish_literal_array_unit(state, enrolled)?;
    Ok(EmitValue::Unit)
}

fn emit_project_unit_if<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    condition: EmitValue<'ctx>,
    then_branch: &ScalarBlock,
    module: &ScalarModule,
    modules: &[&ScalarModule],
) -> Result<EmitValue<'ctx>, String> {
    let condition = take_basic(condition)?.into_int_value();
    // The complete Unit arm is one discarded index observation. For an
    // exactly false condition no allocation, call, selector or bounds
    // check executes, including when its formal has no runtime descriptor.
    // Leave prepared ownership cohorts on their ordinary receipt path.
    let only_unreachable_index = condition.get_zero_extended_constant() == Some(0)
        && state.projected_owner.is_none()
        && then_branch.final_output_values.is_empty()
        && matches!(then_branch.items.as_slice(),
            [crate::ScalarBlockItem::Expression(ScalarExpression::IndexedRead { place, .. })]
                if matches!(place, crate::ScalarPlace::Index { base, .. }
                    if matches!(base.as_ref(), crate::ScalarPlace::Name { .. })))
        && state.aggregate.as_ref().is_none_or(|aggregate| {
            let plan = aggregate.plan();
            plan.ordinary_indexed.is_none() && plan.terminal_indexed.is_none()
                && plan.conditional_guard_count == 0
                && plan.literal_array.is_none()
                && plan.private_runtime_reads.is_empty()
        });
    if only_unreachable_index { return Ok(EmitValue::Unit); }
    let bypass = state
        .builder
        .get_insert_block()
        .ok_or_else(|| "missing insertion block".to_owned())?;
    let function = bypass.get_parent()
        .ok_or_else(|| "missing function".to_owned())?;
    let then_block = context.append_basic_block(function, "if.then");
    let merge = context.append_basic_block(function, "if.merge");
    state
        .builder
        .build_conditional_branch(condition, then_block, merge)
        .map_err(builder_error)?;
    let incoming_projected = super::projected_owner::branch_owners(state);
    state.builder.position_at_end(then_block);
    let enrolled = aggregate_transfer::begin_literal_array_unit(
        state, expression, then_branch, None, crate::scalar::ArrayWriterSide::Then,
    )?;
    let bypass_module_owners = module_owners_at_join(state);
    let bypass_unit_targets = module_callable_targets_at_join(state);
    emit_project_block(context, state, then_branch, module, modules)?;
    join_module_callable_targets(state, bypass_unit_targets);
    join_module_array_owners(state, bypass_module_owners);
    let then_end = state.builder.get_insert_block().ok_or_else(|| "missing if arm terminal".to_owned())?;
    state
        .builder
        .build_unconditional_branch(merge)
        .map_err(builder_error)?;
    super::projected_owner::join_arms(state, expression, incoming_projected)?;
    state.builder.position_at_end(merge);
    aggregate_transfer::finish_conditional_receipts(context, state, expression, then_end, bypass)?;
    aggregate_transfer::finish_literal_array_unit(state, enrolled)?;
    Ok(EmitValue::Unit)
}

pub(super) fn emit_if_value<'ctx, 'module, F>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    condition: inkwell::values::IntValue<'ctx>,
    then_branch: &ScalarBlock,
    else_branch: &ScalarBlock,
    expression: &ScalarExpression,
    emit: F,
) -> Result<EmitValue<'ctx>, String>
where
    F: Fn(&mut EmitState<'ctx, 'module>, &ScalarBlock) -> Result<EmitValue<'ctx>, String>,
{
    emit_if_value_with_route(context, state, condition, then_branch, else_branch, expression, false, emit)
}

fn module_owners_at_join<'module>(state: &EmitState<'_, 'module>) -> Vec<(&'module str, bool)> {
    if state.initializer_nodes.is_none() || state.globals.1.is_empty() {
        return Vec::new();
    }
    state.globals.0.iter().filter_map(|(&name, (slot, _))| {
        state.globals.runtime_extent(*slot)?;
        Some((name, *state.runtime_array_owners.get(name)?))
    }).collect()
}

fn join_module_array_owners(state: &mut EmitState<'_, '_>, other: Vec<(&str, bool)>) {
    for (name, owned) in other {
        if let Some(current) = state.runtime_array_owners.get_mut(name) {
            *current &= owned;
        }
    }
}

fn module_callable_targets_at_join(state: &EmitState<'_, '_>) -> ModuleCallableSelections {
    let mut selected = state.module_callable_selections.clone();
    let Some(nodes) = state.initializer_nodes else { return selected; };
    let available: BTreeSet<_> = module_owners_at_join(state).into_iter()
        .filter_map(|(name, owned)| (owned && state.module_replacement_owner_available(name))
            .then(|| name.to_owned())).collect();
    for (alias, targets) in &mut selected {
        if &alias.source != nodes.source() { continue; }
        for owners in targets.values_mut() {
            owners.extend(available.iter().cloned());
        }
    }
    selected
}

fn join_module_callable_targets(state: &mut EmitState<'_, '_>, other: ModuleCallableSelections) {
    let mut current = module_callable_targets_at_join(state);
    current.retain(|alias, targets| {
        let Some(others) = other.get(alias) else { return false; };
        for (target, available) in others {
            targets.entry(target.clone()).and_modify(|current|
                current.retain(|owner| available.contains(owner)))
                .or_insert_with(|| available.clone());
        }
        true
    });
    state.module_callable_selections = current;
}

fn emit_if_value_with_route<'ctx, 'module, F>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    condition: inkwell::values::IntValue<'ctx>,
    then_branch: &ScalarBlock,
    else_branch: &ScalarBlock,
    expression: &ScalarExpression,
    literal_array_route: bool,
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
    let then_writer = literal_array_route && aggregate_transfer::begin_literal_array_unit(
        state, expression, then_branch, Some(else_branch), crate::scalar::ArrayWriterSide::Then,
    )?;
    let incoming_owners = state.return_owner_flags.clone();
    state.return_owner_flags = incoming_owners.clone();
    let incoming_projected = super::projected_owner::branch_owners(state);
    let incoming_module_owners = module_owners_at_join(state);
    let incoming_unit_targets = state.module_callable_selections.clone();
    let then_value = emit(state, then_branch)?;
    let then_projected = super::projected_owner::branch_owners(state);
    let then_module_owners = module_owners_at_join(state);
    let then_unit_targets = module_callable_targets_at_join(state);
    let then_owners = state.return_owner_flags.clone();
    state
        .builder
        .build_unconditional_branch(merge)
        .map_err(builder_error)?;
    let then_end = state.builder.get_insert_block().expect("then block");
    state.builder.position_at_end(else_block);
    let else_writer = literal_array_route && aggregate_transfer::begin_literal_array_unit(
        state, expression, then_branch, Some(else_branch), crate::scalar::ArrayWriterSide::Else,
    )?;
    state.return_owner_flags = incoming_owners.clone();
    for (name, owned) in incoming_module_owners {
        state.runtime_array_owners.insert(name.to_owned(), owned);
    }
    state.module_callable_selections = incoming_unit_targets;
    super::projected_owner::enter_other_arm(state, incoming_projected);
    let else_value = emit(state, else_branch)?;
    join_module_callable_targets(state, then_unit_targets);
    join_module_array_owners(state, then_module_owners);
    super::projected_owner::join_arms(state, expression, then_projected)?;
    let else_owners = state.return_owner_flags.clone();
    state
        .builder
        .build_unconditional_branch(merge)
        .map_err(builder_error)?;
    let else_end = state.builder.get_insert_block().expect("else block");
    state.builder.position_at_end(merge);
    aggregate_transfer::finish_conditional_receipts(context, state, expression, then_end, else_end)?;
    let enrolled = then_writer || else_writer;
    if enrolled && !matches!((&then_value, &else_value), (EmitValue::Unit, EmitValue::Unit)) {
        return Err("checked array conditional did not have two Unit arms".into());
    }
    aggregate_transfer::finish_literal_array_unit(state, enrolled)?;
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
            let result = phi.as_basic_value();
            super::checked_retirement::join_selected_release(context, state, result,
                then_value, then_end, else_value, else_end)?;
            Ok(EmitValue::Basic(result))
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
