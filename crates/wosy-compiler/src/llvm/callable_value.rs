use super::*;
use inkwell::values::BasicValue;
use super::ownership::CallableOutputOwner;

// This is the ordinary by-value convention for calls with no ownership
// sidecars or captured environment. Materialization and invocation must
// calculate the same complete LLVM shape from the exact checked signature.
pub(super) fn checked_lanes(outputs: &crate::ScalarOutputSequence) -> BTreeSet<usize> {
    outputs.outputs.iter().enumerate()
        .filter_map(|(index, output)| matches!(output.ty, ScalarType::CheckedReference { .. }).then_some(index))
        .collect()
}

pub(super) fn ordinary_entry_type<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    signature: &ScalarType,
) -> Result<(FunctionType<'ctx>, Option<BasicTypeEnum<'ctx>>), String> {
    #[derive(PartialEq)]
    enum InlineNominal {
        Record(crate::ScalarStructId),
        Variant(crate::ScalarEnumId),
    }
    fn fixed_transferable(
        state: &EmitState<'_, '_>,
        ty: &ScalarType,
        path: &mut Vec<InlineNominal>,
    ) -> bool {
        match ty {
            ScalarType::Unit | ScalarType::Bool | ScalarType::Char
            | ScalarType::F32 | ScalarType::F64 => true,
            // The value stored in an aggregate is a descriptor, not a nested
            // invocation. The checked aggregate transfer owns its captures.
            // Invocation of a selected descriptor still checks its own ABI.
            ScalarType::Callable { .. } => true,
            ScalarType::Array { element, .. } => fixed_transferable(state, element, path),
            ScalarType::Enum(id) => {
                let marker = InlineNominal::Variant(id.clone());
                if path.contains(&marker) {
                    return false;
                }
                let Some(layout) = state.layouts.enumeration(id) else {
                    return false;
                };
                path.push(marker);
                let passive = layout.variant_types.iter().flatten()
                    .all(|field| fixed_transferable(state, field, path));
                path.pop();
                passive
            }
            ScalarType::Struct(id) => {
                let marker = InlineNominal::Record(id.clone());
                if path.contains(&marker) {
                    return false;
                }
                let Ok(decl) = structure(state.structs, id.clone()) else {
                    return false;
                };
                path.push(marker);
                let passive = decl.fields.iter().all(|field| fixed_transferable(state, &field.ty, path));
                path.pop();
                passive
            }
            ty => integer_width(ty).is_some(),
        }
    }

    fn ordinary_value(state: &EmitState<'_, '_>, ty: &ScalarType) -> bool {
        match ty {
            // A dynamic array is by value here: its descriptor and ownership
            // are transferred by the same route as a direct authored call.
            ScalarType::RuntimeArray { element, .. } => fixed_transferable(state, element, &mut Vec::new()),
            ScalarType::CheckedReference { .. } => true,
            ScalarType::Callable { parameters, outputs } =>
                parameters.iter().all(|ty| ordinary_value(state, ty))
                    && outputs.outputs.iter().all(|output| ordinary_value(state, &output.ty)),
            _ => fixed_transferable(state, ty, &mut Vec::new()),
        }
    }
    let ScalarType::Callable { parameters, outputs } = signature else {
        return Err("callable value has no authored signature".into());
    };
    if !parameters.iter().all(|ty| ordinary_value(state, ty))
        || !outputs.outputs.iter().all(|output| ordinary_value(state, &output.ty))
    {
        return Err("callable value requires a different ownership convention".into());
    }
    let inline = InlineResultShapes::new(state.structs)
        .result_type(context, signature, state.layouts, state.target_layout)?;
    let bare = authored_function_type(
        context, signature, state.target_layout, state.layouts, inline, checked_lanes(outputs).len(),
    )?;
    Ok((bare, inline))
}

pub(super) fn with_environment<'ctx>(context: &'ctx Context, bare: FunctionType<'ctx>) -> FunctionType<'ctx> {
    let mut args = bare.get_param_types();
    args.push(context.ptr_type(AddressSpace::default()).into());
    match bare.get_return_type() {
        Some(ty) => ty.fn_type(&args, false),
        None => context.void_type().fn_type(&args, false),
    }
}

pub(super) fn capture_free_descriptor<'ctx>(
    context: &'ctx Context,
    entry: FunctionValue<'ctx>,
) -> EmitValue<'ctx> {
    let descriptor = memory::callable_descriptor_type(context).const_named_struct(&[
        entry.as_global_value().as_pointer_value().into(),
        context.ptr_type(AddressSpace::default()).const_null().into(),
    ]);
    EmitValue::Basic(descriptor.into())
}

pub(super) fn captured_descriptor<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    entry: FunctionValue<'ctx>,
    frame: PointerValue<'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    let descriptor = memory::callable_descriptor_type(context).get_undef();
    let with_entry = builder.build_insert_value(
        descriptor, entry.as_global_value().as_pointer_value(), 0, "closure_code",
    ).map_err(builder_error)?;
    let with_frame = builder.build_insert_value(
        with_entry, frame, 1, "closure_frame",
    ).map_err(builder_error)?;
    Ok(EmitValue::Basic(with_frame.into_struct_value().into()))
}

pub(super) fn named<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    symbol: &str,
) -> Result<EmitValue<'ctx>, String> {
    let concrete = *state.functions.get(symbol)
        .ok_or_else(|| format!("missing authenticated LLVM callable {symbol}"))?;
    let signature = state.signatures.get(symbol)
        .ok_or_else(|| format!("missing authored callable signature {symbol}"))?;
    let (bare, inline) = ordinary_entry_type(context, state, signature)?;
    let authorities = state.dynamic_owner_outputs.get(symbol);
    let direct = authored_function_type(
        context, signature, state.target_layout, state.layouts, inline,
        authorities.map_or(0, |entry| entry.dynamic.len()),
    )?;
    let adapter_name = encoded_llvm_name("wosy_callable_entry", [symbol]);
    let entry = owner_adapter(
        context, state.module, &adapter_name, signature, bare, direct, concrete, authorities, false,
    )?;
    Ok(capture_free_descriptor(context, entry))
}

/// Emits the descriptor ABI for an already-authenticated concrete body.
/// A lexical entry forwards the original view pointer; a module-defined
/// entry has no hidden environment parameter on its concrete body.
pub(super) fn owner_adapter<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    adapter_name: &str,
    signature: &ScalarType,
    normalized_bare: FunctionType<'ctx>,
    direct_bare: FunctionType<'ctx>,
    concrete: FunctionValue<'ctx>,
    authorities: Option<&ownership::CallableReturnOwners>,
    carries_environment: bool,
) -> Result<FunctionValue<'ctx>, String> {
    let ScalarType::Callable { parameters, outputs } = signature else {
        return Err("callable adapter requires a complete signature".into());
    };
    let checked = checked_lanes(outputs);
    let dynamic = authorities.map_or_else(BTreeSet::new, |entry| entry.dynamic.clone());
    if !dynamic.is_subset(&checked) {
        return Err(format!("callable {adapter_name} has an unexpected direct owner slot"));
    }
    for output in &checked {
        let proof = authorities.and_then(|entry| entry.checked.get(output))
            .ok_or_else(|| format!("callable {adapter_name} has no ownership proof for output {output}"))?;
        if (*proof == CallableOutputOwner::Dynamic) != dynamic.contains(output) {
            return Err(format!("callable {adapter_name} has a mismatched dynamic owner slot"));
        }
    }
    let direct = if carries_environment {
        with_environment(context, direct_bare)
    } else {
        direct_bare
    };
    if concrete.get_type() != direct {
        return Err(format!("callable {adapter_name} has no compatible direct entry signature"));
    }
    let shape = with_environment(context, normalized_bare);
    let entry = if let Some(entry) = module.get_function(adapter_name) {
        if entry.get_type() != shape {
            return Err("inconsistent callable value entry signature".into());
        }
        entry
    } else {
        let entry = module.add_function(adapter_name, shape, Some(Linkage::Private));
        let builder = context.create_builder();
        let block = context.append_basic_block(entry, "entry");
        builder.position_at_end(block);
        let mut arguments: Vec<BasicMetadataValueEnum<'ctx>> = entry.get_param_iter()
            .take(parameters.len()).map(Into::into).collect();
        let mut static_owners = Vec::new();
        for (position, output) in checked.iter().enumerate() {
            let index = u32::try_from(parameters.len() + position)
                .map_err(|_| "normal owner parameter index is too large")?;
            let slot = entry.get_nth_param(index)
                .ok_or_else(|| "missing normalized ownership slot".to_owned())?.into_pointer_value();
            match authorities.expect("all lanes proven").checked[output] {
                CallableOutputOwner::Dynamic => arguments.push(slot.into()),
                CallableOutputOwner::Owned => static_owners.push((slot, true)),
                CallableOutputOwner::Borrowed => static_owners.push((slot, false)),
            }
        }
        if carries_environment {
            let env = entry.get_last_param()
                .ok_or_else(|| "missing normalized lexical frame parameter".to_owned())?;
            arguments.push(env.into());
        }
        let call = builder.build_call(concrete, &arguments, "").map_err(builder_error)?;
        for (slot, owned) in static_owners {
            builder.build_store(slot, context.bool_type().const_int(u64::from(owned), false))
                .map_err(builder_error)?;
        }
        let returned = call.try_as_basic_value().basic();
        builder.build_return(returned.as_ref().map(|value| value as &dyn BasicValue<'ctx>))
            .map_err(builder_error)?;
        entry
    };
    Ok(entry)
}

/// The descriptor uses the same exact, prepared result layout as the
/// selected producer. A lexical entry already takes its environment;
/// a module entry needs only an adapter that drops that extra argument.
#[cfg(test)]
pub(super) fn projected_descriptor_entry<'ctx>(
    context: &'ctx Context, module: &Module<'ctx>, adapter_name: &str,
    concrete: FunctionValue<'ctx>, bare: FunctionType<'ctx>, authored_arguments: usize,
    lanes: &[(usize, crate::scalar::OwnerResultSlot)], carries_environment: bool,
) -> Result<FunctionValue<'ctx>, String> {
    let descriptor_type = with_environment(context, bare);
    let expected = if carries_environment { descriptor_type } else { bare };
    if concrete.get_type() != expected {
        return Err("projected descriptor provider has a mismatched prepared result ABI".into());
    }
    let mut slots = BTreeMap::new();
    owner_receipt::bind_owner_outputs(concrete, authored_arguments, lanes.iter().copied(), &mut slots)?;
    let mut bound_arguments = Vec::new();
    for slot in slots.values() {
        slot.append_arguments(&mut bound_arguments);
    }
    if authored_arguments.checked_add(bound_arguments.len()) != Some(bare.count_param_types() as usize) {
        return Err("projected descriptor lost a prepared ownership transport argument".into());
    }
    if carries_environment {
        return Ok(concrete);
    }
    // Reservation is per exact prepared provider, not just LLVM type. An
    // identically typed adapter might close over a different producer.
    if module.get_function(adapter_name).is_some() {
        return Err("projected descriptor entry was reserved more than once".into());
    }
    let adapter = module.add_function(adapter_name, descriptor_type, Some(Linkage::Private));
    slots.clear();
    owner_receipt::bind_owner_outputs(adapter, authored_arguments, lanes.iter().copied(), &mut slots)?;
    let mut arguments: Vec<BasicMetadataValueEnum<'ctx>> = adapter.get_param_iter()
        .take(authored_arguments).map(Into::into).collect();
    for receipt in slots.values() {
        receipt.append_arguments(&mut arguments);
    }
    if arguments.len() != concrete.count_params() as usize {
        return Err("projected descriptor lost a prepared ownership transport argument".into());
    }
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(adapter, "entry"));
    let result = builder.build_call(concrete, &arguments, "").map_err(builder_error)?
        .try_as_basic_value().basic();
    builder.build_return(result.as_ref().map(|value| value as &dyn BasicValue<'ctx>)).map_err(builder_error)?;
    Ok(adapter)
}

pub(super) fn invoke<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    location: PointerValue<'ctx>,
    checked_signature: &ScalarType,
    span: wosy_syntax::ByteSpan,
    arguments: &[ScalarExpression],
    project: Option<ProjectCallScope<'_>>,
) -> Result<EmitValue<'ctx>, String> {
    invoke_with_arguments(
        context, state, location, checked_signature, span, arguments.len(),
        |state, parameters| expression::emit_contextual_arguments(
            context, state, arguments, parameters, project,
        ),
    )
}

/// Factory indices are typed instructions bound by the generated array loop;
/// they are not invented ScalarExpressions and have no independent syntax.
pub(super) fn invoke_factory_index<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    location: PointerValue<'ctx>,
    checked_signature: &ScalarType,
    span: wosy_syntax::ByteSpan,
    index: inkwell::values::IntValue<'ctx>,
) -> Result<EmitValue<'ctx>, String> {
    let ScalarType::Callable { parameters, outputs } = checked_signature else {
        return Err("generated array factory has no checked signature".into());
    };
    if parameters.as_slice() != &[ScalarType::U64] || outputs.outputs.len() != 1
        || index.get_type() != context.i64_type()
    {
        return Err("generated array factory must accept one u64 index and produce one value".into());
    }
    invoke_with_arguments(context, state, location, checked_signature, span, 1, |_, _| {
        Ok(expression::ArgumentsWithFrameRoots {
            values: vec![EmitValue::Basic(index.into())],
            roots: Vec::new(),
        })
    })
}

fn invoke_with_arguments<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    location: PointerValue<'ctx>,
    checked_signature: &ScalarType,
    span: wosy_syntax::ByteSpan,
    arguments_count: usize,
    emit_arguments: impl FnOnce(
        &mut EmitState<'ctx, 'module>,
        &[ScalarType],
    ) -> Result<expression::ArgumentsWithFrameRoots<'ctx>, String>,
) -> Result<EmitValue<'ctx>, String> {
    let ScalarType::Callable { parameters, outputs } = checked_signature else {
        return Err("indirect LLVM call lacks its checked signature".into());
    };
    if arguments_count != parameters.len() {
        return Err("indirect LLVM call arity differs from its checked signature".into());
    }
    let (bare, inline) = ordinary_entry_type(context, state, checked_signature)?;
    let sidecars = checked_lanes(outputs);
    for output in &sidecars {
        let key = (span.start, span.end, *output);
        if !state.indirect_checked_returns.contains(&key) || !state.checked_call_owners.contains_key(&key) {
            return Err(format!("indirect checked result {output} has no finalized origin proof"));
        }
    }
    let result = call_selected_descriptor(context, state, location, bare, parameters, emit_arguments,
        |state, values| expression::stage_checked_return_sidecars(context, state, &sidecars, values),
        |state, slots| expression::publish_checked_return_sidecars(context, state, slots),
    )?;
    if let Some(BasicTypeEnum::ArrayType(expected)) = inline {
        let (ValueKind::Basic(BasicValueEnum::ArrayValue(bytes)), [output]) =
            (result, outputs.outputs.as_slice()) else {
            return Err("malformed inline indirect call result".into());
        };
        if bytes.get_type() != expected {
            return Err("incorrect inline indirect result layout".into());
        }
        let place = entry_storage_alloca(context, state, &output.ty, "inline_indirect_result")?;
        state.builder.build_store(place, bytes).map_err(builder_error)?;
        return Ok(EmitValue::Basic(place.into()));
    }
    expression::ordinary_call_result(result, outputs)
}


#[cfg(test)]
pub(super) fn invoke_projected_descriptor<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    location: PointerValue<'ctx>,
    signature: &ScalarType,
    site: crate::SemanticFlowPoint,
    lanes: &[(usize, crate::scalar::OwnerResultSlot)],
    arguments: &[ScalarExpression],
    project: Option<ProjectCallScope<'_>>,
) -> Result<EmitValue<'ctx>, String> {
    let ScalarType::Callable { parameters, outputs } = signature
        else { return Err("projected descriptor lost its checked signature".into()); };
    if parameters.len() != arguments.len() {
        return Err("projected descriptor arity differs from its checked signature".into());
    }
    let (_, inline) = ordinary_entry_type(context, state, signature)?;
    if inline.is_some() {
        return Err("projected descriptor result cannot use a fixed inline scalar ABI".into());
    }
    let bare = authored_function_type_with_owner_slots(context, signature, state.target_layout,
        state.layouts, None, lanes.iter().map(|row| row.1))?;
    let result = call_selected_descriptor(context, state, location, bare, parameters,
        |state, parameters| expression::emit_contextual_arguments(context, state, arguments, parameters, project),
        |state, values| {
            if !state.projected_callers.iter().find(|caller| caller.executed == site)
                .is_some_and(|caller| caller.lanes == lanes && caller.staged.is_empty()) {
                return Err("projected descriptor lost its call or has an unmatched owner".into());
            }
            expression::stage_owner_result_slots(context, state, lanes.iter().copied(), values)
        },
        |state, slots| {
            state.call_owner_receipts.clear();
            state.projected_callers.iter_mut().find(|caller| caller.executed == site)
                .ok_or("projected descriptor lost its exact invocation")?.staged = slots;
            Ok(())
        },
    )?;
    expression::ordinary_call_result(result, outputs)
}

// Capture the descriptor before evaluating arguments. Both authored values
// and hidden transport belong to that selected occurrence, not to a later
// read from the slot. The caller validates the provider's ABI before entry.
fn call_selected_descriptor<'ctx, 'module, Sidecars>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    location: PointerValue<'ctx>,
    bare: FunctionType<'ctx>,
    parameters: &[ScalarType],
    emit_arguments: impl FnOnce(
        &mut EmitState<'ctx, 'module>, &[ScalarType],
    ) -> Result<expression::ArgumentsWithFrameRoots<'ctx>, String>,
    stage: impl FnOnce(
        &mut EmitState<'ctx, 'module>, &mut Vec<BasicMetadataValueEnum<'ctx>>,
    ) -> Result<Sidecars, String>,
    publish: impl FnOnce(&mut EmitState<'ctx, 'module>, Sidecars) -> Result<(), String>,
) -> Result<ValueKind<'ctx>, String> {
    let descriptor = state.builder.build_load(memory::callable_descriptor_type(context), location, "callable")
        .map_err(builder_error)?.into_struct_value();
    let code = state.builder.build_extract_value(descriptor, 0, "callable_code")
        .map_err(builder_error)?.into_pointer_value();
    let env = state.builder.build_extract_value(descriptor, 1, "callable_context")
        .map_err(builder_error)?.into_pointer_value();
    let held = state.capture_lifetimes.as_ref().map(|capture|
        capture.runtime.retain_selected_view(state.builder, env)).transpose()?;
    // Load the selected value before argument evaluation can write the same slot.
    let expression::ArgumentsWithFrameRoots { values, roots } =
        emit_arguments(state, parameters)?;
    let mut values = values.into_iter().map(take_basic).map(|value| value.map(Into::into))
        .collect::<Result<Vec<BasicMetadataValueEnum<'ctx>>, _>>()?;
    let slots = stage(state, &mut values)?;
    values.push(env.into());
    let result = state.builder.build_indirect_call(with_environment(context, bare), code, &values, "")
        .map_err(builder_error)?.try_as_basic_value();
    publish(state, slots)?;
    expression::release_argument_frame_roots(state, roots)?;
    if let Some(held) = held {
        let lifetimes = state.capture_lifetimes.as_ref()
            .ok_or("indirect call lost the ownership context of its selected frame")?;
        lifetimes.runtime.release_selected_view(state.builder, held)?;
    }
    Ok(result)
}
