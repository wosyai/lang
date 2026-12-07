use super::*;
use inkwell::values::BasicValue;

// This is the ordinary by-value convention for calls with no ownership
// sidecars or captured environment. Materialization and invocation must
// calculate the same complete LLVM shape from the exact checked signature.
fn ordinary_entry_type<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    signature: &ScalarType,
) -> Result<(FunctionType<'ctx>, Option<BasicTypeEnum<'ctx>>), String> {
    #[derive(PartialEq)]
    enum InlineNominal {
        Record(crate::ScalarStructId),
        Variant(crate::ScalarEnumId),
    }
    fn fixed_passive(
        state: &EmitState<'_, '_>,
        ty: &ScalarType,
        path: &mut Vec<InlineNominal>,
    ) -> bool {
        match ty {
            ScalarType::Unit | ScalarType::Bool | ScalarType::Char
            | ScalarType::F32 | ScalarType::F64 => true,
            ScalarType::Array { element, .. } => fixed_passive(state, element, path),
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
                    .all(|field| fixed_passive(state, field, path));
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
                let passive = decl.fields.iter().all(|field| fixed_passive(state, &field.ty, path));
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
            ScalarType::RuntimeArray { element, .. } => fixed_passive(state, element, &mut Vec::new()),
            ScalarType::Callable { parameters, outputs } =>
                parameters.iter().all(|ty| ordinary_value(state, ty))
                    && outputs.outputs.iter().all(|output| ordinary_value(state, &output.ty)),
            _ => fixed_passive(state, ty, &mut Vec::new()),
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
        context, signature, state.target_layout, state.layouts, inline, 0,
    )?;
    Ok((bare, inline))
}

fn with_environment<'ctx>(context: &'ctx Context, bare: FunctionType<'ctx>) -> FunctionType<'ctx> {
    let mut args = bare.get_param_types();
    args.push(context.ptr_type(AddressSpace::default()).into());
    match bare.get_return_type() {
        Some(ty) => ty.fn_type(&args, false),
        None => context.void_type().fn_type(&args, false),
    }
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
    let (bare, _) = ordinary_entry_type(context, state, signature)?;
    if concrete.get_type() != bare {
        return Err(format!("callable {symbol} has no ordinary value entry signature"));
    }
    let shape = with_environment(context, bare);
    let adapter_name = encoded_llvm_name("wosy_callable_entry", [symbol]);
    let entry = if let Some(entry) = state.module.get_function(&adapter_name) {
        if entry.get_type() != shape {
            return Err("inconsistent callable value entry signature".into());
        }
        entry
    } else {
        let entry = state.module.add_function(&adapter_name, shape, Some(Linkage::Private));
        let builder = context.create_builder();
        let block = context.append_basic_block(entry, "entry");
        builder.position_at_end(block);
        let arguments: Vec<BasicMetadataValueEnum<'ctx>> = entry.get_param_iter()
            .take(bare.count_param_types() as usize)
            .map(Into::into)
            .collect();
        let call = builder.build_call(concrete, &arguments, "").map_err(builder_error)?;
        let returned = call.try_as_basic_value().basic();
        builder.build_return(returned.as_ref().map(|value| value as &dyn BasicValue<'ctx>))
            .map_err(builder_error)?;
        entry
    };
    let descriptor = memory::callable_descriptor_type(context).const_named_struct(&[
        entry.as_global_value().as_pointer_value().into(),
        context.ptr_type(AddressSpace::default()).const_null().into(),
    ]);
    Ok(EmitValue::Basic(descriptor.into()))
}

pub(super) fn invoke<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    location: PointerValue<'ctx>,
    checked_signature: &ScalarType,
    arguments: &[ScalarExpression],
    project: Option<ProjectCallScope<'_>>,
) -> Result<EmitValue<'ctx>, String> {
    let ScalarType::Callable { parameters, outputs } = checked_signature else {
        return Err("indirect LLVM call lacks its checked signature".into());
    };
    if arguments.len() != parameters.len() {
        return Err("indirect LLVM call arity differs from its checked signature".into());
    }
    let (bare, inline) = ordinary_entry_type(context, state, checked_signature)?;
    let descriptor = state.builder.build_load(memory::callable_descriptor_type(context), location, "callable")
        .map_err(builder_error)?.into_struct_value();
    let code = state.builder.build_extract_value(descriptor, 0, "callable_code")
        .map_err(builder_error)?.into_pointer_value();
    let env = state.builder.build_extract_value(descriptor, 1, "callable_context")
        .map_err(builder_error)?.into_pointer_value();
    // Load the selected value before argument evaluation can write the same slot.
    let mut values = expression::emit_contextual_arguments(context, state, arguments, parameters, project)?
        .into_iter().map(take_basic).map(|value| value.map(Into::into))
        .collect::<Result<Vec<BasicMetadataValueEnum<'ctx>>, _>>()?;
    values.push(env.into());
    let result = state.builder.build_indirect_call(with_environment(context, bare), code, &values, "")
        .map_err(builder_error)?.try_as_basic_value();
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
