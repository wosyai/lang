use super::*;
use crate::scalar::ScalarReferenceMutability;
use crate::{ScalarPlace, scalar::ScalarFieldReference};

pub(super) struct PresenceOnly<'a> {
    argument: &'a ScalarExpression,
    outcome: Outcome<'a>,
}

enum Outcome<'a> {
    Test { invert: bool },
    Integer { present_when_true: bool, ty: &'a ScalarType,
        present: num_bigint::BigInt, absent: num_bigint::BigInt },
}

pub(super) struct AutomaticResult<'a> {
    pub(super) present_when_true: bool,
    initializer: &'a ScalarExpression,
}

fn name_is(expression: &ScalarExpression, expected: &str) -> bool {
    matches!(expression, ScalarExpression::Name { name, .. } if name == expected)
}

fn single_value(block: &ScalarBlock) -> Option<&ScalarExpression> {
    if block.unsafe_context || block.final_output_values.len() != 1 {
        return None;
    }
    match block.items.as_slice() {
        [ScalarBlockItem::Expression(value)] => Some(value),
        _ => None,
    }
}

fn fixed_literal(expression: &ScalarExpression) -> bool {
    match expression {
        ScalarExpression::Integer { .. } | ScalarExpression::Boolean { .. }
        | ScalarExpression::Char { .. } | ScalarExpression::Float { .. } => true,
        ScalarExpression::StructLiteral { fields, .. } =>
            fields.iter().all(|field| fixed_literal(&field.value)),
        ScalarExpression::ArrayLiteral { elements, .. } => elements.iter().all(fixed_literal),
        _ => false,
    }
}

/// A closed pure declaration of an automatic fixed local, with exactly one
/// parameter-controlled present/absent result. No address is fabricated;
/// only a fully checked null test can consume the inferred boolean. Ordinary
/// callers keep the original callable and its pointer/ownership ABI.
pub(super) fn automatic_result(function: &ScalarFunction) -> Option<AutomaticResult<'_>> {
    let ScalarType::Callable { parameters, outputs } = &function.signature else { return None; };
    let [result] = outputs.outputs.as_slice() else { return None; };
    let ScalarType::CheckedReference { mutability: ScalarReferenceMutability::Shared, inner } =
        &result.ty else { return None; };
    let [flag] = function.parameters.as_slice() else { return None; };
    if parameters.as_slice() != [ScalarType::Bool] || function.body.unsafe_context
        || function.body.final_output_values.len() != 1
    {
        return None;
    }
    let [ScalarBlockItem::LocalBinding(local), ScalarBlockItem::Expression(
        ScalarExpression::If { condition, then_branch, else_branch, .. })
    ] = function.body.items.as_slice() else { return None; };
    let [receiver] = local.receivers.as_slice() else { return None; };
    if local.is_allocation || local.fallible_assignment.is_some()
        || receiver.allocation_length.is_some() || &receiver.ty != inner.as_ref()
        || !fixed_literal(&local.value) || !name_is(condition, flag) || receiver.name == *flag
    {
        return None;
    }
    let is_local_address = |value: &ScalarExpression| matches!(
        value,
        ScalarExpression::CheckedAddress {
            mutability: ScalarReferenceMutability::Shared,
            place: ScalarPlace::Name { name, .. }, ..
        } if name == &receiver.name
    );
    match (single_value(then_branch)?, single_value(else_branch)?) {
        (present, absent) if is_local_address(present) && name_is(absent, "null") => Some(AutomaticResult { present_when_true: true, initializer: &local.value }),
        (absent, present) if name_is(absent, "null") && is_local_address(present) => Some(AutomaticResult { present_when_true: false, initializer: &local.value }),
        _ => None,
    }
}

fn tested_value(expression: &ScalarExpression) -> Option<(&ScalarExpression, bool)> {
    let ScalarExpression::Binary { operator, left, right, .. } = expression else { return None; };
    let equal = match operator {
        BinaryOperator::Equal => true,
        BinaryOperator::NotEqual => false,
        _ => return None,
    };
    if name_is(left, "null") && !name_is(right, "null") { return Some((right, equal)); }
    if name_is(right, "null") && !name_is(left, "null") { return Some((left, equal)); }
    None
}

fn probe_call<'a>(
    state: &EmitState<'_, '_>, call: &'a ScalarExpression, equal: bool,
) -> Option<PresenceOnly<'a>> {
    let ScalarExpression::Call { arguments, type_arguments, .. } = call else { return None; };
    let [argument] = arguments.as_slice() else { return None; };
    if !type_arguments.is_empty() { return None; }
    let result = state.direct_automatic_result(call)?;
    Some(PresenceOnly { argument, outcome: Outcome::Test { invert: equal == result.present_when_true } })
}

pub(super) fn direct<'a>(state: &EmitState<'_, '_>, expression: &'a ScalarExpression) -> Option<PresenceOnly<'a>> {
    let (call, equal) = tested_value(expression)?;
    probe_call(state, call, equal)
}

pub(super) fn named<'a>(
    state: &EmitState<'_, '_>, block: &'a ScalarBlock,
) -> Option<PresenceOnly<'a>> {
    let nodes = state.body_call_nodes?;
    if block.unsafe_context || block.final_output_values.len() != 1 { return None; }
    let output_ty = &block.final_output_values[0].ty;
    let [ScalarBlockItem::LocalBinding(binding), ScalarBlockItem::Expression(output)] =
        block.items.as_slice() else { return None; };
    let [receiver] = binding.receivers.as_slice() else { return None; };
    if binding.is_allocation || binding.fallible_assignment.is_some()
        || receiver.allocation_length.is_some()
        || !matches!(receiver.ty, ScalarType::CheckedReference { mutability: ScalarReferenceMutability::Shared, .. })
    {
        return None;
    }
    if *output_ty == ScalarType::Bool {
        let (name, equal) = tested_value(output)?;
        if nodes.lexical_expression_declaration(name) != Some(receiver.name_span) {
            return None;
        }
        return probe_call(state, &binding.value, equal);
    }
    if integer_width(output_ty).is_none() { return None; }
    let ScalarExpression::If { condition, then_branch, else_branch, .. } = output else { return None; };
    let (name, equal) = tested_value(condition)?;
    if nodes.lexical_expression_declaration(name) != Some(receiver.name_span) { return None; }
    let (present, absent) = if equal {
        (single_value(else_branch)?, single_value(then_branch)?)
    } else { (single_value(then_branch)?, single_value(else_branch)?) };
    let ScalarExpression::Integer { value: absent, .. } = absent else { return None; };
    let ScalarExpression::Call { arguments, type_arguments, .. } = &binding.value else { return None; };
    let [argument] = arguments.as_slice() else { return None; };
    if !type_arguments.is_empty() { return None; }
    let result = state.direct_automatic_result(&binding.value)?;
    let (pointer, fields) = observed_path(state, present)?;
    if nodes.lexical_expression_declaration(pointer) != Some(receiver.name_span) { return None; }
    let mut literal = result.initializer;
    for name in fields.into_iter().rev() {
        let ScalarExpression::StructLiteral { fields, .. } = literal else { return None; };
        literal = &fields.iter().find(|field| field.name == name)?.value;
    }
    let ScalarExpression::Integer { value: present, .. } = literal else { return None; };
    Some(PresenceOnly {
        argument,
        outcome: Outcome::Integer { present_when_true: result.present_when_true, ty: output_ty,
            present: present.clone(), absent: absent.clone() },
    })
}

fn observed_path<'a>(state: &EmitState<'_, '_>, expression: &'a ScalarExpression)
    -> Option<(&'a ScalarExpression, Vec<String>)> {
    fn place_root<'a>(state: &EmitState<'_, '_>, place: &'a ScalarPlace, out: &mut Vec<String>) -> Option<&'a ScalarExpression> {
        match place {
            ScalarPlace::Dereference { pointer, .. } => Some(pointer),
            ScalarPlace::Field { base, field, .. } => {
                let name = match field {
                    ScalarFieldReference::Unresolved { name, .. } => name,
                    ScalarFieldReference::Resolved(id) => &state.structs.iter()
                        .find(|structure| structure.id == id.structure)?.fields.get(id.index)?.name,
                };
                out.push(name.clone());
                place_root(state, base, out)
            }
            _ => None,
        }
    }
    let mut fields = Vec::new();
    let mut expression = expression;
    while let ScalarExpression::ValueField { receiver, name, .. } = expression {
        fields.push(name.clone());
        expression = receiver;
    }
    let ScalarExpression::Dereference { place, .. } = expression else { return None; };
    let pointer = place_root(state, place, &mut fields)?;
    Some((pointer, fields))
}

pub(super) fn emit<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>, probe: PresenceOnly<'_>,
    project: Option<(&ScalarModule, &[&ScalarModule])>,
) -> Result<EmitValue<'ctx>, String> {
    // Do not duplicate or drop evaluation of even an effectful actual argument.
    let value = take_basic(if let Some((module, modules)) = project {
        emit_project_expression(context, state, probe.argument, module, modules)?
    } else {
        emit_expression(context, state, probe.argument)?
    })?;
    if !value.is_int_value() || value.into_int_value().get_type().get_bit_width() != 1 {
        return Err("prepared automatic presence condition is not Bool".into());
    }
    let value = value.into_int_value();
    let outcome = match probe.outcome {
        Outcome::Test { invert } => if invert {
            state.builder.build_not(value, "automatic.result.absent").map_err(builder_error)?
        } else { value }.into(),
        Outcome::Integer { present_when_true, ty, present, absent } => {
            let present = integer_constant(context, ty, &present)?;
            let absent = integer_constant(context, ty, &absent)?;
            let (on_true, on_false) = if present_when_true { (present, absent) } else { (absent, present) };
            state.builder.build_select(value, on_true, on_false, "automatic.result.value").map_err(builder_error)?
        }
    };
    Ok(EmitValue::Basic(outcome))
}
