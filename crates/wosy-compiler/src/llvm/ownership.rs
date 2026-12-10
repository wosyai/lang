use super::*;
use crate::scalar::{CfgPointId, ReferenceFlowPoint};

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct ReturnBranch {
    pub(super) local: BTreeSet<usize>,
    pub(super) covered: BTreeSet<usize>,
    pub(super) joined: BTreeMap<usize, String>,
    pub(super) forwarded: BTreeMap<usize, String>,
}

pub(super) type ReturnBranches = BTreeMap<(u32, u32), ReturnBranch>;

pub(super) fn fresh_return_outputs(
    signature: &ScalarType,
    body: &ScalarBlock,
    span: wosy_syntax::ByteSpan,
    reference_cfg: &ScalarReferenceCfg,
) -> Result<(BTreeSet<usize>, ReturnBranches), String> {
    let projected = matches!(signature, ScalarType::Callable { outputs, .. }
        if outputs.outputs.len() > 1)
        && projected_return_arms(body).is_some();
    let mut result = BTreeSet::new();
    let mut external_outputs = BTreeSet::new();
    let mut necessarily_branched = BTreeSet::new();
    let mut projected_returns = BTreeMap::new();
    for point in &reference_cfg.points {
        let CfgPointKind::ReturnOutput {
            output,
            checked: true,
            value_point,
        } = point.kind
        else {
            continue;
        };
        let origins = point
            .possible_origins
            .as_ref()
            .ok_or_else(|| format!("missing validated return origin at {:?}", point.source_span))?;
        let mut local = false;
        let mut external = false;
        for origin in origins {
            match &reference_cfg.facts[origin.0] {
                ReferenceOrigin::Fresh { allocation, .. }
                    if allocation.function_span == span
                        && allocation.source == point.source_span.source =>
                {
                    local = true
                }
                ReferenceOrigin::Fresh { .. } | ReferenceOrigin::ModuleStorage { .. } | ReferenceOrigin::BorrowedFrom { .. } => {
                    external = true;
                }
                ReferenceOrigin::Null { .. } => {}
                ReferenceOrigin::Invalid { .. } => {
                    return Err(format!(
                        "invalid validated return origin at {:?}",
                        point.source_span
                    ));
                }
            }
        }
        if local {
            result.insert(output);
        }
        if external {
            external_outputs.insert(output);
        }
        if projected {
            projected_returns.insert(output, (point.id, value_point));
        }
        let qualified = origins.iter().any(|origin| matches!(&reference_cfg.facts[origin.0],
            ReferenceOrigin::Fresh { loan, .. }
                if reference_cfg.nominal_qualified_owners.contains(&loan.origin_place.binding)));
        if qualified && (projected || body.final_output_values.get(output).is_some_and(|value|
            return_if_arms(&value.value).is_some()))
        {
            necessarily_branched.insert(output);
        }
    }
    let mixed = result
        .intersection(&external_outputs)
        .copied().chain(necessarily_branched)
        .collect::<BTreeSet<_>>();
    let mut branches = BTreeMap::new();
    for output in &mixed {
        if projected {
            let &(return_point, value_point) = &projected_returns[output];
            record_projected_return_branches(
                span,
                reference_cfg,
                body,
                return_point,
                value_point,
                *output,
                *output,
                &mut branches,
            )?;
            continue;
        }
        let final_output = body
            .final_output_values
            .get(*output)
            .ok_or_else(|| format!("missing return output {output}"))?;
        record_return_branches(
            span,
            body,
            reference_cfg,
            &final_output.value,
            *output,
            &mut branches,
        )?;
    }
    result.retain(|output| !mixed.contains(output));
    Ok((result, branches))
}

fn projected_return_arms(block: &ScalarBlock) -> Option<[&ScalarBlock; 2]> {
    if block.final_output_values.len() != 1 {
        return None;
    }
    let (expression, _) = block.final_expressions().next()?;
    return_if_arms(expression)
}

fn return_if_arms(expression: &ScalarExpression) -> Option<[&ScalarBlock; 2]> {
    let ScalarExpression::If {
        then_branch,
        else_branch,
        ..
    } = expression
    else {
        return None;
    };
    Some([then_branch, else_branch])
}

fn record_projected_return_branches(
    function_span: wosy_syntax::ByteSpan,
    reference_cfg: &ScalarReferenceCfg,
    block: &ScalarBlock,
    consumer: CfgPointId,
    value_point: CfgPointId,
    syntax_output: usize,
    output: usize,
    branches: &mut ReturnBranches,
) -> Result<(), String> {
    let point = reference_cfg
        .points
        .get(value_point.0)
        .filter(|point| point.id == value_point && value_point < consumer)
        .ok_or_else(|| {
            format!("invalid return output {output} value link {consumer:?} -> {value_point:?}")
        })?;
    let final_expression = block.final_expressions().nth(syntax_output);
    let conditional = projected_return_arms(block)
        .map(|arms| (arms, syntax_output))
        .or_else(|| {
            let (expression, _) = final_expression?;
            return_if_arms(expression).map(|arms| (arms, 0))
        });
    if let Some((arms, arm_output)) = conditional {
        let CfgPointKind::ConditionalOutput {
            then_point,
            else_point,
        } = point.kind
        else {
            return Err(format!(
                "return output {output} has no conditional output at {value_point:?}"
            ));
        };
        if then_point == else_point {
            return Err(format!(
                "return output {output} has identical arm links at {value_point:?}"
            ));
        }
        for (arm, arm_point) in arms.into_iter().zip([then_point, else_point]) {
            record_projected_return_branches(
                function_span,
                reference_cfg,
                arm,
                value_point,
                arm_point,
                arm_output,
                output,
                branches,
            )?;
        }
        return Ok(());
    }

    if matches!(point.kind, CfgPointKind::ConditionalOutput { .. }) {
        return Err(format!(
            "return branch for output {output} has an unexpected conditional output at {value_point:?}"
        ));
    }
    let (expression, metadata) =
        final_expression.ok_or_else(|| format!("return branch has no output {output}"))?;
    record_return_branch_owner(
        function_span,
        reference_cfg,
        block,
        expression,
        metadata.span,
        point,
        output,
        Some(syntax_output),
        branches,
    )
}

pub(super) fn dynamic_return_outputs(
    function_span: wosy_syntax::ByteSpan,
    reference_cfg: &ScalarReferenceCfg,
) -> BTreeSet<usize> {
    reference_cfg
        .points
        .iter()
        .filter_map(|point| {
            let CfgPointKind::ReturnOutput {
                output,
                checked: true,
                ..
            } = point.kind
            else {
                return None;
            };
            let Some(origins) = &point.possible_origins else {
                return None;
            };
            let fresh = origins.iter().any(|id| {
                matches!(
                    reference_cfg.facts[id.0],
                    ReferenceOrigin::Fresh { .. }
                )
            });
            let borrowed = origins.iter().any(|id| matches!(reference_cfg.facts[id.0], ReferenceOrigin::ModuleStorage { .. } | ReferenceOrigin::BorrowedFrom { .. }));
            let local = origins.iter().any(|id| matches!(&reference_cfg.facts[id.0],
                ReferenceOrigin::Fresh { allocation, .. } if allocation.function_span == function_span && allocation.source == point.source_span.source));
            let external_fresh = origins.iter().any(|id| matches!(&reference_cfg.facts[id.0],
                ReferenceOrigin::Fresh { allocation, .. } if allocation.function_span != function_span || allocation.source != point.source_span.source));
            let carries_selected_allocator = origins.iter().any(|origin| match &reference_cfg.facts[origin.0] {
                ReferenceOrigin::Fresh { loan, .. } =>
                    reference_cfg.nominal_qualified_owners.contains(&loan.origin_place.binding)
                    || matches!(loan.origin_place.binding.kind, ReferenceBindingKind::CallOutput { .. }),
                _ => false,
            });
            (carries_selected_allocator || (fresh && (borrowed || (local && external_fresh)))).then_some(output)
        })
        .collect()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CallableOutputOwner {
    Borrowed,
    Owned,
    Dynamic,
}

#[derive(Default)]
pub(super) struct CallableReturnOwners {
    pub(super) regional_pairs: Vec<(usize, usize, Vec<crate::scalar::ScalarStructFieldId>)>,
    pub(super) regional_borrowed_returns: Vec<(usize, usize, Vec<crate::scalar::ScalarStructFieldId>)>,
    pub(super) dynamic: BTreeSet<usize>,
    // Nothing is inferred from a lack of hidden parameters. Static
    // flags need the same explicit proof of the checked return's origin.
    pub(super) checked: BTreeMap<usize, CallableOutputOwner>,
}

pub(super) fn callable_return_owners(
    span: wosy_syntax::ByteSpan,
    cfg: &ScalarReferenceCfg,
) -> CallableReturnOwners {
    let dynamic = dynamic_return_outputs(span, cfg);
    let mut proven = BTreeMap::<usize, (bool, bool, bool)>::new();
    for point in &cfg.points {
        let CfgPointKind::ReturnOutput { output, checked: true, .. } = point.kind
        else { continue };
        let (fresh, borrowed, malformed) = proven.entry(output).or_default();
        let Some(origins) = point.possible_origins.as_ref().filter(|origins| !origins.is_empty()) else {
            *malformed = true;
            continue;
        };
        for origin in origins {
            match &cfg.facts[origin.0] {
                ReferenceOrigin::Fresh { .. } => *fresh = true,
                ReferenceOrigin::BorrowedFrom { .. } | ReferenceOrigin::ModuleStorage { .. } => *borrowed = true,
                ReferenceOrigin::Null { .. } => (),
                ReferenceOrigin::Invalid { .. } => *malformed = true,
            }
        }
    }
    let checked = proven.into_iter().filter_map(|(output, (fresh, borrowed, malformed))| {
        use CallableOutputOwner as Owner;
        if malformed { return None; }
        let owner = if dynamic.contains(&output) {
            Owner::Dynamic
        } else {
            match (fresh, borrowed) {
                (true, true) => return None,
                (true, false) => Owner::Owned,
                (false, _) => Owner::Borrowed,
            }
        };
        Some((output, owner))
    }).collect();
    CallableReturnOwners {
        dynamic, checked, regional_pairs: cfg.regional_return_pairs.clone(),
        regional_borrowed_returns: cfg.regional_borrowed_returns.clone(),
    }
}

pub(super) fn joined_return_binding_types(
    signature: &ScalarType,
    branches: &ReturnBranches,
) -> Result<BTreeMap<String, ScalarType>, String> {
    let mut bindings = BTreeMap::new();
    let ScalarType::Callable { outputs, .. } = signature else {
        return Err("function has no callable signature".to_owned());
    };
    for branch in branches.values() {
        for (output, name) in &branch.joined {
            let ty = outputs
                .outputs
                .get(*output)
                .ok_or_else(|| format!("missing joined return output {output}"))?
                .ty
                .clone();
            bindings.insert(name.clone(), ty);
        }
    }
    Ok(bindings)
}

pub(super) fn joined_assignment_owners(
    function_span: wosy_syntax::ByteSpan,
    reference_cfg: &ScalarReferenceCfg,
    bindings: &BTreeMap<String, ScalarType>,
) -> Result<BTreeMap<(u32, u32), CheckedAssignmentOwner>, String> {
    let mut assignments = BTreeMap::new();
    for point in &reference_cfg.points {
        let CfgPointKind::Assign { target, .. } = &point.kind else {
            continue;
        };
        let crate::ScalarPlace::Name { name, .. } = &target.place else {
            continue;
        };
        if !bindings.contains_key(name) {
            continue;
        }
        let origins = point.possible_origins.as_ref().ok_or_else(|| {
            format!(
                "missing validated assignment owner at {:?}",
                point.source_span
            )
        })?;
        let local = origins.iter().any(|id| matches!(&reference_cfg.facts[id.0],
            ReferenceOrigin::Fresh { allocation, .. } if allocation.function_span == function_span && allocation.source == point.source_span.source));
        let external = origins.iter().any(|id| matches!(&reference_cfg.facts[id.0],
            ReferenceOrigin::Fresh { allocation, .. } if allocation.function_span != function_span || allocation.source != point.source_span.source));
        let owner = match (local, external) {
            (true, false) => CheckedAssignmentOwner::Local,
            (false, true) => CheckedAssignmentOwner::External,
            (false, false) => CheckedAssignmentOwner::Borrowed,
            (true, true) => {
                return Err(format!(
                    "assignment at {:?} combines local and external owners",
                    point.source_span
                ))
            }
        };
        assignments.insert(
            (point.source_span.range.start, point.source_span.range.end),
            owner,
        );
    }
    Ok(assignments)
}

pub(super) fn initialize_joined_return_bindings<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    bindings: BTreeMap<String, ScalarType>,
) -> Result<(), String> {
    for (name, ty) in bindings {
        let slot = entry_alloca(
            state,
            context.bool_type().into(),
            &format!("{name}_return_owner"),
        )?;
        state
            .builder
            .build_store(slot, context.bool_type().const_zero())
            .map_err(builder_error)?;
        state.joined_return_bindings.insert(name, (slot, ty));
    }
    Ok(())
}

fn record_return_branches(
    function_span: wosy_syntax::ByteSpan,
    function_body: &ScalarBlock,
    reference_cfg: &ScalarReferenceCfg,
    expression: &ScalarExpression,
    output: usize,
    branches: &mut ReturnBranches,
) -> Result<(), String> {
    let ScalarExpression::If {
        then_branch,
        else_branch,
        ..
    } = expression
    else {
        if let ScalarExpression::Name { name, .. } = expression {
            let point = reference_cfg
                .points
                .iter()
                .find(|point| {
                    matches!(point.kind,
                CfgPointKind::ReturnOutput { output: index, checked: true, .. } if index == output)
                })
                .ok_or_else(|| format!("missing checked return output {output}"))?;
            let origins = point
                .possible_origins
                .as_ref()
                .ok_or_else(|| format!("missing checked return origins for output {output}"))?;
            let local = origins.iter().any(|id| matches!(&reference_cfg.facts[id.0],
                ReferenceOrigin::Fresh { allocation, .. } if allocation.function_span == function_span && allocation.source == point.source_span.source));
            let external = origins.iter().any(|id| match &reference_cfg.facts[id.0] {
                ReferenceOrigin::ModuleStorage { .. } | ReferenceOrigin::BorrowedFrom { .. } => true,
                ReferenceOrigin::Fresh { allocation, .. } => {
                    allocation.function_span != function_span
                        || allocation.source != point.source_span.source
                }
                ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. } => false,
            });
            if local && external {
                let selected = branches
                    .entry((function_body.span.start, function_body.span.end))
                    .or_default();
                selected.covered.insert(output);
                selected.joined.insert(output, name.clone());
                return Ok(());
            }
        }
        return Err(format!(
            "return output {output} has no typed branch for its joined owners"
        ));
    };
    for branch in [then_branch, else_branch] {
        let [value] = branch.final_output_values.as_slice() else {
            return Err(format!("return branch has no unique output {output}"));
        };
        if matches!(value.value, ScalarExpression::If { .. }) {
            record_return_branches(function_span, function_body, reference_cfg, &value.value, output, branches)?;
            continue;
        }
        let points = reference_cfg
            .points
            .iter()
            .filter(|point| {
                point.source_span.range == value.span
                    && match &value.value {
                        ScalarExpression::CheckedAddress { .. } => {
                            matches!(point.kind, CfgPointKind::Borrow { .. })
                        }
                        ScalarExpression::Name { name, .. } if name == "null" => {
                            matches!(point.kind, CfgPointKind::Evaluate(_))
                        }
                        ScalarExpression::Name { .. } => {
                            matches!(point.kind, CfgPointKind::Read { .. })
                        }
                        ScalarExpression::Call { .. } => {
                            matches!(point.kind, CfgPointKind::Call { output: 0, .. })
                        }
                        _ => matches!(point.kind, CfgPointKind::Evaluate(_)),
                    }
                    && point
                        .possible_origins
                        .as_ref()
                        .is_some_and(|origins| !origins.is_empty())
            })
            .collect::<Vec<_>>();
        let [point] = points.as_slice() else {
            return Err(format!(
                "return branch at {:?} has {} typed origin points",
                value.span,
                points.len()
            ));
        };
        record_return_branch_owner(
            function_span,
            reference_cfg,
            branch,
            &value.value,
            value.span,
            point,
            output,
            None,
            branches,
        )?;
    }
    Ok(())
}

fn record_return_branch_owner(
    function_span: wosy_syntax::ByteSpan,
    reference_cfg: &ScalarReferenceCfg,
    branch: &ScalarBlock,
    expression: &ScalarExpression,
    span: wosy_syntax::ByteSpan,
    point: &ReferenceFlowPoint,
    output: usize,
    projected_slot: Option<usize>,
    branches: &mut ReturnBranches,
) -> Result<(), String> {
    let origins = point
        .possible_origins
        .as_ref()
        .filter(|origins| !origins.is_empty())
        .ok_or_else(|| format!("return branch at {span:?} has 0 typed origin points"))?;
    let local = origins.iter().any(|id| matches!(
        &reference_cfg.facts[id.0],
        ReferenceOrigin::Fresh { allocation, .. }
            if allocation.function_span == function_span && allocation.source == point.source_span.source
    ));
    let external = origins.iter().any(|id| match &reference_cfg.facts[id.0] {
        ReferenceOrigin::ModuleStorage { .. } | ReferenceOrigin::BorrowedFrom { .. } => true,
        ReferenceOrigin::Fresh { allocation, .. } => {
            allocation.function_span != function_span
                || allocation.source != point.source_span.source
        }
        ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. } => false,
    });
    let selected = branches
        .entry((branch.span.start, branch.span.end))
        .or_default();
    selected.covered.insert(output);
    if local && external {
        let ScalarExpression::Name { name, .. } = expression else {
            return Err(format!(
                "return branch at {span:?} has joined owners without a binding"
            ));
        };
        selected.joined.insert(output, name.clone());
    } else if local {
        selected.local.insert(output);
    } else if external && projected_slot == Some(output) {
        if let Some(name) = exact_named_call_return(reference_cfg, branch, expression, point) {
            selected.forwarded.insert(output, name.to_owned());
        }
    }
    Ok(())
}

fn exact_named_call_return<'a>(
    cfg: &ScalarReferenceCfg,
    branch: &ScalarBlock,
    expression: &'a ScalarExpression,
    point: &ReferenceFlowPoint,
) -> Option<&'a str> {
    if branch.unsafe_context
        || branch.final_output_values.len() != 2
        || branch.items.len() != branch.final_output_values.len() + 1
    {
        return None;
    }
    let ScalarBlockItem::LocalBinding(initializer) = &branch.items[0] else { return None };
    let (
        ScalarExpression::Name { name, .. },
        ScalarExpression::Call { span, .. },
        CfgPointKind::Read { binding },
    ) = (expression, &initializer.value, &point.kind) else { return None };
    if initializer.is_allocation
        || initializer.output_origin != ScalarBindingOutputOrigin::SingleExpression
        || binding.block_span != branch.span
    {
        return None;
    }
    let (slot, receiver) = initializer.receivers.iter().enumerate()
        .find(|(_, receiver)| receiver.name == *name)?;
    if !matches!(receiver.ty, ScalarType::CheckedReference { .. })
        || binding.declaration_span != receiver.name_span
    {
        return None;
    }
    let [first, second] = initializer.receivers.as_slice() else { return None };
    let sibling = if slot == 0 { second } else { first };
    if sibling.name == *name
        || !(integer_width(&sibling.ty).is_some()
            || matches!(sibling.ty, ScalarType::Bool | ScalarType::Char | ScalarType::F32 | ScalarType::F64 | ScalarType::Enum(_)))
    {
        return None;
    }
    let mut terminals = branch.final_expressions();
    let ((first, _), (second, _)) = (terminals.next()?, terminals.next()?);
    let other = if std::ptr::eq(first, expression) { second }
        else if std::ptr::eq(second, expression) { first }
        else { return None };
    if !matches!(other, ScalarExpression::Name { name: terminal, .. } if terminal == &sibling.name) {
        return None;
    }
    let mut acquired = false;
    for origin in point.possible_origins.as_ref()? {
        match cfg.facts.get(origin.0)? {
            ReferenceOrigin::Fresh { loan, .. } => {
                let ReferenceBindingKind::CallOutput { point: call, output } = loan.origin_place.binding.kind else { return None };
                let call = cfg.points.get(call.0)?;
                let CfgPointKind::Call { expression: ScalarExpression::Call { span: call_span, .. }, output: call_output, .. } = &call.kind else { return None };
                if call.id >= point.id || *call_span != *span || output != slot || *call_output != slot {
                    return None;
                }
                acquired = true;
            }
            ReferenceOrigin::ModuleStorage { .. } | ReferenceOrigin::BorrowedFrom { .. } | ReferenceOrigin::Null { .. } => {}
            ReferenceOrigin::Invalid { .. } => return None,
        }
    }
    acquired.then_some(name.as_str())
}

#[cfg(test)]
mod tests;

pub(super) fn indirect_checked_returns(cfg: &ScalarReferenceCfg) -> BTreeSet<(u32, u32, usize)> {
    cfg.indirect_checked_returns.iter().filter_map(|point| {
        let CfgPointKind::Call { expression: ScalarExpression::Call { span, .. }, output, .. } =
            &cfg.points.get(point.0)?.kind
        else { return None; };
        Some((span.start, span.end, *output))
    }).collect()
}

pub(super) fn checked_call_owners(
    reference_cfg: &ScalarReferenceCfg,
) -> Result<BTreeMap<(u32, u32, usize), CheckedCallOwner>, String> {
    let mut owners = BTreeMap::new();
    for point in &reference_cfg.points {
        let CfgPointKind::Call {
            expression: ScalarExpression::Call { span, .. },
            output,
            ..
        } = &point.kind
        else {
            continue;
        };
        let Some(origins) = &point.possible_origins else {
            continue;
        };
        let owned = |id: &crate::scalar::ReferenceOriginId| {
            matches!(
                &reference_cfg.facts[id.0],
                ReferenceOrigin::Fresh { loan, .. }
                    if matches!(loan.origin_place.binding.kind, ReferenceBindingKind::CallOutput { point: origin, output: call_output } if origin == point.id && call_output == *output)
            )
        };
        let fresh = origins.iter().any(owned);
        let borrowed = origins.iter().any(|id| match &reference_cfg.facts[id.0] {
            ReferenceOrigin::Null { .. } => false,
            _ => !owned(id),
        });
        let owner = match (fresh, borrowed) {
            (true, true) => CheckedCallOwner::Mixed,
            (true, false) => CheckedCallOwner::Fresh,
            (false, _) => CheckedCallOwner::Borrowed,
        };
        owners.insert((span.start, span.end, *output), owner);
    }
    Ok(owners)
}

pub(super) fn function_runtime_array_result_provenance(
    function: &ScalarFunction,
) -> Option<RuntimeArrayResultProvenance> {
    let ScalarType::Callable { outputs, .. } = &function.signature else {
        return None;
    };
    // Runtime arrays are owning by-value results; a returned formal passes its
    // receipt back, and a fixed-width source materializes owning storage.
    matches!(outputs.outputs.first()?.ty, ScalarType::RuntimeArray { .. })
        .then_some(RuntimeArrayResultProvenance::FreshCall)
}

pub(super) struct RuntimeArrayRelease<'ctx> {
    pub(super) pointer: BasicValueEnum<'ctx>,
    pub(super) receipt: Option<inkwell::values::StructValue<'ctx>>,
    pub(super) live: Option<inkwell::values::IntValue<'ctx>>,
}

pub(super) fn capture_runtime_array_slot_release<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    slot: PointerValue<'ctx>,
) -> Result<RuntimeArrayRelease<'ctx>, String> {
    declare_core_runtime(context, state.module);
    let descriptor = state.builder.build_load(
        runtime_array::descriptor_type(context), slot, "runtime_array_field_previous",
    ).map_err(builder_error)?;
    let pointer = runtime_array::data(state.builder, descriptor)?;
    let live = state.builder.build_is_not_null(pointer, "runtime_array_field_has_backing")
        .map_err(builder_error)?;
    Ok(RuntimeArrayRelease { pointer: pointer.into(), receipt: Some(descriptor.into_struct_value()), live: Some(live) })
}

pub(super) fn capture_runtime_array_release<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    name: &str,
) -> Result<Option<RuntimeArrayRelease<'ctx>>, String> {
    if !state
        .runtime_array_owners
        .get(name)
        .copied()
        .unwrap_or(false)
    {
        return Ok(None);
    }
    let (slot, ty) = state
        .storage
        .get(name)
        .cloned()
        .ok_or_else(|| format!("missing runtime-array storage for {name}"))?;
    if !matches!(ty, ScalarType::RuntimeArray { .. }) {
        return Err(format!("runtime-array owner {name} has an invalid type"));
    }
    declare_core_runtime(context, state.module);
    let descriptor = state.builder.build_load(
        super::runtime_array::descriptor_type(context), slot, "runtime_array_owner",
    ).map_err(builder_error)?;
    let pointer: BasicValueEnum<'ctx> = super::runtime_array::data_named(state.builder, descriptor, "runtime_array_owner_data")?.into();
    let present = state.builder.build_is_not_null(pointer.into_pointer_value(), "runtime_array_owner_is_live")
        .map_err(builder_error)?;
    let live = if let Some(live) = state.runtime_array_live.get(name) {
        let owned = state.builder.build_load(context.bool_type(), *live, "allocation_live")
            .map_err(builder_error)?.into_int_value();
        Some(state.builder.build_and(owned, present, "array_owner_has_backing").map_err(builder_error)?)
    } else {
        Some(present)
    };
    Ok(Some(RuntimeArrayRelease { pointer, receipt: Some(descriptor.into_struct_value()), live }))
}

pub(super) fn consume_runtime_array_release<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    handle: RuntimeArrayRelease<'ctx>,
) -> Result<(), String> {
    let RuntimeArrayRelease { pointer, receipt, live } = handle;
    let backing = pointer.into_pointer_value();
    if let Some(live) = live {
        let block = state
            .builder
            .get_insert_block()
            .ok_or_else(|| "missing allocation release block".to_owned())?;
        let function = block
            .get_parent()
            .ok_or_else(|| "missing allocation release function".to_owned())?;
        let free = context.append_basic_block(function, "release.live");
        let next = context.append_basic_block(function, "release.next");
        state
            .builder
            .build_conditional_branch(live, free, next)
            .map_err(builder_error)?;
        state.builder.position_at_end(free);
        runtime_array::release_backing(context, state, backing, receipt)?;
        state
            .builder
            .build_unconditional_branch(next)
            .map_err(builder_error)?;
        state.builder.position_at_end(next);
        return Ok(());
    }
    runtime_array::release_backing(context, state, backing, receipt)
}

pub(super) fn release_proven_local_array<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    receipt: StructValue<'ctx>,
    live_slot: PointerValue<'ctx>,
) -> Result<(), String> {
    let live = state.builder
        .build_load(context.bool_type(), live_slot, "allocation_live")
        .map_err(builder_error)?
        .into_int_value();
    let pointer = state.builder.build_extract_value(receipt, 0, "allocation_original")
        .map_err(builder_error)?;
    declare_core_runtime(context, state.module);
    consume_runtime_array_release(context, state, RuntimeArrayRelease {
        pointer,
        receipt: Some(receipt),
        live: Some(live),
    })?;
    state.builder.build_store(live_slot, context.bool_type().const_zero())
        .map_err(builder_error)?;
    Ok(())
}

pub(super) fn release_runtime_array_owner<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    name: &str,
) -> Result<(), String> {
    if state.runtime_array_owners.get(name) == Some(&true) {
        if let Some((slot, ty @ ScalarType::RuntimeArray { .. })) = state.storage.get(name).cloned() {
            let ScalarType::RuntimeArray { element, .. } = &ty else { unreachable!() };
            if runtime_array::has_inline_owner(state, element)? && !state.runtime_array_live.contains_key(name) {
                runtime_array::drop_inline_owners(context, state, slot, &ty)?;
                state.runtime_array_owners.insert(name.to_owned(), false);
                return Ok(());
            }
        }
    }
    if let Some(handle) = capture_runtime_array_release(context, state, name)? {
        consume_runtime_array_release(context, state, handle)?;
        state.runtime_array_owners.insert(name.to_owned(), false);
    }
    Ok(())
}

pub(super) fn release_scope_runtime_array_owners<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    outer_owners: &BTreeMap<String, bool>,
) -> Result<(), String> {
    let owners = state
        .runtime_array_owners
        .keys()
        .filter(|name| !outer_owners.contains_key(*name))
        .cloned()
        .collect::<Vec<_>>();
    for name in owners {
        let owned_by_capture_cell = state.storage.get(&name).is_some_and(|(pointer, _)| {
            state.capture_lifetimes.as_ref().is_some_and(|lifetime| lifetime.names_managed_slot(*pointer)
                || (lifetime.keep_exported_globals && state.all_globals.values()
                    .any(|(global, _)| global.as_pointer_value() == *pointer)))
        });
        if !owned_by_capture_cell {
            release_runtime_array_owner(context, state, &name)?;
        }
    }
    Ok(())
}

pub(super) fn release_scope_inline_array_owners<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    block: &ScalarBlock,
    scope: &StorageScope,
) -> Result<(), String> {
    let mut escaped = BTreeSet::new();
    let mut bindings = state.return_bindings.clone();
    bindings.extend(return_bindings(block));
    for output in &block.final_output_values {
        if matches!(output.ty, ScalarType::Struct(_) | ScalarType::Enum(_) | ScalarType::Array { .. } |
            ScalarType::CheckedReference { .. } | ScalarType::RawPointer(_))
        {
            let expression = &output.value;
            if let ScalarExpression::Name { name, .. } = expression {
                escaped.insert(name.clone());
            }
            escaped.extend(escaped_runtime_array_owners(expression, &bindings, &mut BTreeSet::new()));
        }
    }
    for (name, (pointer, ty)) in state.storage.introduced_in(scope) {
        // Returning the data of a separately backed field does not
        // publish its descriptor holder. Only the exact proven holder
        // can override the legacy lexical name escape heuristic.
        let field_detached = state.projected_producer.as_mut().and_then(|producer| producer.take_detached_container(pointer));
        let owned_by_capture_cell = state.capture_lifetimes.as_ref()
            .is_some_and(|lifetime| lifetime.names_managed_slot(pointer));
        if memory::uses_address_value(&ty, state.layouts) && (field_detached.is_some() || !escaped.contains(&name))
            && !owned_by_capture_cell && !state.storage.named_object_owners.contains_key(&pointer) {
            if let Some(paths) = field_detached {
                let paths = paths.iter().map(Vec::as_slice).collect::<Vec<_>>();
                runtime_array::drop_inline_owners_excluding(context, state, pointer, &ty, &paths)?;
            } else {
                runtime_array::drop_inline_owners(context, state, pointer, &ty)?;
            }
        }
    }
    Ok(())
}

pub(super) fn release_scope_named_objects<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    scope: &StorageScope,
    prepared_exit: Option<crate::SemanticFlowPoint>,
) -> Result<(), String> {
    use crate::scalar::NamedRetirementGuard;
    for (_, (pointer, ty)) in state.storage.introduced_in(scope) {
        let retirement = state.storage.named_retirement_sites.remove(&pointer);
        if let Some((allocation, live)) = state.storage.named_object_owners.remove(&pointer) {
            match retirement {
                Some(row) if prepared_exit != Some(row.endpoint.to) =>
                    return Err("prepared named retirement resolved to a different scope endpoint".into()),
                Some(row) if row.guard == NamedRetirementGuard::ProvenLive =>
                    allocation.retire_live(context, state, live, &ty)?,
                // Fallible storage keeps the actual materialization flag.
                Some(_) | None => allocation.finish(context, state, live, &ty)?,
            }
        } else if retirement.is_some() {
            return Err("prepared named retirement lost its materialized owner".into());
        }
    }
    Ok(())
}

pub(super) fn transfer_runtime_array_argument<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    expression: &ScalarExpression,
    project: Option<ProjectCallScope<'_>>,
) -> Result<(), String> {
    if let ScalarExpression::Name { name, .. } = expression {
        // A fixed source creates fresh backing during contextual widening.
        if memory::named_fixed_array_type(state, name).is_some() {
            return Ok(());
        }
        if let Some((slot, ScalarType::RuntimeArray { .. })) = state.storage.get(name).cloned() {
            state.builder.build_store(slot, runtime_array::descriptor_type(context).const_zero())
                .map_err(builder_error)?;
            if let Some(live) = state.runtime_array_live.get(name) {
                state.builder.build_store(*live, context.bool_type().const_zero())
                    .map_err(builder_error)?;
            }
            // Scope cleanup consults the actual slot/liveness on the paths that
            // execute it, not a compile-time guess about conditional transfer.
        } else if let Some((global, ScalarType::RuntimeArray { .. })) = state.globals.get(name) {
            state.builder.build_store(global.as_pointer_value(), runtime_array::descriptor_type(context).const_zero())
                .map_err(builder_error)?;
        }
    } else if let ScalarExpression::Member { receiver, name, .. } = expression {
        if let Some(place) = memory::struct_member_place(state, receiver, name)? {
            if matches!(assignment_place_type(state, &place), Some(ScalarType::RuntimeArray { .. })) {
                let slot = place_pointer(context, state, &place, project)?;
                state.builder.build_store(slot, runtime_array::descriptor_type(context).const_zero())
                    .map_err(builder_error)?;
            }
        }
    }
    Ok(())
}

pub(super) fn transfer_contextual_runtime_array_output<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    block: &ScalarBlock,
    expression: &ScalarExpression,
    project: Option<ProjectCallScope<'_>>,
) -> Result<(), String> {
    transfer_runtime_array_argument(context, state, expression, project)?;
    if let ScalarExpression::Name { name, .. } = expression {
        let locally_declared = block.items.iter().any(|item| match item {
            ScalarBlockItem::LocalBinding(binding) =>
                binding_receivers(binding).iter().any(|(receiver, _)| receiver == name),
            _ => false,
        });
        if locally_declared && state.runtime_array_owners.contains_key(name) {
            // There is no following path within this scope. Outer owners must
            // retain their cleanup and use the actual moved receipt at the join.
            state.runtime_array_owners.insert(name.clone(), false);
        }
    }
    Ok(())
}

pub(super) fn transfer_runtime_array_return(
    state: &mut EmitState<'_, '_>,
    block: &ScalarBlock,
    expression: &ScalarExpression,
    ty: &ScalarType,
) {
    if !matches!(ty, ScalarType::RuntimeArray { .. }) {
        if matches!(
            ty,
            ScalarType::Unit
                | ScalarType::Bool
                | ScalarType::I8
                | ScalarType::I16
                | ScalarType::I32
                | ScalarType::I64
                | ScalarType::I128
                | ScalarType::U8
                | ScalarType::U16
                | ScalarType::U32
                | ScalarType::U64
                | ScalarType::U128
                | ScalarType::F32
                | ScalarType::F64
                | ScalarType::Char
                | ScalarType::Enum(_)
        ) || super::aggregate_transfer::holds_registered_return(state)
        {
            return;
        }
        let mut bindings = state.return_bindings.clone();
        bindings.extend(return_bindings(block));
        let mut visited = BTreeSet::new();
        for name in escaped_runtime_array_owners(expression, &bindings, &mut visited) {
            if state.runtime_array_owners.contains_key(&name) {
                state.runtime_array_owners.insert(name, false);
            }
        }
        return;
    }
    if let ScalarExpression::Name { name, .. } = expression {
        state.runtime_array_owners.insert(name.clone(), false);
    }
}

pub(super) fn return_bindings(block: &ScalarBlock) -> BTreeMap<String, ScalarExpression> {
    let mut bindings = BTreeMap::new();
    for item in &block.items {
        match item {
            ScalarBlockItem::LocalFunction(_) => {}
            ScalarBlockItem::LocalBinding(binding) => {
                let receivers = binding_receivers(binding);
                if receivers.len() == 1 {
                    bindings.insert(receivers[0].0.clone(), binding.value.clone());
                } else if binding.output_origin == ScalarBindingOutputOrigin::IndependentExpressions
                {
                    for ((name, _), output) in receivers.iter().zip(&binding.output_values) {
                        bindings.insert(name.clone(), output.value.clone());
                    }
                }
            }
            ScalarBlockItem::Assignment(assignment) => {
                if assignment.compound.is_some() {
                    for target in &assignment.targets {
                        if let crate::ScalarPlace::Name { name, .. } = &target.place {
                            bindings.remove(name);
                        }
                    }
                    continue;
                }
                if assignment.targets.len() == 1 {
                    bindings.insert(assignment.target.clone(), assignment.value.clone());
                }
                for (target, value) in assignment.targets.iter().zip(&assignment.values) {
                    if let crate::ScalarPlace::Name { name, .. } = &target.place {
                        bindings.insert(name.clone(), value.clone());
                    }
                }
            }
            ScalarBlockItem::Expression(expression) => {
                extend_return_bindings_from_expression(&mut bindings, expression);
            }
        }
    }
    bindings
}

fn extend_return_bindings_from_expression(
    bindings: &mut BTreeMap<String, ScalarExpression>,
    expression: &ScalarExpression,
) {
    match expression {
        ScalarExpression::GeneratedArray { factory, count, .. } => {
            extend_return_bindings_from_expression(bindings, factory);
            extend_return_bindings_from_expression(bindings, count);
        }
        ScalarExpression::IndexedCall { arguments, .. } => {
            for arg in arguments { extend_return_bindings_from_expression(bindings, arg); }
        }
        ScalarExpression::CallableLiteral(_) => {}
        ScalarExpression::Match { arms, .. } => {
            for arm in arms { bindings.extend(return_bindings(&arm.body)); }
        }
        ScalarExpression::EnumConstructor { arguments, .. } => {
            for argument in arguments { extend_return_bindings_from_expression(bindings, argument); }
        }
        ScalarExpression::Assignment(assignment) => {
            for value in &assignment.values {
                extend_return_bindings_from_expression(bindings, value);
            }
        }
        ScalarExpression::Block(block) => bindings.extend(return_bindings(block)),
        ScalarExpression::If {
            then_branch,
            else_branch,
            ..
        } => {
            bindings.extend(return_bindings(then_branch));
            bindings.extend(return_bindings(else_branch));
        }
        ScalarExpression::UnitIf { then_branch, .. } => {
            bindings.extend(return_bindings(then_branch));
        }
        ScalarExpression::Name { .. }
        | ScalarExpression::Member { .. }
        | ScalarExpression::Integer { .. }
        | ScalarExpression::InvalidInteger { .. }
        | ScalarExpression::Float { .. }
        | ScalarExpression::InvalidFloat { .. }
        | ScalarExpression::Boolean { .. }
        | ScalarExpression::Char { .. }
        | ScalarExpression::Utf8 { .. }
        | ScalarExpression::RawAddress { .. }
        | ScalarExpression::CheckedAddress { .. }
        | ScalarExpression::Dereference { .. }
        | ScalarExpression::IndexedRead { .. }
        | ScalarExpression::ValueField { .. }
        | ScalarExpression::StructLiteral { .. }
        | ScalarExpression::ArrayLiteral { .. }
        | ScalarExpression::Binary { .. }
        | ScalarExpression::Unary { .. }
        | ScalarExpression::Call { .. } => {}
    }
}

fn escaped_runtime_array_owners(
    expression: &ScalarExpression,
    bindings: &BTreeMap<String, ScalarExpression>,
    visited: &mut BTreeSet<String>,
) -> BTreeSet<String> {
    match expression {
        ScalarExpression::GeneratedArray { .. } | ScalarExpression::IndexedCall { .. } => BTreeSet::new(),
        ScalarExpression::CallableLiteral(_) => BTreeSet::new(),
        ScalarExpression::Match { arms, .. } => arms.iter()
            .flat_map(|arm| escaped_runtime_array_owners_in_block(&arm.body, bindings, visited)).collect(),
        ScalarExpression::EnumConstructor { arguments, .. } => arguments.iter()
            .flat_map(|argument| escaped_runtime_array_owners(argument, bindings, visited)).collect(),
        ScalarExpression::Assignment(assignment) => assignment.targets.iter()
            .flat_map(|target| escaped_runtime_array_owners_in_place(&target.place, bindings, visited))
            .collect(),
        ScalarExpression::Name { name, .. } => {
            if !visited.insert(name.clone()) {
                return BTreeSet::new();
            }
            let owners = match bindings.get(name) {
                Some(value) => escaped_runtime_array_owners(value, bindings, visited),
                None => BTreeSet::new(),
            };
            visited.remove(name);
            owners
        }
        ScalarExpression::RawAddress { place, .. }
        | ScalarExpression::CheckedAddress { place, .. } => {
            escaped_runtime_array_owners_in_place(place, bindings, visited)
        }
        ScalarExpression::StructLiteral { fields, .. } => {
            fields.iter().fold(BTreeSet::new(), |mut owners, field| {
                owners.extend(escaped_runtime_array_owners(
                    &field.value,
                    bindings,
                    visited,
                ));
                owners
            })
        }
        ScalarExpression::ArrayLiteral { elements, .. } => {
            elements
                .iter()
                .fold(BTreeSet::new(), |mut owners, element| {
                    owners.extend(escaped_runtime_array_owners(element, bindings, visited));
                    owners
                })
        }
        ScalarExpression::If {
            then_branch,
            else_branch,
            ..
        } => {
            let mut owners = escaped_runtime_array_owners_in_block(then_branch, bindings, visited);
            owners.extend(escaped_runtime_array_owners_in_block(
                else_branch,
                bindings,
                visited,
            ));
            owners
        }
        ScalarExpression::Block(block) => {
            escaped_runtime_array_owners_in_block(block, bindings, visited)
        }
        ScalarExpression::Dereference { place, .. }
        | ScalarExpression::IndexedRead { place, .. } => {
            escaped_runtime_array_owners_in_place(place, bindings, visited)
        }
        ScalarExpression::Member { .. }
        | ScalarExpression::Integer { .. }
        | ScalarExpression::InvalidInteger { .. }
        | ScalarExpression::Float { .. }
        | ScalarExpression::InvalidFloat { .. }
        | ScalarExpression::Boolean { .. }
        | ScalarExpression::Char { .. }
        | ScalarExpression::Utf8 { .. }
        | ScalarExpression::Binary { .. }
        | ScalarExpression::Unary { .. }
        | ScalarExpression::Call { .. }
        | ScalarExpression::ValueField { .. }
        | ScalarExpression::UnitIf { .. } => BTreeSet::new(),
    }
}

fn escaped_runtime_array_owners_in_place(
    place: &crate::ScalarPlace,
    bindings: &BTreeMap<String, ScalarExpression>,
    visited: &mut BTreeSet<String>,
) -> BTreeSet<String> {
    match place {
        crate::ScalarPlace::Name { name, .. } => {
            let mut owners = BTreeSet::from([name.clone()]);
            if let Some(value) = bindings.get(name) {
                owners.extend(escaped_runtime_array_owners(value, bindings, visited));
            }
            owners
        }
        crate::ScalarPlace::Field { base, .. } | crate::ScalarPlace::Index { base, .. } => {
            escaped_runtime_array_owners_in_place(base, bindings, visited)
        }
        crate::ScalarPlace::Dereference { pointer, .. } => {
            escaped_runtime_array_owners(pointer, bindings, visited)
        }
    }
}

fn escaped_runtime_array_owners_in_block(
    block: &ScalarBlock,
    bindings: &BTreeMap<String, ScalarExpression>,
    visited: &mut BTreeSet<String>,
) -> BTreeSet<String> {
    let mut local_bindings = bindings.clone();
    local_bindings.extend(return_bindings(block));
    block
        .final_output_values
        .iter()
        .fold(BTreeSet::new(), |mut owners, output| {
            owners.extend(escaped_runtime_array_owners(
                &output.value,
                &local_bindings,
                visited,
            ));
            owners
        })
}

pub(super) fn emit_runtime_array_allocation<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    element: &ScalarType,
    length: inkwell::values::IntValue<'ctx>,
) -> Result<PointerValue<'ctx>, String> {
    emit_physical_backing(context, state, element, length, None, AllocationFailure::Panic).map(|storage| storage.pointer)
}

/// The qualifier is resolved in the binding's lexical environment. Capture a
/// slot (not a copied allocator value) before evaluating the initializer, so
/// branch-local shadowing cannot change the designated owner. Callback loads
/// still occur only at the reached physical allocation.
#[derive(Clone, Copy)]
pub(super) struct ArrayAllocatorSelection<'ctx> {
    slot: PointerValue<'ctx>,
    alloc_offset: u64,
    release_offset: u64,
    borrowed: bool,
    region_only: bool,
    initializer_root: bool,
}

impl<'ctx> ArrayAllocatorSelection<'ctx> {
    pub(super) fn region_owner(self) -> Option<PointerValue<'ctx>> {
        self.region_only.then_some(self.slot)
    }
}

pub(super) fn select_array_allocator<'ctx>(
    state: &EmitState<'ctx, '_>,
    qualifier: Option<&ScalarExpression>,
) -> Result<Option<ArrayAllocatorSelection<'ctx>>, String> {
    let Some(qualifier) = qualifier else { return Ok(None) };
    let ScalarExpression::Name { name, .. } = qualifier else {
        return Err("allocator qualifier lost its authored binding".into());
    };
    let (slot, ty) = state.storage.get(name).cloned()
        .or_else(|| state.globals.get(name).map(|(global, ty)| (global.as_pointer_value(), ty.clone())))
        .ok_or_else(|| format!("missing checked allocator instance {name}"))?;
    let borrowed = matches!(ty, ScalarType::CheckedReference { .. });
    let (slot, ty) = if let ScalarType::CheckedReference { inner, .. } = ty {
        let address = state.builder.build_load(slot.get_type(), slot, "borrowed_allocator_instance")
            .map_err(builder_error)?.into_pointer_value();
        (address, *inner)
    } else { (slot, ty) };
    let ScalarType::Struct(id) = ty else {
        return Err("checked allocator instance lost its structure type".into());
    };
    let record = structure(state.structs, id)?;
    let protocol = crate::scalar::allocator_protocol(record)
        .ok_or("missing allocator protocol after type checking")?;
    let offset = |field: &crate::ScalarStructField| {
        state.layouts.field(&field.id).and_then(|layout| layout.offset)
            .ok_or_else(|| format!("missing checked allocator field layout: {}", field.name))
    };
    let (release, region_only) = match protocol.release {
        crate::scalar::AllocatorReleaseMode::Individual(field) => (field, false),
        crate::scalar::AllocatorReleaseMode::Region(field) => (field, true),
    };
    Ok(Some(ArrayAllocatorSelection { slot, alloc_offset: offset(protocol.allocate)?,
        release_offset: offset(release)?, region_only, borrowed,
        initializer_root: state.initializer_nodes.is_some_and(|nodes| nodes.is_module_root_allocator(qualifier)),
    }))

}

pub(super) fn associate_regional_storage<'ctx>(
    state: &mut EmitState<'ctx, '_>,
    slot: PointerValue<'ctx>,
    ty: &ScalarType,
    allocator: Option<&ScalarExpression>,
) -> Result<(), String> {
    if let Some(selection) = select_array_allocator(state, allocator)?.filter(|selection| selection.region_only) {
        state.storage.region_members.push((slot, selection.slot, ty.clone()));
    }
    Ok(())
}

/// Run typed destructors while the region backing remains accessible. A
/// region member has no individual backing-deallocation entry.
pub(super) fn finish_region_members<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    owner: PointerValue<'ctx>,
) -> Result<(), String> {
    let origin = state.storage.region_origin(owner);
    let members = state.storage.region_members.iter().rev()
        .filter(|(_, region, _)| state.storage.region_origin(*region) == origin).cloned().collect::<Vec<_>>();
    for (slot, _, ty) in members {
        if let Some((allocation, live)) = state.storage.named_object_owners.get(&slot).copied() {
            allocation.finish(context, state, live, &ty)?;
        } else {
            runtime_array::drop_inline_owners(context, state, slot, &ty)?;
        }
    }
    let subplaces = state.storage.region_subplaces.iter().rev()
        .filter(|(_, _, region, _)| state.storage.region_origin(*region) == origin).cloned().collect::<Vec<_>>();
    for (root, offset, _, ty) in subplaces {
        let field = memory::byte_layout_field_pointer(context, state, root, offset, "region_member_field")?;
        runtime_array::drop_inline_owners(context, state, field, &ty)?;
    }
    Ok(())
}

pub(super) fn emit_array_binding_backing<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    element: &ScalarType,
    length: inkwell::values::IntValue<'ctx>,
    qualifier: Option<ArrayAllocatorSelection<'ctx>>,
) -> Result<(PointerValue<'ctx>, inkwell::values::StructValue<'ctx>), String> {
    describe_array_attempt(context, state, element, length, qualifier, AllocationFailure::Panic)
        .map(|row| (row.data, row.descriptor))
}

/// Only explicit fallible materialization uses this path. It creates no
/// owning receipt when allocation fails, including before the call on
/// an extent overflow. The caller still controls initializer evaluation.
pub(super) fn emit_fallible_array_backing<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    element: &ScalarType,
    length: inkwell::values::IntValue<'ctx>,
    qualifier: Option<ArrayAllocatorSelection<'ctx>>,
) -> Result<ArrayMaterialization<'ctx>, String> {
    describe_array_attempt(context, state, element, length, qualifier, AllocationFailure::Nullable)
}

pub(super) struct ArrayMaterialization<'ctx> {
    pub(super) data: PointerValue<'ctx>,
    pub(super) descriptor: StructValue<'ctx>,
    pub(super) present: inkwell::values::IntValue<'ctx>,
    pub(super) live_extent: inkwell::values::IntValue<'ctx>,
}

#[derive(Clone, Copy)]
enum AllocationFailure { Panic, Nullable }

fn describe_array_attempt<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    element: &ScalarType,
    length: inkwell::values::IntValue<'ctx>,
    qualifier: Option<ArrayAllocatorSelection<'ctx>>,
    failure: AllocationFailure,
) -> Result<ArrayMaterialization<'ctx>, String> {
    let PhysicalBacking { pointer, release, present } =
        emit_physical_backing(context, state, element, length, qualifier, failure)?;
    let length = if matches!(failure, AllocationFailure::Nullable) {
        state.builder.build_select(present, length, context.i64_type().const_zero(), "array_length_or_zero")
            .map_err(builder_error)?.into_int_value()
    } else {
        length
    };
    let descriptor = runtime_array::descriptor(context, state.builder, pointer, length)?;
    let descriptor = match release {
        Some(release) => runtime_array::with_release(state.builder, descriptor, release)?,
        None => descriptor,
    };
    Ok(ArrayMaterialization { data: pointer, descriptor, present, live_extent: length })
}

/// A materialized nominal object has one physical element, but no runtime
/// array descriptor. Keep its exact release callback separate from its value.
#[derive(Clone, Copy)]
pub(super) struct NamedObjectStorage<'ctx> {
    pub(super) pointer: PointerValue<'ctx>,
    pub(super) release: runtime_array::AllocatorRelease<'ctx>,
}

impl<'ctx> NamedObjectStorage<'ctx> {
    pub(super) fn live_flag(
        self, context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
        present: inkwell::values::IntValue<'ctx>,
    ) -> Result<PointerValue<'ctx>, String> {
        let flag = entry_alloca(state, context.bool_type().into(), "object_release_live")?;
        state.builder.build_store(flag, present).map_err(builder_error)?;
        Ok(flag)
    }

    /// A caller may retire this owner earlier with core.free. Scope cleanup
    /// uses the same flag, so distinct runtime paths do not retire it twice.
    pub(super) fn finish(
        self, context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
        flag: PointerValue<'ctx>, ty: &ScalarType,
    ) -> Result<(), String> {
        let function = state.builder.get_insert_block().and_then(|block| block.get_parent())
            .ok_or("owning object outside function")?;
        let release = context.append_basic_block(function, "object_release");
        let resume = context.append_basic_block(function, "object_release_done");
        let active = state.builder.build_load(context.bool_type(), flag, "object_still_owned")
            .map_err(builder_error)?.into_int_value();
        state.builder.build_conditional_branch(active, release, resume).map_err(builder_error)?;
        state.builder.position_at_end(release);
        self.retire_live(context, state, flag, ty)?;
        state.builder.build_unconditional_branch(resume).map_err(builder_error)?;
        state.builder.position_at_end(resume);
        Ok(())
    }

    /// Emit the physical action after ownership was already selected.
    /// The release callback belongs to the stored allocation, not its
    /// latest lexical receiver. Do not add a second presence test here.
    pub(super) fn retire_live(
        self, context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
        flag: PointerValue<'ctx>, ty: &ScalarType,
    ) -> Result<(), String> {
        runtime_array::drop_inline_owners(context, state, self.pointer, ty)?;
        runtime_array::call_captured_release(context, state, self.pointer, self.release)?;
        state.builder.build_store(flag, context.bool_type().const_zero()).map_err(builder_error)?;
        Ok(())
    }
}


/// Module-owned objects outlive the initializer's lexical frame in exported
/// programs. Keep their actual deallocator in storage with the same lifetime
/// as the public address, not in initializer-only temporary LLVM values.
fn module_nominal_release_slot<'ctx>(
    context: &'ctx Context, module: &Module<'ctx>, anchor: GlobalValue<'ctx>,
) -> Result<(GlobalValue<'ctx>, StructType<'ctx>), String> {
    let owner = anchor.get_name().to_str().map_err(|_| "module object symbol is not UTF-8")?;
    let name = format!("__wosy.module.release.{owner}");
    let pointer = context.ptr_type(AddressSpace::default());
    let ty = context.struct_type(&[pointer.into(), pointer.into(), pointer.into()], false);
    let global = module.get_global(&name).unwrap_or_else(|| {
        let global = module.add_global(ty, None, &name);
        global.set_linkage(Linkage::Private);
        global.set_initializer(&ty.const_zero());
        global
    });
    Ok((global, ty))
}

pub(super) fn store_module_nominal_release<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, anchor: GlobalValue<'ctx>,
    release: runtime_array::AllocatorRelease<'ctx>,
) -> Result<(), String> {
    let (slot, ty) = module_nominal_release_slot(context, state.module, anchor)?;
    let mut record = ty.const_zero();
    for (i, pointer) in [release.code, release.environment, release.drop_view].into_iter().enumerate() {
        record = state.builder.build_insert_value(record, pointer, i as u32, "module_owner_field")
            .map_err(builder_error)?.into_struct_value();
    }
    state.builder.build_store(slot.as_pointer_value(), record).map_err(builder_error)?;
    Ok(())
}

pub(super) fn finish_module_nominal<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, anchor: GlobalValue<'ctx>, ty: &ScalarType,
) -> Result<(), String> {
    let (slot, receipt_type) = module_nominal_release_slot(context, state.module, anchor)?;
    let function = state.builder.get_insert_block().and_then(|block| block.get_parent())
        .ok_or("module object retirement outside a function")?;
    let retire = context.append_basic_block(function, "module_owner_retire");
    let resume = context.append_basic_block(function, "module_owner_done");
    let anchor = anchor.as_pointer_value();
    let backing = state.builder.build_load(anchor.get_type(), anchor, "module_owner_backing")
        .map_err(builder_error)?.into_pointer_value();
    let present = state.builder.build_is_not_null(backing, "module_owner_present")
        .map_err(builder_error)?;
    state.builder.build_conditional_branch(present, retire, resume).map_err(builder_error)?;
    state.builder.position_at_end(retire);
    let record = state.builder.build_load(receipt_type, slot.as_pointer_value(), "module_owner_receipt")
        .map_err(builder_error)?.into_struct_value();
    let item = |index| state.builder.build_extract_value(record, index, "module_owner_load")
        .map_err(builder_error).map(|value| value.into_pointer_value());
    let release = runtime_array::AllocatorRelease {
        code: item(0)?, environment: item(1)?, drop_view: item(2)?,
    };
    // Clear the published anchor before invoking user code during retirement.
    state.builder.build_store(anchor, backing.get_type().const_null()).map_err(builder_error)?;
    state.builder.build_store(slot.as_pointer_value(), receipt_type.const_zero()).map_err(builder_error)?;
    runtime_array::drop_inline_owners(context, state, backing, ty)?;
    runtime_array::call_captured_release(context, state, backing, release)?;
    state.builder.build_unconditional_branch(resume).map_err(builder_error)?;
    state.builder.position_at_end(resume);
    Ok(())
}

fn default_object_release<'ctx>(context: &'ctx Context, state: &EmitState<'ctx, '_>)
    -> Result<runtime_array::AllocatorRelease<'ctx>, String>
{
    declare_core_runtime(context, state.module);
    let pointer = context.ptr_type(AddressSpace::default());
    let callback = |name: &str, parameters: &[BasicMetadataTypeEnum<'ctx>], free_storage: bool| {
        if let Some(found) = state.module.get_function(name) { return Ok::<_, String>(found); }
        let routine = state.module.add_function(name, context.void_type().fn_type(parameters, false), Some(Linkage::Internal));
        let builder = context.create_builder();
        builder.position_at_end(context.append_basic_block(routine, "entry"));
        if free_storage {
            let free = state.module.get_function(CORE_FREE_SYMBOL).ok_or("missing default object release")?;
            let address = routine.get_first_param().ok_or("default release has no backing operand")?;
            builder.build_call(free, &[address.into()], "").map_err(builder_error)?;
        }
        builder.build_return(None).map_err(builder_error)?;
        Ok(routine)
    };
    let release = callback("__wosy_retire_default_materialized_object", &[pointer.into(), pointer.into()], true)?;
    let view = callback("__wosy_default_object_has_no_retained_view", &[pointer.into()], false)?;
    Ok(runtime_array::AllocatorRelease {
        code: release.as_global_value().as_pointer_value(),
        environment: pointer.const_null(),
        drop_view: view.as_global_value().as_pointer_value(),
    })
}

pub(super) fn materialize_named_object<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    ty: &ScalarType,
    selection: Option<ArrayAllocatorSelection<'ctx>>,
    fallible: bool,
) -> Result<(NamedObjectStorage<'ctx>, inkwell::values::IntValue<'ctx>), String> {
    let mode = if fallible { AllocationFailure::Nullable } else { AllocationFailure::Panic };
    let PhysicalBacking { pointer, release, present } = emit_physical_backing(
        context, state, ty, context.i64_type().const_int(1, false), selection, mode,
    )?;
    let release = match (selection, release) {
        (Some(_), Some(release)) => release,
        (None, None) => default_object_release(context, state)?,
        _ => return Err("physical materialization lost its validated release contract".into()),
    };
    Ok((NamedObjectStorage { pointer, release }, present))
}

/// The storage and its liveness come from the same allocation.
#[derive(Clone, Copy)]
pub(super) struct MaterializedNamedBinding<'ctx> {
    pub(super) storage: NamedObjectStorage<'ctx>,
    pub(super) live: PointerValue<'ctx>,
    pub(super) captured_allocator: bool,
}

/// Install a record in the selected physical storage only after allocation
/// succeeds. Passing the final place to the literal lowering leaves the
/// record's fields in that storage, not in a temporary copied into it.
pub(super) fn install_materialized_binding<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    receiver: &crate::ScalarOutputReceiver,
    value: &ScalarExpression,
    path: super::expression::ExpressionPath<'_>,
    fallible: bool,
) -> Result<MaterializedNamedBinding<'ctx>, String> {
    let selection = select_array_allocator(state, receiver.allocator.as_ref())?;
    let captured_allocator = selection.is_some();
    let (storage, present) = materialize_named_object(context, state, &receiver.ty, selection, fallible)?;
    let live = storage.live_flag(context, state, present)?;
    let initialize = |state: &mut EmitState<'ctx, 'module>| -> Result<(), String> {
        if let ScalarExpression::StructLiteral { fields, .. } = value {
            return memory::emit_struct_literal_at(context, state, &receiver.ty, fields, path, storage.pointer);
        }
        if let (ScalarType::Array { element, length, .. }, ScalarExpression::ArrayLiteral { elements, .. }) =
            (&receiver.ty, value)
        {
            if *length != elements.len() as u64 { return Err("materialized fixed array length mismatch".into()); }
            return memory::initialize_runtime_array_literal(context, state, storage.pointer, element, elements, path);
        }
        if let (ScalarType::Array { .. }, ScalarExpression::GeneratedArray { factory, count, span }) =
            (&receiver.ty, value)
        {
            return memory::emit_generated_array_at(context, state, &receiver.ty, factory, count, *span, path, storage.pointer);
        }
        let contents = match path {
            super::expression::ExpressionPath::Single =>
                super::emit_typed_expression(context, state, value, &receiver.ty)?,
            super::expression::ExpressionPath::Project { module, modules } =>
                super::emit_project_typed_expression(context, state, value, &receiver.ty, module, modules)?,
        };
        memory::store_value(context, state, storage.pointer, &receiver.ty, contents)
    };
    if fallible {
        let function = state.builder.get_insert_block().and_then(|block| block.get_parent())
            .ok_or("record initializer outside a function")?;
        let write = context.append_basic_block(function, "object_initialize");
        let resume = context.append_basic_block(function, "object_attempt_done");
        state.builder.build_conditional_branch(present, write, resume).map_err(builder_error)?;
        state.builder.position_at_end(write);
        initialize(state)?;
        state.builder.build_unconditional_branch(resume).map_err(builder_error)?;
        state.builder.position_at_end(resume);
    } else {
        initialize(state)?;
    }
    state.storage.insert_with_token(receiver.name.clone(), (storage.pointer, receiver.ty.clone()),
        Some(receiver.name_span));
    state.storage.named_object_owners.insert(storage.pointer, (storage, live));
    associate_regional_storage(state, storage.pointer, &receiver.ty, receiver.allocator.as_ref())?;
    Ok(MaterializedNamedBinding { storage, live, captured_allocator })
}

/// Preserve the success of the allocator's actual branch. An array
/// descriptor or owner receipt can reuse it without re-testing storage.
struct PhysicalBacking<'ctx> {
    pointer: PointerValue<'ctx>,
    release: Option<runtime_array::AllocatorRelease<'ctx>>,
    present: inkwell::values::IntValue<'ctx>,
}

fn emit_physical_backing<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    element: &ScalarType,
    length: inkwell::values::IntValue<'ctx>,
    qualifier: Option<ArrayAllocatorSelection<'ctx>>,
    failure: AllocationFailure,
) -> Result<PhysicalBacking<'ctx>, String> {
    declare_core_runtime(context, state.module);
    let (element_size, alignment) = allocation_layout(element, state.layouts, state.target_layout)?;
    let function = state
        .builder
        .get_insert_block()
        .and_then(|block| block.get_parent())
        .ok_or_else(|| "runtime allocation has no containing function".to_owned())?;
    let failure_block = context.append_basic_block(function, match failure {
        AllocationFailure::Panic => "allocation_panic",
        AllocationFailure::Nullable => "allocation_empty",
    });
    let integer = context.i64_type();
    let size = match element_size {
        0 => integer.const_zero(),
        1 => length,
        _ => {
            let limit = u64::MAX / element_size;
            if !length
                .get_zero_extended_constant()
                .is_some_and(|constant| constant <= limit)
            {
                let overflow = state
                    .builder
                    .build_int_compare(
                        IntPredicate::UGT,
                        length,
                        integer.const_int(limit, false),
                        "allocation_size_overflow",
                    )
                    .map_err(builder_error)?;
                let allocate = context.append_basic_block(function, "allocation_size_valid");
                state
                    .builder
                    .build_conditional_branch(overflow, failure_block, allocate)
                    .map_err(builder_error)?;
                state.builder.position_at_end(allocate);
            }
            state
                .builder
                .build_int_nuw_mul(
                    length,
                    integer.const_int(element_size, false),
                    "allocation_size",
                )
                .map_err(builder_error)?
        }
    };
    let align = integer.const_int(alignment, false);
    let (allocation, release) = match qualifier {
        Some(selection) => {
            if selection.region_only && state.body_call_nodes.is_none() && !selection.initializer_root {
                return Err("regional allocation has no validated owner in initialization flow".into());
            }
            if selection.borrowed {
                emit_checked_access_call(state, CHECKED_NON_NULL,
                    &[selection.slot.into()], &[selection.slot.get_type().into()])?;
            }
            let slot = memory::byte_layout_field_pointer(context, state, selection.slot, selection.alloc_offset, "alloc")?;
            let (entry, environment) = load_allocator_field(context, state, slot)?;
            let free_slot = memory::byte_layout_field_pointer(context, state, selection.slot,
                selection.release_offset, if selection.region_only { "free_all" } else { "free" })?;
            let (selected_release, free_env) = load_allocator_field(context, state, free_slot)?;
            let free_code = if selection.region_only {
                // A live callback view with no individual deallocation entry
                // is a region member, distinct from a standard allocation.
                selected_release.get_type().const_null()
            } else {
                selected_release
            };
            let runtime = closure_runtime::CaptureRuntime::link(context, state.module)?;
            let alloc_root = runtime.retain_selected_view(state.builder, environment)?;
            // Snapshot the owner callback before running user code. Allocation
            // may modify the ordinary source instance or outlive its binding.
            let _allocation_release_root = runtime.retain_selected_view(state.builder, free_env)?;
            let drop_view = allocator_drop_view(context, state, &runtime)?
                .as_global_value().as_pointer_value();
            let pointer = context.ptr_type(AddressSpace::default());
            let signature = pointer.fn_type(&[integer.into(), integer.into(), pointer.into()], false);
            let allocation = state.builder.build_indirect_call(
                signature, entry, &[size.into(), align.into(), environment.into()], "allocation_instance",
            ).map_err(builder_error)?.try_as_basic_value().basic()
                .ok_or("allocator instance returned no pointer")?.into_pointer_value();
            runtime.release_selected_view(state.builder, alloc_root)?;
            (allocation, Some(runtime_array::AllocatorRelease { code: free_code, environment: free_env, drop_view }))
        }
        None => {
            let allocator = state.module.get_function(CORE_ALLOC_SYMBOL)
                .ok_or("missing standard allocation operation")?;
            let allocation = state.builder.build_call(allocator, &[size.into(), align.into()], "allocation")
                .map_err(builder_error)?.try_as_basic_value().basic()
                .ok_or("standard allocator returned no pointer")?.into_pointer_value();
            (allocation, None)
        }
    };
    let failed = state
        .builder
        .build_is_null(allocation, "allocation_failed")
        .map_err(builder_error)?;
    if matches!(failure, AllocationFailure::Nullable) {
        let success = context.append_basic_block(function, "allocation_materialized");
        let end = context.append_basic_block(function, "allocation_result");
        let empty = if let Some(policy) = release {
            // The allocator could change the selected instance while executing.
            // We retain its exact free view before the call and relinquish that
            // hold if the attempted allocation has no backing to own.
            let cleanup = context.append_basic_block(function, "allocation_drop_unowned_view");
            state.builder.build_conditional_branch(failed, cleanup, success).map_err(builder_error)?;
            state.builder.position_at_end(cleanup);
            let pointer = context.ptr_type(AddressSpace::default());
            let drop_signature = context.void_type().fn_type(&[pointer.into()], false);
            state.builder.build_indirect_call(drop_signature, policy.drop_view,
                &[policy.environment.into()], "").map_err(builder_error)?;
            state.builder.build_unconditional_branch(failure_block).map_err(builder_error)?;
            failure_block
        } else {
            state.builder.build_conditional_branch(failed, failure_block, success).map_err(builder_error)?;
            failure_block
        };
        state.builder.position_at_end(success);
        state.builder.build_unconditional_branch(end).map_err(builder_error)?;
        state.builder.position_at_end(empty);
        state.builder.build_unconditional_branch(end).map_err(builder_error)?;
        state.builder.position_at_end(end);
        let pointer = context.ptr_type(AddressSpace::default());
        let absent = pointer.const_null();
        let merge = |value: PointerValue<'ctx>, name| {
            let phi = state.builder.build_phi(pointer, name).map_err(builder_error)?;
            phi.add_incoming(&[(&value, success), (&absent, empty)]);
            Ok::<_, String>(phi.as_basic_value().into_pointer_value())
        };
        let result = merge(allocation, "array_data_or_null")?;
        let release = if let Some(policy) = release {
            Some(runtime_array::AllocatorRelease {
                code: merge(policy.code, "array_free_or_null")?,
                environment: merge(policy.environment, "array_free_view_or_null")?,
                drop_view: merge(policy.drop_view, "array_drop_or_null")?,
            })
        } else { None };
        // Size failure can enter the empty arm before any allocator
        // call or null comparison. Merge the actual arm, not that test.
        let boolean = context.bool_type();
        let present = state.builder.build_phi(boolean, "allocation_present").map_err(builder_error)?;
        present.add_incoming(&[(&boolean.const_all_ones(), success), (&boolean.const_zero(), empty)]);
        return Ok(PhysicalBacking { pointer: result, release, present: present.as_basic_value().into_int_value() });
    }
    let continue_block = context.append_basic_block(function, "allocation_continue");
    state
        .builder
        .build_conditional_branch(failed, failure_block, continue_block)
        .map_err(builder_error)?;
    state.builder.position_at_end(failure_block);
    let panic = state
        .module
        .get_function(CORE_SYSTEM_PANIC_SYMBOL)
        .ok_or_else(|| "core system-panic runtime declaration is missing".to_owned())?;
    state
        .builder
        .build_call(panic, &[], "system_panic")
        .map_err(builder_error)?;
    state.builder.build_unreachable().map_err(builder_error)?;
    state.builder.position_at_end(continue_block);
    Ok(PhysicalBacking { pointer: allocation, release, present: context.bool_type().const_all_ones() })
}

// A receipt carries the release operation of its owning view. This is
// declared only when real custom allocation exists; generic array release
// does not drag in the closure runtime for standard-only programs.
fn allocator_drop_view<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    runtime: &closure_runtime::CaptureRuntime<'ctx>,
) -> Result<FunctionValue<'ctx>, String> {
    const SYMBOL: &str = "__wosy_allocator_drop_owned_view";
    if let Some(function) = state.module.get_function(SYMBOL) {
        return Ok(function);
    }
    let pointer = context.ptr_type(AddressSpace::default());
    let signature = context.void_type().fn_type(&[pointer.into()], false);
    let function = state.module.add_function(SYMBOL, signature, Some(inkwell::module::Linkage::Internal));
    let block = context.append_basic_block(function, "entry");
    let builder = context.create_builder();
    builder.position_at_end(block);
    let view = function.get_first_param().ok_or("allocator drop lacks selected view")?;
    let root = builder.build_call(runtime.view_owner, &[view.into()], "view_owner")
        .map_err(builder_error)?.try_as_basic_value().basic()
        .ok_or("allocator drop did not resolve its retained view owner")?;
    builder.build_call(runtime.release, &[root.into()], "").map_err(builder_error)?;
    builder.build_return(None).map_err(builder_error)?;
    Ok(function)
}

fn load_allocator_field<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    slot: PointerValue<'ctx>,
) -> Result<(PointerValue<'ctx>, PointerValue<'ctx>), String> {
    let descriptor = state.builder.build_load(memory::callable_descriptor_type(context), slot, "allocator_callable")
        .map_err(builder_error)?.into_struct_value();
    let code = state.builder.build_extract_value(descriptor, 0, "allocator_code")
        .map_err(builder_error)?.into_pointer_value();
    let environment = state.builder.build_extract_value(descriptor, 1, "allocator_context")
        .map_err(builder_error)?.into_pointer_value();
    Ok((code, environment))
}

pub(super) fn binding_receivers(binding: &crate::ScalarBinding) -> Vec<(String, ScalarType)> {
    if binding.receivers.is_empty() {
        vec![(binding.name.clone(), binding.declared_type.clone())]
    } else {
        binding
            .receivers
            .iter()
            .map(|receiver| (receiver.name.clone(), receiver.ty.clone()))
            .collect()
    }
}
