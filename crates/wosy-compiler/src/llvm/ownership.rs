use super::*;
use crate::scalar::{CfgPointId, ReferenceBindingId, ReferenceFlowPoint};
use wosy_syntax::ByteSpan;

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
    parameters: &[String],
) -> Result<(BTreeSet<usize>, ReturnBranches), String> {
    let projected = matches!(signature, ScalarType::Callable { outputs, .. }
        if outputs.outputs.len() > 1)
        && projected_return_arms(body).is_some();
    let mut result = BTreeSet::new();
    let mut external_outputs = BTreeSet::new();
    let mut necessarily_branched = BTreeSet::new();
    let mut projected_returns = BTreeMap::new();
    let mut branches = BTreeMap::new();
    let mut named_external_joins = Vec::new();
    let mut dynamic_count = 0;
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
        let mut external_fresh = false;
        let mut borrowed = false;
        for origin in origins {
            match &reference_cfg.facts[origin.0] {
                ReferenceOrigin::Fresh { allocation, .. }
                    if allocation.function_span == span
                        && allocation.source == point.source_span.source =>
                {
                    local = true
                }
                ReferenceOrigin::Fresh { .. } => external_fresh = true,
                ReferenceOrigin::BorrowedFrom { .. } | ReferenceOrigin::ModuleStorage { .. } => borrowed = true,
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
        if external_fresh || borrowed {
            external_outputs.insert(output);
        }
        dynamic_count += usize::from((local || external_fresh) && borrowed || local && external_fresh);
        // A named result joining a forwarded allocation and a borrowed
        // address already has an ABI owner slot. Its lexical slot must track
        // assignments just like a local-allocation/borrowed join.
        if external_fresh && borrowed && !local && !projected {
            if let Some((expression, metadata)) = body.final_expression(output) {
                let read = &reference_cfg.points[value_point.0];
                if let (
                    ScalarExpression::Name { name, .. },
                    CfgPointKind::Read { binding },
                ) = (expression, &read.kind) {
                    if body.span == binding.block_span
                        && binding.function_span == span
                        && binding.source == point.source_span.source
                        && binding.kind == ReferenceBindingKind::Declared
                        && read.source_span.range == metadata.span
                        && read.possible_origins.as_ref() == Some(origins)
                    {
                        named_external_joins.push((output, name, binding));
                    }
                }
            }
        }
        if projected {
            projected_returns.insert(output, (point.id, value_point));
        }
        let qualified = origins.iter().any(|origin| matches!(&reference_cfg.facts[origin.0],
            ReferenceOrigin::Fresh { loan, .. }
                if reference_cfg.nominal_qualified_owners.contains(&loan.origin_place.binding)));
        if qualified && (projected || body.final_expression(output).is_some_and(|(value, _)|
            return_if_arms(value).is_some()))
        {
            necessarily_branched.insert(output);
        }
    }
    if !named_external_joins.is_empty() {
        let names = exact_null_root_owner_names(body, span, parameters, reference_cfg);
        let mut seen = BTreeSet::new();
        // Branch materialization handles this whole sidecar cohort. Do not
        // suppress legacy forwarding for an unhandled member, or write two
        // dynamic slots from one current owner.
        if named_external_joins.len() == dynamic_count
            && named_external_joins.iter().all(|(_, name, binding)| {
                names.get(*name) == Some(binding) && seen.insert(*binding)
            })
        {
            let selected = branches.entry((body.span.start, body.span.end))
                .or_insert_with(ReturnBranch::default);
            for (output, name, _) in named_external_joins {
                selected.covered.insert(output);
                selected.joined.insert(output, name.clone());
            }
        }
    }
    let mixed = result
        .intersection(&external_outputs)
        .copied().chain(necessarily_branched)
        .collect::<BTreeSet<_>>();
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
        let (final_output, _) = body.final_expression(*output)
            .ok_or_else(|| format!("missing return output {output}"))?;
        record_return_branches(
            span,
            body,
            reference_cfg,
            final_output,
            *output,
            &mut branches,
        )?;
    }
    result.retain(|output| !mixed.contains(output));
    Ok((result, branches))
}

/// The existing storage/assignment state is keyed by spelling. Only admit
/// exact root bindings here if no nested declaration can shadow them, the
/// spelling is unique among root declarations/parameters, and the checked
/// initializer establishes the false initial sidecar without allocating.
fn exact_null_root_owner_names<'a>(
    body: &'a ScalarBlock,
    span: ByteSpan,
    parameters: &'a [String],
    cfg: &'a ScalarReferenceCfg,
) -> BTreeMap<&'a String, &'a ReferenceBindingId> {
    let mut null_bindings = BTreeMap::new();
    for point in &cfg.points {
        let CfgPointKind::Bind { binding } = &point.kind else { continue };
        if binding.kind != ReferenceBindingKind::Declared
            || binding.function_span != span
            || binding.block_span != body.span
        {
            return BTreeMap::new();
        }
        if point.possible_origins.as_ref().is_some_and(|origins| {
            !origins.is_empty() && origins.iter().all(|id| {
                matches!(cfg.facts.get(id.0), Some(ReferenceOrigin::Null { .. }))
            })
        }) {
            let span = binding.declaration_span;
            if null_bindings.insert((span.start, span.end), binding).is_some() {
                return BTreeMap::new();
            }
        }
    }
    let mut names = BTreeMap::new();
    for name in parameters {
        names.insert(name, None);
    }
    for item in &body.items {
        let ScalarBlockItem::LocalBinding(binding) = item else { continue };
        let mut register = |name, span: ByteSpan, eligible| {
            let owner = if eligible {
                null_bindings.get(&(span.start, span.end)).copied()
            } else {
                None
            };
            names.entry(name).and_modify(|slot| *slot = None).or_insert(owner);
        };
        let initializer_is_null = !binding.is_allocation
            && binding.fallible_assignment.is_none()
            && matches!(&binding.value, ScalarExpression::Name { name, .. } if name == "null");
        match binding.receivers.as_slice() {
            [] => register(&binding.name, binding.name_span, initializer_is_null),
            [receiver] => register(&receiver.name, receiver.name_span, initializer_is_null),
            receivers => {
                for receiver in receivers {
                    register(&receiver.name, receiver.name_span, false);
                }
            }
        }
    }
    names.into_iter().filter_map(|(name, binding)| Some((name, binding?))).collect()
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

impl CallableReturnOwners {
    pub(super) fn is_empty(&self) -> bool {
        self.dynamic.is_empty() && self.regional_pairs.is_empty() && self.regional_borrowed_returns.is_empty()
    }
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
        if branch.final_output_values.len() != 1 {
            return Err(format!("return branch has no unique output {output}"));
        }
        let (expression, value) = branch.final_expression(0).expect("unique output");
        if matches!(expression, ScalarExpression::If { .. }) {
            record_return_branches(function_span, function_body, reference_cfg, expression, output, branches)?;
            continue;
        }
        let points = reference_cfg
            .points
            .iter()
            .filter(|point| {
                point.source_span.range == value.span
                    && match expression {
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
            expression,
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
    let definitely_owned = state
        .runtime_array_owners
        .get(name)
        .copied()
        .unwrap_or(false);
    let storage = state.storage.get(name).cloned();
    let paired_module_slot = storage.as_ref().is_some_and(|(slot, _)| {
        state.globals.runtime_extent_for_slot(*slot).is_some()
            || state.project_names.is_some_and(|project|
                project.scopes.iter().any(|scope| scope.globals.runtime_extent_for_slot(*slot).is_some()))
    });
    // Each edge clears the slot it moves from. At a join, a maybe-owned
    // module slot can still contain its allocation. The standard free treats
    // a cleared slot as a no-op, so cleanup follows the executed path.
    if !definitely_owned && !paired_module_slot {
        return Ok(None);
    }
    let (slot, ty) = storage
        .ok_or_else(|| format!("missing runtime-array storage for {name}"))?;
    if !matches!(ty, ScalarType::RuntimeArray { .. }) {
        return Err(format!("runtime-array owner {name} has an invalid type"));
    }
    declare_core_runtime(context, state.module);
    // A Dev4-proven local may store only the direct elements. Dev2's
    // movable/custom arrays instead store a descriptor with its receipt.
    if state.runtime_array_allocations.get(name) == Some(&true) {
        let live = state.runtime_array_live.get(name).copied().map(|live| {
            state.builder.build_load(context.bool_type(), live, "allocation_live")
                .map(|value| value.into_int_value()).map_err(builder_error)
        }).transpose()?;
        return Ok(Some(RuntimeArrayRelease { pointer: slot.into(), receipt: None, live }));
    }
    if state.standard_runtime_array_pointer_slots.contains(&slot) {
        let pointer = state.builder.build_load(context.ptr_type(AddressSpace::default()), slot,
            "standard_array_owner_backing").map_err(builder_error)?;
        let live = state.runtime_array_live.get(name).copied().map(|live| {
            state.builder.build_load(context.bool_type(), live, "allocation_live")
                .map(|value| value.into_int_value()).map_err(builder_error)
        }).transpose()?;
        return Ok(Some(RuntimeArrayRelease { pointer, receipt: None, live }));
    }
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
    for (expression, output) in block.final_expressions() {
        if matches!(output.ty, ScalarType::Struct(_) | ScalarType::Enum(_) | ScalarType::Array { .. } |
            ScalarType::CheckedReference { .. } | ScalarType::RawPointer(_))
        {
            if let ScalarExpression::Name { name, .. } = expression {
                escaped.insert(name.clone());
            }
            escaped.extend(escaped_runtime_array_owners(expression, &bindings, &mut BTreeSet::new()));
        }
    }
    for (name, (pointer, ty)) in state.storage.introduced_in(scope) {
        let owned_by_capture_cell = state.capture_lifetimes.as_ref()
            .is_some_and(|lifetime| lifetime.names_managed_slot(pointer));
        if memory::uses_address_value(&ty, state.layouts) && !escaped.contains(&name)
            && !owned_by_capture_cell && !state.storage.named_object_owners.contains_key(&pointer) {
            runtime_array::drop_inline_owners(context, state, pointer, &ty)?;
        }
    }
    Ok(())
}

pub(super) fn release_scope_named_objects<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    scope: &StorageScope,
) -> Result<(), String> {
    for (_, (pointer, ty)) in state.storage.introduced_in(scope) {
        if let Some((allocation, live)) = state.storage.named_object_owners.remove(&pointer) {
            allocation.finish(context, state, live, &ty)?;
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
    retained_ancestor_owners: Option<&BTreeMap<String, bool>>,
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
        ) || super::aggregate_transfer::holds_registered_return(state, expression)
        {
            return;
        }
        let mut bindings = state.return_bindings.clone();
        bindings.extend(return_bindings(block));
        let mut visited = BTreeSet::new();
        for name in escaped_runtime_array_owners(expression, &bindings, &mut visited) {
            // An ordinary block yielding a derived view does not transfer
            // storage already owned by its enclosing scope. Its caller may
            // still read the view and must clean up the owner at its own exit.
            if retained_ancestor_owners.is_some_and(|owners| owners.contains_key(&name)) {
                continue;
            }
            if state.runtime_array_owners.contains_key(&name) {
                state.runtime_array_owners.insert(name, false);
            }
        }
        return;
    }
    if super::aggregate_transfer::literal_array_leaf_return(state) {
        return;
    }
    if let ScalarExpression::Name { name, .. } = expression {
        retire_named_runtime_array_return(state, name);
    }
}

pub(super) fn retire_named_runtime_array_return(state: &mut EmitState<'_, '_>, name: &str) {
    state.runtime_array_owners.insert(name.to_owned(), false);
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
                    for (position, (name, _)) in receivers.iter().enumerate() {
                        let ScalarBindingOutput::Evaluate(value) = binding.output_source(position) else {
                            unreachable!("independent output evaluates its initializer")
                        };
                        bindings.insert(name.clone(), value.clone());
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
                if let ([target], Some(value)) = (&assignment.targets[..], assignment.values.first()) {
                    bindings.insert(target.target.clone(), value.clone());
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
        ScalarExpression::RuntimeMatch(_) | ScalarExpression::Contextual { .. } => {},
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
        ScalarExpression::IndexedInvoke { .. } | ScalarExpression::AnonymousCallable { .. } => {}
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
        ScalarExpression::RuntimeMatch(_) | ScalarExpression::Contextual { .. } => BTreeSet::new(),
        ScalarExpression::GeneratedArray { .. } | ScalarExpression::IndexedCall { .. } => BTreeSet::new(),
        ScalarExpression::CallableLiteral(_) => BTreeSet::new(),
        ScalarExpression::Match { arms, .. } => arms.iter()
            .flat_map(|arm| escaped_runtime_array_owners_in_block(&arm.body, bindings, visited)).collect(),
        ScalarExpression::EnumConstructor { arguments, .. } => arguments.iter()
            .flat_map(|argument| escaped_runtime_array_owners(argument, bindings, visited)).collect(),
        ScalarExpression::Assignment(assignment) => assignment.targets.iter()
            .flat_map(|target| escaped_runtime_array_owners_in_place(&target.place, bindings, visited))
            .collect(),
        ScalarExpression::IndexedInvoke { .. } | ScalarExpression::AnonymousCallable { .. } => BTreeSet::new(),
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
        crate::ScalarPlace::Contextual { .. } => BTreeSet::new(),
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
        .final_expressions()
        .fold(BTreeSet::new(), |mut owners, (expression, _)| {
            owners.extend(escaped_runtime_array_owners(
                expression,
                &local_bindings,
                visited,
            ));
            owners
        })
}

pub(super) fn emit_standard_allocation_call<'ctx>(
    state: &EmitState<'ctx, '_>,
    size: BasicValueEnum<'ctx>,
    alignment: BasicValueEnum<'ctx>,
) -> Result<PointerValue<'ctx>, String> {
    let allocator = state
        .module
        .get_function(CORE_ALLOC_SYMBOL)
        .ok_or_else(|| "core allocation runtime declaration is missing".to_owned())?;
    state
        .builder
        .build_call(allocator, &[size.into(), alignment.into()], "allocation")
        .map_err(builder_error)?
        .try_as_basic_value()
        .basic()
        .map(BasicValueEnum::into_pointer_value)
        .ok_or_else(|| "core allocation runtime returned no pointer".to_owned())
}

pub(super) fn emit_managed_allocation_branch<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    size: inkwell::values::IntValue<'ctx>,
    alignment: u64,
    failure: inkwell::basic_block::BasicBlock<'ctx>,
    success: inkwell::basic_block::BasicBlock<'ctx>,
) -> Result<PointerValue<'ctx>, String> {
    let allocation = emit_standard_allocation_call(
        state,
        size.into(),
        context.i64_type().const_int(alignment, false).into(),
    )?;
    let failed = state.builder.build_is_null(allocation, "allocation_failed").map_err(builder_error)?;
    state.builder.build_conditional_branch(failed, failure, success).map_err(builder_error)?;
    Ok(allocation)
}

struct GuardedScalarSite {
    scope: ByteSpan,
    ty: ScalarType,
    runtime_literal_length: Option<u64>,
    runtime_returned: bool,
    discard_only: bool,
    movable: bool,
}

pub(super) struct GuardedScalarSites<'ctx> {
    sites: Box<[GuardedScalarSite]>,
    declarations: HashMap<(u32, u32), usize>,
    conditions: HashMap<usize, (usize, bool)>,
    aliases: HashMap<usize, usize>,
    runtime_moves: HashMap<(u32, u32), (usize, usize, usize, Option<usize>)>,
    nominal_tree_sources: HashMap<(u32, u32), BTreeSet<(u32, u32)>>,
    runtime_replacements: HashMap<usize, (usize, usize, usize)>,
    releases: HashMap<(u32, u32), (usize, Option<ByteSpan>)>,
    active: Vec<Option<GuardedScalarOwner<'ctx>>>,
    lexical: Vec<usize>,
}

impl<'ctx> GuardedScalarSites<'ctx> {
    pub(super) fn from_cfg(cfg: &ScalarReferenceCfg) -> Option<Box<Self>> {
        let proofs = cfg.guarded_scalar_allocations();
        if proofs.is_empty() { return None; }
        let mut declarations = HashMap::with_capacity(proofs.len());
        let mut conditions = HashMap::new();
        let mut aliases = HashMap::new();
        let mut releases = HashMap::new();
        for (index, proof) in proofs.iter().enumerate() {
            let declaration = proof.binding().declaration_span;
            if declarations.insert((declaration.start, declaration.end), index).is_some() { return None; }
            for guard in proof.guards() {
                if conditions.insert(guard.condition, (index, guard.present_on_then)).is_some() { return None; }
            }
            for &alias in proof.alias_accesses() {
                if aliases.insert(alias, index).is_some() { return None; }
            }
        }
        let live_sources = proofs.iter().flat_map(|proof|
            proof.runtime_moves().iter().flat_map(|receipt| std::iter::once(&receipt.source)
                .chain(receipt.nominal_tree.iter().flat_map(|tree| tree.moves.iter().map(|(_, _, source)| source))))
                .chain(proof.owning_inputs().iter().map(|receipt| &receipt.source))
                .chain(proof.releases().iter().map(|release| &release.binding))
        ).map(|binding| {
            let span = binding.declaration_span;
            (span.start, span.end)
        }).collect::<BTreeSet<_>>();
        let mut sites = proofs.iter().map(|proof| GuardedScalarSite {
            scope: proof.binding().block_span, ty: proof.ty().clone(),
            runtime_literal_length: proof.runtime_literal_length(),
            runtime_returned: proof.runtime_returned(),
            discard_only: proof.discard_only(),
            movable: live_sources.contains(&(proof.binding().declaration_span.start, proof.binding().declaration_span.end)),
        }).collect::<Vec<_>>();
        let mut runtime_moves = HashMap::new();
        let mut nominal_tree_sources = HashMap::new();
        for proof in proofs {
            for receipt in proof.runtime_moves() {
                if receipt.replacement.is_some() { continue; }
                let from = receipt.source.declaration_span;
                let &source = declarations.get(&(from.start, from.end))?;
                let span = receipt.target.declaration_span;
                let declaration = (span.start, span.end);
                let target = sites.len();
                if declarations.insert(declaration, target).is_some()
                    || runtime_moves.insert(declaration, (source, target, receipt.rhs, receipt.relay.map(|(_, slot)| slot))).is_some()
                { return None; }
                if let Some(tree) = &receipt.nominal_tree {
                    let eligible = tree.moves.iter().map(|(_, _, owner)| {
                        let name = (owner.declaration_span.start, owner.declaration_span.end);
                        declarations.get(&name)?;
                        Some(name)
                    }).collect::<Option<BTreeSet<_>>>()?;
                    if eligible.is_empty() || nominal_tree_sources.insert(declaration, eligible).is_some() { return None; }
                }
                sites.push(GuardedScalarSite { scope: receipt.target.block_span, ty: receipt.target_ty.clone(),
                    runtime_literal_length: None, runtime_returned: matches!(&receipt.target_ty, ScalarType::RuntimeArray { .. }),
                    discard_only: false, movable: live_sources.contains(&declaration) });
            }
        }
        for proof in proofs {
            for release in proof.releases() {
                let decl = release.binding.declaration_span;
                let &index = declarations.get(&(decl.start, decl.end))?;
                if releases.insert((release.span.start, release.span.end), (index, release.named_alias)).is_some() { return None; }
            }
        }
        let mut runtime_replacements = HashMap::new();
        for (source, proof) in proofs.iter().enumerate() {
            for receipt in proof.runtime_moves() {
                let Some(destination) = receipt.replacement else { continue; };
                if &receipt.source != proof.binding() { return None; }
                let span = receipt.target.declaration_span;
                let &target = declarations.get(&(span.start, span.end))?;
                if sites[target].movable || sites[target].ty != receipt.target_ty
                    || runtime_replacements.insert(destination, (source, target, receipt.rhs)).is_some()
                { return None; }
            }
        }
        let active = vec![None; sites.len()];
        Some(Box::new(Self {
            sites: sites.into_boxed_slice(), declarations, conditions, aliases, runtime_moves, nominal_tree_sources, runtime_replacements, releases,
            active, lexical: Vec::new(),
        }))
    }
}

#[derive(Clone, Copy)]
struct GuardedScalarOwner<'ctx> {
    backing: PointerValue<'ctx>,
    present: inkwell::values::IntValue<'ctx>,
    runtime_extent: Option<inkwell::values::IntValue<'ctx>>,
    signed: Option<memory::SignedRuntimeAddressDomain>,
    live_slot: Option<PointerValue<'ctx>>,
}

fn enroll_guarded_owner<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    index: usize,
    mut owner: GuardedScalarOwner<'ctx>,
) -> Result<(), String> {
    if state.guarded_scalar.as_ref().ok_or("missing guarded owner sites")?.sites[index].movable {
        let slot = entry_alloca(state, context.bool_type().into(), "fallible.owner_live")?;
        state.builder.build_store(slot, owner.present).map_err(builder_error)?;
        owner.live_slot = Some(slot);
    }
    let sites = state.guarded_scalar.as_mut().expect("prepared guarded sites");
    sites.active[index] = Some(owner);
    sites.lexical.push(index);
    Ok(())
}

pub(super) fn move_guarded_runtime_owner<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    binding: &crate::ScalarBinding,
    path: super::expression::ExpressionPath<'_>,
) -> Result<bool, String> {
    let Some(sites) = state.guarded_scalar.as_ref().filter(|sites| !sites.runtime_moves.is_empty()) else { return Ok(false); };
    let [receiver] = binding.receivers.as_slice() else { return Ok(false); };
    let span = receiver.name_span;
    let Some(&(source, target, rhs, relay)) = sites.runtime_moves.get(&(span.start, span.end)) else { return Ok(false); };
    let nodes = state.body_call_nodes.ok_or("guarded move lacks exact prepared binding")?;
    if let Some(sources) = sites.nominal_tree_sources.get(&(span.start, span.end)).cloned() {
        if nodes.expression_ordinal(&binding.value) != Some(rhs)
            || nodes.binding_position(binding).is_none() || sites.active[target].is_some()
            || receiver.ty != sites.sites[target].ty
        { return Err("guarded composition differs from its checked receiver".into()); }
        let backing = emit_guarded_nominal_tree(context, state, &binding.value, path, &receiver.ty, &sources)?;
        state.storage.insert(receiver.name.clone(), (backing, receiver.ty.clone()));
        enroll_guarded_owner(context, state, target, GuardedScalarOwner {
            backing, present: context.bool_type().const_all_ones(), runtime_extent: None, signed: None, live_slot: None,
        })?;
        return Ok(true);
    }
    let executing = relay.is_some() && state.aggregate.as_ref()
        .is_some_and(|frame| frame.plan().guarded_nominal_executing_relays.contains(&rhs));
    let operand = if let Some(slot) = relay {
        if !executing && !state.aggregate.as_ref().is_some_and(|frame| frame.plan().guarded_nominal_relays.contains(&rhs)) {
            return Err("guarded move lacks a sealed same-owner relay".into());
        }
        let ScalarExpression::Call { arguments, .. } = &binding.value else {
            return Err("guarded identity relay changed its call".into());
        };
        arguments.get(slot).ok_or("guarded identity relay changed its owning argument slot")?
    } else {
        &binding.value
    };
    let ScalarExpression::Name { name, .. } = operand else { return Err("guarded move lost its exact lexical source".into()); };
    let declaration = nodes.lexical_expression_declaration(operand)
        .map(|span| (span.start, span.end));
    let owner = sites.active[source].ok_or("guarded move has no source receipt")?;
    if nodes.expression_ordinal(&binding.value) != Some(rhs) || nodes.binding_position(binding).is_none()
        || declaration.and_then(|span| sites.declarations.get(&span)) != Some(&source)
        || sites.active[target].is_some()
        || receiver.ty != sites.sites[target].ty
        || !matches!(state.storage.get(name), Some((backing, ty)) if *backing == owner.backing && *ty == sites.sites[source].ty)
    { return Err("guarded move differs from its checked operands".into()); }
    if let Some(slot) = relay {
        let original = state.direct_aggregate_symbol(&binding.value, None)?;
        let signature = state.signatures.get(original).ok_or("missing guarded nominal callable signature")?;
        if super::guarded_nominal_abi_slot(signature) != Some(slot) {
            return Err("guarded nominal definition changed its exact pointer ABI".into());
        }
        let definition = if executing {
            let name = super::guarded_nominal_return_symbol(original);
            let value = *state.functions.get(&name).ok_or("missing guarded executing nominal definition")?;
            if !matches!(value.get_type().get_return_type(), Some(inkwell::types::BasicTypeEnum::PointerType(_))) {
                return Err("guarded executing nominal definition changed its exact pointer result".into());
            }
            Some(value)
        } else { None };
        let ScalarType::Callable { parameters, .. } = signature else { unreachable!("checked callable signature") };
        let parameters = parameters.clone();
        let ScalarExpression::Call { arguments, .. } = &binding.value else { unreachable!("proved relay call") };
        if arguments.len() != parameters.len()
            || definition.is_some_and(|definition| arguments.len() != definition.count_params() as usize)
        {
            return Err("guarded nominal arguments differ from the checked callable".into());
        }
        let mut operands = Vec::<BasicMetadataValueEnum<'ctx>>::with_capacity(arguments.len());
        for (index, (argument, parameter)) in arguments.iter().zip(&parameters).enumerate() {
            let value: BasicValueEnum<'ctx> = if index == slot {
                owner.backing.into()
            } else {
                take_basic(match path {
                    super::expression::ExpressionPath::Single => emit_typed_expression(context, state, argument, parameter)?,
                    super::expression::ExpressionPath::Project { module, modules } =>
                        emit_project_typed_expression(context, state, argument, parameter, module, modules)?,
                })?
            };
            operands.push(value.into());
        }
        // Even an erased identity call evaluates all authored scalar
        // companion expressions once, in their original argument order.
        if let Some(definition) = definition {
            state.builder.build_call(definition, &operands, "guarded_nominal_in_place")
                .map_err(builder_error)?;
        }
    }
    transfer_guarded_runtime_owner(context, state, source, target, &receiver.name, false)?;
    Ok(true)
}

// A checked composition carries the same existing address through every
// selected operation. Companions and conditions still execute in source order.
fn emit_guarded_nominal_tree<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    value: &ScalarExpression,
    path: super::expression::ExpressionPath<'_>,
    ty: &ScalarType,
    sources: &BTreeSet<(u32, u32)>,
) -> Result<PointerValue<'ctx>, String> {
    let nodes = state.body_call_nodes.ok_or("guarded composition lacks prepared expressions")?;
    let ordinal = nodes.expression_ordinal(value).ok_or("guarded composition lost its expression")?;
    let ordinary = |state: &mut EmitState<'ctx, '_>, expression: &ScalarExpression, ty: &ScalarType| {
        take_basic(match path {
            super::expression::ExpressionPath::Single => emit_typed_expression(context, state, expression, ty)?,
            super::expression::ExpressionPath::Project { module, modules } =>
                emit_project_typed_expression(context, state, expression, ty, module, modules)?,
        })
    };
    match value {
        ScalarExpression::Name { name, .. } => {
            let declared = nodes.lexical_expression_declaration(value).map(|span| (span.start, span.end))
                .filter(|span| sources.contains(span)).ok_or("guarded composition lost its exact lexical owner")?;
            let sites = state.guarded_scalar.as_ref().ok_or("guarded composition lacks prepared sites")?;
            let index = *sites.declarations.get(&declared).ok_or("guarded composition lost its allocation site")?;
            let owner = sites.active[index].ok_or("guarded composition source is not active")?;
            if !matches!(state.storage.get(name), Some((pointer, actual)) if *pointer == owner.backing && actual == ty)
            { return Err("guarded composition lost its exact source backing".into()); }
            let live = owner.live_slot.ok_or("guarded composition lost the source lifetime slot")?;
            state.builder.build_store(live, context.bool_type().const_zero()).map_err(builder_error)?;
            Ok(owner.backing)
        }
        ScalarExpression::Call { arguments, .. } => {
            let executing = state.aggregate.as_ref()
                .is_some_and(|frame| frame.plan().guarded_nominal_executing_relays.contains(&ordinal));
            if !executing && !state.aggregate.as_ref()
                .is_some_and(|frame| frame.plan().guarded_nominal_relays.contains(&ordinal))
            { return Err("guarded composition call has no sealed body".into()); }
            let original = state.direct_aggregate_symbol(value, None)?;
            let signature = state.signatures.get(original).ok_or("guarded composition lost its signature")?;
            let slot = super::guarded_nominal_abi_slot(signature).ok_or("guarded composition lost its owning formal")?;
            let definition = if executing {
                let symbol = super::guarded_nominal_return_symbol(original);
                let function = *state.functions.get(&symbol).ok_or("guarded composition lost its executing body")?;
                if !matches!(function.get_type().get_return_type(), Some(inkwell::types::BasicTypeEnum::PointerType(_)))
                    || arguments.len() != function.count_params() as usize
                { return Err("guarded composition changed its exact pointer ABI".into()); }
                Some(function)
            } else { None };
            let ScalarType::Callable { parameters, .. } = signature else { unreachable!("proved callable"); };
            let parameters = parameters.clone();
            if parameters.len() != arguments.len() { return Err("guarded composition changed arity".into()); }
            let mut operands = Vec::<BasicMetadataValueEnum<'ctx>>::with_capacity(arguments.len());
            let mut owner = None;
            for (index, (argument, parameter)) in arguments.iter().zip(&parameters).enumerate() {
                let value: BasicValueEnum<'ctx> = if index == slot {
                    let pointer = emit_guarded_nominal_tree(context, state, argument, path, ty, sources)?;
                    owner = Some(pointer);
                    pointer.into()
                } else { ordinary(state, argument, parameter)? };
                operands.push(value.into());
            }
            if let Some(definition) = definition {
                state.builder.build_call(definition, &operands, "guarded_nominal_composed")
                    .map_err(builder_error)?;
            }
            owner.ok_or_else(|| "guarded composition did not pass its owner".into())
        }
        ScalarExpression::If { condition, then_branch, else_branch, .. } => {
            let condition = ordinary(state, condition, &ScalarType::Bool)?.into_int_value();
            // The exact typed receipt licenses only the returned owner; the
            // ordinary conditional emitter maintains its branch-local facts.
            let result = super::expression::emit_if_value(context, state, condition, then_branch, else_branch,
                value, |state, arm| {
                    let mut final_value = |state: &mut EmitState<'ctx, '_>, expression: &ScalarExpression| {
                        let pointer = emit_guarded_nominal_tree(context, state, expression, path, ty, sources)?;
                        Ok(EmitValue::Basic(pointer.into()))
                    };
                    match path {
                        super::expression::ExpressionPath::Single =>
                            super::emit_block_at_with_final(context, state, arm, BlockEmission::Ordinary, Some(&mut final_value)),
                        super::expression::ExpressionPath::Project { module, modules } =>
                            super::emit_project_block_at_with_final(context, state, arm, module, modules, BlockEmission::Ordinary,
                                Some(&mut final_value)),
                    }
                })?;
            let EmitValue::Basic(BasicValueEnum::PointerValue(pointer)) = result
            else { return Err("guarded composition must join its selected original pointer".into()); };
            Ok(pointer)
        }
        _ => Err("guarded composition changed its checked expression".into()),
    }
}

pub(super) fn transfer_guarded_call_argument<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    expression: &ScalarExpression,
    argument: usize,
    declaration: ByteSpan,
) -> Result<PointerValue<'ctx>, String> {
    let nodes = state.body_call_nodes.ok_or("guarded owned argument lacks prepared expressions")?;
    let ScalarExpression::Name { name, .. } = expression
        else { return Err("guarded owned argument lost its named source".into()); };
    let sites = state.guarded_scalar.as_ref().ok_or("missing guarded owned argument sites")?;
    let site = *sites.declarations.get(&(declaration.start, declaration.end))
        .ok_or("missing guarded owned argument source declaration")?;
    let backing = sites.active[site].ok_or("missing guarded owned argument source receipt")?;
    if nodes.expression_ordinal(expression) != Some(argument)
        || nodes.lexical_expression_declaration(expression) != Some(declaration)
        || !matches!(state.storage.get(name), Some((pointer, ty))
            if *pointer == backing.backing && *ty == sites.sites[site].ty)
    {
        return Err("guarded owned argument differs from its checked source".into());
    }
    let live = backing.live_slot.ok_or("guarded owned argument lost its live slot")?;
    state.builder.build_store(live, context.bool_type().const_zero()).map_err(builder_error)?;
    Ok(backing.backing)
}

pub(super) fn replace_guarded_runtime_owner<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    assignment: &crate::ScalarAssignment,
) -> Result<bool, String> {
    let Some(sites) = state.guarded_scalar.as_ref().filter(|sites| !sites.runtime_replacements.is_empty()) else { return Ok(false); };
    let ([destination], [value]) = (assignment.targets.as_slice(), assignment.values.as_slice()) else { return Ok(false); };
    let nodes = state.body_call_nodes.ok_or("guarded replacement lacks prepared operands")?;
    let Some(&(source, target, rhs)) = nodes.place_ordinal(&destination.place)
        .and_then(|occurrence| sites.runtime_replacements.get(&occurrence)) else { return Ok(false); };
    let (crate::ScalarPlace::Name { name: destination_name, .. }, ScalarExpression::Name { name: source_name, .. }) =
        (&destination.place, value) else { return Err("guarded replacement changed its lexical places".into()); };
    let exact = |span: Option<ByteSpan>| span.and_then(|span| sites.declarations.get(&(span.start, span.end)));
    let valid = |index: usize, name: &str| sites.active.get(index).copied().flatten().is_some_and(|owner: GuardedScalarOwner<'_>|
        matches!(state.storage.get(name), Some((backing, ty)) if *backing == owner.backing && *ty == sites.sites[index].ty));
    if nodes.expression_ordinal(value) != Some(rhs)
        || exact(nodes.lexical_expression_declaration(value)) != Some(&source)
        || exact(nodes.lexical_existing_destination_span(&destination.place)) != Some(&target)
        || !valid(source, source_name) || !valid(target, destination_name)
    { return Err("guarded replacement differs from its checked operands".into()); }
    transfer_guarded_runtime_owner(context, state, source, target, destination_name, true)?;
    Ok(true)
}

fn transfer_guarded_runtime_owner<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    source: usize,
    target: usize,
    name: &str,
    replacement: bool,
) -> Result<(), String> {
    let sites = state.guarded_scalar.as_ref().ok_or("missing guarded transfer sites")?;
    let owner = sites.active[source].ok_or("guarded transfer has no source receipt")?;
    let previous = sites.active[target];
    if previous.is_some() != replacement || previous.is_some_and(|previous| previous.backing == owner.backing) {
        return Err("guarded transfer has no distinct destination receipt".into());
    }
    // A runtime array transfers its extent alongside its backing. A nominal
    // record has a fixed layout; its whole backing moves without an extent.
    let extent = if matches!(sites.sites[source].ty, ScalarType::RuntimeArray { .. }) {
        Some(if sites.sites[source].runtime_returned { owner.runtime_extent }
            else { sites.sites[source].runtime_literal_length.map(|length| context.i64_type().const_int(length, false)) }
            .ok_or("guarded transfer lost the source extent")?)
    } else {
        owner.runtime_extent
    };
    let live_slot = owner.live_slot.ok_or("guarded transfer lacks source lifetime state")?;
    let receiver_ty = sites.sites[target].ty.clone();
    // The exact lexical destination is retained once, and its previous
    // owner is consumed only after the already available descriptor installs.
    state.builder.build_store(live_slot, context.bool_type().const_zero()).map_err(builder_error)?;
    state.storage.insert(name.into(), (owner.backing, receiver_ty));
    let transferred = GuardedScalarOwner { backing: owner.backing,
        present: context.bool_type().const_all_ones(), runtime_extent: extent,
        signed: owner.signed, live_slot: None };
    if let Some(previous) = previous {
        state.guarded_scalar.as_mut().expect("prepared guarded sites").active[target] = Some(transferred);
        release_guarded_scalar_owner(context, state, previous)?;
    } else {
        enroll_guarded_owner(context, state, target, transferred)?;
    }
    Ok(())
}

enum GuardedAggregateInitializer<'ctx, 'module, 'literal> {
    Struct(memory::PreparedStructLiteral<'ctx, 'module>),
    Array(Vec<EmitValue<'ctx>>),
    Inline(Vec<memory::GuardedInlineWrite<'ctx, 'literal>>),
}

pub(super) fn omits_unobservable_guarded_binding(state: &EmitState<'_, '_>, binding: &crate::ScalarBinding) -> bool {
    if binding.is_allocation || binding.fallible_assignment.is_none() { return false; }
    let [receiver] = binding.receivers.as_slice() else { return false; };
    if receiver.allocation_length.is_some() { return false; }
    let span = receiver.name_span;
    state.guarded_scalar.as_ref().and_then(|sites|
        sites.declarations.get(&(span.start, span.end)).map(|&index| &sites.sites[index]))
        .is_some_and(|site| site.discard_only)
}

pub(super) fn omits_discarded_guarded_address(state: &EmitState<'_, '_>, expression: &ScalarExpression) -> bool {
    let ScalarExpression::CheckedAddress {
        place, mutability: crate::scalar::ScalarReferenceMutability::Shared, ..
    } = expression else { return false; };
    if !matches!(place, crate::ScalarPlace::Name { .. }) { return false; }
    let Some(span) = state.body_call_nodes.and_then(|nodes| nodes.lexical_place_declaration(place)) else { return false; };
    state.guarded_scalar.as_ref().and_then(|sites|
        sites.declarations.get(&(span.start, span.end)).map(|&index| &sites.sites[index]))
        .is_some_and(|site| site.discard_only)
}

pub(super) fn bind_guarded_scalar<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    binding: &crate::ScalarBinding,
    value: Option<BasicValueEnum<'ctx>>,
    path: super::expression::ExpressionPath<'_>,
) -> Result<(), String> {
    let [receiver] = binding.receivers.as_slice() else {
        return Err("fallible scalar allocation requires a single receiver".into());
    };
    let sites = state.guarded_scalar.as_ref().ok_or("missing guarded scalar sites")?;
    let declaration = receiver.name_span;
    let &index = sites.declarations.get(&(declaration.start, declaration.end))
        .ok_or_else(|| format!("fallible scalar allocation has no prepared ownership for {} at {:?}",
            receiver.name, declaration))?;
    if receiver.ty != sites.sites[index].ty
        || sites.active[index].is_some()
    {
        return Err("invalid guarded scalar allocation binding".into());
    }
    if sites.sites[index].runtime_returned {
        let Some(BasicValueEnum::StructValue(result)) = value else { return Err("missing guarded owned array descriptor".into()); };
        if result.get_type() != super::aggregate_transfer::array_descriptor_type(context)
            || !state.aggregate.as_ref().is_some_and(|aggregate| state.body_call_nodes
                .and_then(|nodes| nodes.expression_ordinal(&binding.value))
                .is_some_and(|ordinal| aggregate.plan().array_descriptor_calls.contains(&ordinal)
                    || aggregate.plan().guarded_array_descriptor_choices.contains(&ordinal)))
        { return Err("invalid guarded owned array descriptor".into()); }
        let backing = state.builder.build_extract_value(result, 0, "guarded_array_backing")
            .map_err(builder_error)?.into_pointer_value();
        let extent = state.builder.build_extract_value(result, 1, "guarded_array_extent")
            .map_err(builder_error)?.into_int_value();
        let authority = state.aggregate.as_ref().and_then(|aggregate|
            state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(&binding.value))
                .and_then(|ordinal| {
                    let plan = aggregate.plan();
                    plan.signed_array_descriptor_calls.get(&ordinal)
                        .or_else(|| plan.signed_array_descriptor_choices.get(&ordinal))
                }));
        let signed = memory::SignedRuntimeAddressDomain::for_closed_receiver(state.target_layout, &receiver.ty, authority)?;
        let present = state.builder.build_is_not_null(backing, "fallible.present").map_err(builder_error)?;
        state.storage.insert(receiver.name.clone(), (backing, receiver.ty.clone()));
        return enroll_guarded_owner(context, state, index, GuardedScalarOwner {
            backing, present, runtime_extent: Some(extent), signed, live_slot: None,
        });
    }
    let runtime_layout = match (&receiver.ty, sites.sites[index].runtime_literal_length) {
        (ScalarType::RuntimeArray { element, .. }, Some(length)) => {
            let (_, values, span) = crate::scalar::guarded_runtime_literal(binding)
                .ok_or("missing guarded runtime literal")?;
            if values.len() as u64 != length { return Err("guarded runtime literal lost its prepared extent".into()); }
            Some(ScalarType::Array { element: element.clone(), length, length_span: span, span })
        }
        (ScalarType::RuntimeArray { .. }, None) | (_, Some(_)) =>
            return Err("invalid guarded runtime extent receipt".into()),
        _ => None,
    };
    let materialized_ty = runtime_layout.as_ref().unwrap_or(&receiver.ty);
    let rhs = if super::aggregate_transfer::fallible_allocation_call_at(state, &binding.value)
        || super::aggregate_transfer::fallible_allocation_expression_at(state, &binding.value)
    {
        let Some(BasicValueEnum::StructValue(pair)) = value else {
            return Err("missing sealed fallible RHS result".into());
        };
        if pair.get_type() != super::aggregate_transfer::fallible_allocation_result_type(context, &receiver.ty)? {
            return Err("invalid sealed fallible RHS result".into());
        }
        Some(pair)
    } else { None };
    let parent = state.builder.get_insert_block().and_then(|block| block.get_parent())
        .ok_or_else(|| "missing guarded scalar allocation function".to_owned())?;
    let mut member_failure = None;
    let mut emit_member = |state: &mut EmitState<'ctx, '_>, member: &ScalarExpression, ty: &ScalarType| {
        use super::expression::{ExpressionPath, emit_fallible_numeric_to};
        if super::aggregate_transfer::fallible_allocation_expression_at(state, member) {
            let failure = *member_failure.get_or_insert_with(||
                context.append_basic_block(parent, "fallible.field_absence"));
            let (value, _) = emit_fallible_numeric_to(context, state, member, ty, path, failure)?;
            Ok(EmitValue::Basic(value))
        } else {
            match (path, member) {
                (ExpressionPath::Project { module, modules },
                    ScalarExpression::Call { .. } | ScalarExpression::Binary { .. } | ScalarExpression::If { .. }
                | ScalarExpression::Unary { .. }) =>
                    super::expression::emit_project_typed_expression(context, state, member, ty, module, modules),
                _ => memory::emit_typed_expression(context, state, member, ty),
            }
        }
    };
    let aggregate = match (materialized_ty, &binding.value, value) {
        (ScalarType::Struct(id), ScalarExpression::StructLiteral { fields, .. }, None) => {
            if crate::scalar::has_inline_aggregate_field(fields)
            {
                Some(GuardedAggregateInitializer::Inline(
                    memory::stage_inline_fields(state, id, fields, &mut emit_member)?,
                ))
            } else {
                Some(GuardedAggregateInitializer::Struct(
                    memory::prepare_struct_literal_with(context, state, id, fields, path, emit_member)?,
                ))
            }
        }
        (ScalarType::Array { element, length, .. }, ScalarExpression::ArrayLiteral { elements, .. }, None)
            if *length == elements.len() as u64 =>
            Some(GuardedAggregateInitializer::Array(elements.iter().map(|value|
                emit_member(state, value, element)).collect::<Result<Vec<_>, _>>()?)),
        (_, _, Some(BasicValueEnum::StructValue(_))) if rhs.is_some() => None,
        (ty @ (ScalarType::Struct(_) | ScalarType::Array { .. }), ScalarExpression::Name { .. },
            Some(BasicValueEnum::PointerValue(_))) if ty == &receiver.ty => None,
        (ty, _, Some(value)) if crate::scalar::is_inline_ordinary_scalar(ty)
            && memory::storage_type(context, ty, state.layouts, state.target_layout)? == value.get_type() => None,
        _ => return Err("invalid guarded allocation initializer".into()),
    };
    declare_core_runtime(context, state.module);
    let (size, align) = allocation_layout(materialized_ty, state.layouts, state.target_layout)?;
    let signed = match (&receiver.ty, &runtime_layout) {
        (ScalarType::RuntimeArray { element, .. }, Some(_)) =>
            memory::SignedRuntimeAddressDomain::for_static_scalar(state.target_layout, element, size),
        _ => None,
    };
    let initialized = context.append_basic_block(parent, "fallible.initialize");
    let continuation = context.append_basic_block(parent, "fallible.continue");
    let skipped = if let Some(rhs) = rhs {
        let here = state.builder.get_insert_block().ok_or("missing fallible RHS block")?;
        let succeeded = state.builder.build_extract_value(rhs, 0, "fallible.rhs_succeeded")
            .map_err(builder_error)?.into_int_value();
        let allocate = context.append_basic_block(parent, "fallible.destination");
        state.builder.build_conditional_branch(succeeded, allocate, continuation).map_err(builder_error)?;
        state.builder.position_at_end(allocate);
        Some(here)
    } else if let Some(failure) = member_failure {
        let success = state.builder.get_insert_block().ok_or("missing successful aggregate members block")?;
        state.builder.position_at_end(failure);
        state.builder.build_unconditional_branch(continuation).map_err(builder_error)?;
        state.builder.position_at_end(success);
        Some(failure)
    } else { None };
    let allocation_end = state.builder.get_insert_block().ok_or("missing fallible allocation block")?;
    let backing = emit_standard_allocation_call(
        state, context.i64_type().const_int(size, false).into(),
        context.i64_type().const_int(align, false).into(),
    )?;
    let present = state.builder.build_is_not_null(backing, "fallible.present").map_err(builder_error)?;
    state.builder.build_conditional_branch(present, initialized, continuation).map_err(builder_error)?;
    state.builder.position_at_end(initialized);
    if let Some(values) = aggregate {
        match values {
            GuardedAggregateInitializer::Struct(values) =>
                memory::write_struct_literal(context, state, values, backing)?,
            GuardedAggregateInitializer::Array(values) =>
                memory::write_fixed_array_literal(context, state, materialized_ty, values, backing)?,
            GuardedAggregateInitializer::Inline(values) =>
                memory::write_guarded_inline(context, state, values, backing)?,
        }
    } else {
        let value = if let Some(rhs) = rhs {
            state.builder.build_extract_value(rhs, 1, "fallible.rhs_payload").map_err(builder_error)?
        } else {
            value.expect("checked inline initializer")
        };
        memory::store_value(context, state, backing, materialized_ty, EmitValue::Basic(value))?;
    }
    state.builder.build_unconditional_branch(continuation).map_err(builder_error)?;
    state.builder.position_at_end(continuation);
    let (backing, present) = if let Some(skipped) = skipped {
        let address = state.builder.build_phi(backing.get_type(), "fallible.backing").map_err(builder_error)?;
        address.add_incoming(&[(&backing, allocation_end), (&backing, initialized),
            (&backing.get_type().const_null(), skipped)]);
        let availability = state.builder.build_phi(context.bool_type(), "fallible.available").map_err(builder_error)?;
        availability.add_incoming(&[(&context.bool_type().const_zero(), allocation_end),
            (&context.bool_type().const_all_ones(), initialized), (&context.bool_type().const_zero(), skipped)]);
        (address.as_basic_value().into_pointer_value(), availability.as_basic_value().into_int_value())
    } else { (backing, present) };
    state.storage.insert(receiver.name.clone(), (backing, receiver.ty.clone()));
    enroll_guarded_owner(context, state, index, GuardedScalarOwner {
        backing, present, runtime_extent: None, signed, live_slot: None,
    })
}

pub(super) fn guarded_array_extent<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    base: &crate::ScalarPlace,
    backing: PointerValue<'ctx>,
    ty: &ScalarType,
) -> Result<Option<inkwell::values::IntValue<'ctx>>, String> {
    let Some(sites) = &state.guarded_scalar else { return Ok(None); };
    let Some(declaration) = state.body_call_nodes.and_then(|nodes| nodes.lexical_place_declaration(base))
    else { return Ok(None); };
    let Some(&index) = sites.declarations.get(&(declaration.start, declaration.end)) else { return Ok(None); };
    let site = &sites.sites[index];
    if !matches!(site.ty, ScalarType::Array { .. } | ScalarType::RuntimeArray { .. }) { return Ok(None); }
    let owner = sites.active[index].filter(|owner| owner.backing == backing && &site.ty == ty)
        .ok_or("guarded array access lost its exact prepared owner")?;
    if let Some(signed) = owner.signed {
        let ScalarType::RuntimeArray { element, .. } = ty else {
            return Err("guarded signed address domain is not attached to runtime array storage".into());
        };
        if !signed.matches_consumer(state.target_layout, element) {
            return Err("guarded runtime array changed its signed address domain".into());
        }
    }
    let extent = match &site.ty {
        ScalarType::Array { length, .. } => context.i64_type().const_int(*length, false),
        ScalarType::RuntimeArray { .. } if site.runtime_returned =>
            owner.runtime_extent.ok_or("missing guarded returned array extent")?,
        ScalarType::RuntimeArray { .. } => context.i64_type()
            .const_int(site.runtime_literal_length.ok_or("missing guarded runtime literal extent")?, false),
        _ => unreachable!("checked guarded array type"),
    };
    Ok(Some(extent))
}

pub(super) fn guarded_alias_has_non_null_proof(
    state: &EmitState<'_, '_>,
    pointer: &ScalarExpression,
) -> bool {
    let Some(sites) = &state.guarded_scalar else { return false };
    let Some(operand) = state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(pointer))
        else { return false };
    sites.aliases.get(&operand).and_then(|index| sites.active.get(*index))
        .is_some_and(Option::is_some)
}

pub(super) fn guarded_scalar_condition<'ctx>(
    state: &EmitState<'ctx, '_>,
    expression: &ScalarExpression,
) -> Result<Option<EmitValue<'ctx>>, String> {
    let Some(sites) = &state.guarded_scalar else { return Ok(None) };
    let Some(condition) = state.body_call_nodes.and_then(|nodes| nodes.expression_ordinal(expression))
        else { return Ok(None) };
    let Some(&(index, present_on_then)) = sites.conditions.get(&condition) else { return Ok(None) };
    let owner = sites.active.get(index).and_then(Option::as_ref)
        .ok_or_else(|| "guarded scalar condition precedes its allocation".to_owned())?;
    let condition = if present_on_then {
        owner.present
    } else {
        state.builder.build_not(owner.present, "fallible.absent").map_err(builder_error)?
    };
    Ok(Some(EmitValue::Basic(condition.into())))
}

// A successful guarded allocation, or its transferred owner, already has
// a proven non-null backing on this edge. Keep the public free(null) ABI
// intact and use its non-null entry point only for this proven owner.
fn emit_release_proven_owner<'ctx>(
    state: &mut EmitState<'ctx, '_>,
    backing: PointerValue<'ctx>,
) -> Result<(), String> {
    const SYMBOL: &str = "__wosy_release_proven_owner";
    let context = state.module.get_context();
    let pointer = context.ptr_type(AddressSpace::default());
    let signature = context.void_type().fn_type(&[pointer.into()], false);
    let release = state.module.get_function(SYMBOL)
        .unwrap_or_else(|| state.module.add_function(SYMBOL, signature, None));
    if release.get_type() != signature || release.count_basic_blocks() != 0 {
        return Err("reserved proven-owner cleanup symbol collision".into());
    }
    state.builder.build_call(release, &[backing.into()], "").map_err(builder_error)?;
    Ok(())
}

pub(super) fn release_guarded_owner_at<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    span: ByteSpan,
    arguments: &[ScalarExpression],
    candidates: &[crate::scalar::InvalidationCandidate],
) -> Result<bool, String> {
    let Some(sites) = state.guarded_scalar.as_ref().filter(|sites| !sites.releases.is_empty()) else { return Ok(false); };
    let Some(&(index, alias)) = sites.releases.get(&(span.start, span.end)) else { return Ok(false); };
    let [candidate] = candidates else { return Err("guarded release has no singular owner".into()); };
    let declaration = candidate.place.binding.declaration_span;
    let nodes = state.body_call_nodes.ok_or("guarded release has no prepared lexical operand")?;
    let owner = sites.active[index].ok_or("guarded release has no active owner")?;
    let exact_operand = match (arguments, alias) {
        ([ScalarExpression::CheckedAddress { place: place @ crate::ScalarPlace::Name { name, .. }, .. }], None) =>
            nodes.lexical_place_declaration(place) == Some(declaration)
                && matches!(state.storage.get(name), Some((backing, ty))
                    if *backing == owner.backing && *ty == sites.sites[index].ty),
        ([argument @ ScalarExpression::Name { name, .. }], Some(alias)) =>
            nodes.lexical_expression_declaration(argument) == Some(alias)
                && matches!(state.storage.get(name), Some((_, ScalarType::CheckedReference { inner, .. }))
                    if inner.as_ref() == &sites.sites[index].ty),
        _ => false,
    };
    if !candidate.place.projections.is_empty()
        || sites.declarations.get(&(declaration.start, declaration.end)) != Some(&index)
        || !exact_operand
    { return Err("guarded release differs from its checked backing".into()); }
    let live = owner.live_slot.ok_or("guarded release lacks its lifetime slot")?;
    // Presence and all conflicting loans were resolved on this exact edge.
    // The explicit release consumes the original owner, without a second check.
    state.builder.build_store(live, context.bool_type().const_zero()).map_err(builder_error)?;
    emit_release_proven_owner(state, owner.backing)?;
    Ok(true)
}

pub(super) fn release_guarded_scalar<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    scope: ByteSpan,
) -> Result<(), String> {
    loop {
        let Some(sites) = state.guarded_scalar.as_mut() else { break };
        let Some(&index) = sites.lexical.last() else { break };
        if sites.sites[index].scope != scope { break; }
        sites.lexical.pop();
        let owner = sites.active[index].take().ok_or("missing active fallible cleanup owner")?;
        release_guarded_scalar_owner(context, state, owner)?;
    }
    Ok(())
}

fn release_guarded_scalar_owner<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    owner: GuardedScalarOwner<'ctx>,
) -> Result<(), String> {
    let live = if let Some(slot) = owner.live_slot {
        state.builder.build_load(context.bool_type(), slot, "fallible.owner_live")
            .map_err(builder_error)?.into_int_value()
    } else { owner.present };
    if live.get_zero_extended_constant() == Some(1) {
        return emit_release_proven_owner(state, owner.backing);
    }
    let parent = state.builder.get_insert_block().and_then(|block| block.get_parent())
        .ok_or_else(|| "missing guarded scalar release function".to_owned())?;
    let present = context.append_basic_block(parent, "fallible.release");
    let next = context.append_basic_block(parent, "fallible.released");
    state.builder.build_conditional_branch(live, present, next).map_err(builder_error)?;
    state.builder.position_at_end(present);
    emit_release_proven_owner(state, owner.backing)?;
    state.builder.build_unconditional_branch(next).map_err(builder_error)?;
    state.builder.position_at_end(next);
    Ok(())
}

pub(super) fn emit_runtime_array_allocation<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    element: &ScalarType,
    length: inkwell::values::IntValue<'ctx>,
) -> Result<PointerValue<'ctx>, String> {
    emit_runtime_array_allocation_with_domain(context, state, element, length, false)
}

pub(super) fn emit_runtime_array_allocation_with_domain<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    element: &ScalarType,
    length: inkwell::values::IntValue<'ctx>,
    checked_extent: bool,
) -> Result<PointerValue<'ctx>, String> {
    emit_runtime_array_allocation_with_absence(context, state, element, length, checked_extent, None, false, false)
        .map(|allocation| allocation.backing)
}

pub(super) struct RuntimeArrayConstruction<'ctx> {
    pub(super) backing: PointerValue<'ctx>,
    pub(super) length: inkwell::values::IntValue<'ctx>,
    pub(super) signed: Option<super::memory::SignedRuntimeAddressDomain>,
}

pub(super) fn emit_runtime_array_allocation_with_absence<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    element: &ScalarType,
    length: inkwell::values::IntValue<'ctx>,
    checked_extent: bool,
    relay_unwind: Option<inkwell::basic_block::BasicBlock<'ctx>>,
    private_generated_callable: bool,
    projected_absence: bool,
) -> Result<RuntimeArrayConstruction<'ctx>, String> {
    declare_core_runtime(context, state.module);
    let (element_size, alignment) = if private_generated_callable {
        if !checked_extent || relay_unwind.is_some() || !matches!(element, ScalarType::Callable { .. }) {
            return Err("generated callable allocation requires ordinary signed private entry geometry".into());
        }
        local_callable::generated_entry_layout(state.target_layout)?
    } else {
        allocation_layout(element, state.layouts, state.target_layout)?
    };
    let function = state
        .builder
        .get_insert_block()
        .and_then(|block| block.get_parent())
        .ok_or_else(|| "runtime allocation has no containing function".to_owned())?;
    let guarded_array = projected_absence || state.aggregate.as_ref().is_some_and(|aggregate| aggregate.plan().guarded_array_descriptor_leaf);
    let recover = relay_unwind.is_none()
        && (guarded_array || state.aggregate.as_ref().is_some_and(|aggregate| aggregate.plan().fallible_allocation_leaf));
    let integer = context.i64_type();
    // The checked extent also guarantees the target's signed LLVM pointer
    // index domain. Reuse the constructor's existing size-overflow branch
    // rather than repeating a size/range check at each access.
    let signed = checked_extent.then(|| super::memory::SignedRuntimeAddressDomain::for_construction(
        state.target_layout, element,
    )).transpose()?;
    let max_bytes = signed.map_or(u64::MAX, |domain| domain.max_bytes());
    let limit = (element_size != 0).then(|| max_bytes / element_size).filter(|&limit|
        limit != u64::MAX && !length.get_zero_extended_constant().is_some_and(|constant| constant <= limit));
    let panic_block = ((!recover && relay_unwind.is_none()) || limit.is_some()).then(|| context.append_basic_block(function, "allocation_panic"));
    if let Some(limit) = limit {
        let overflow = state.builder.build_int_compare(
            IntPredicate::UGT, length, integer.const_int(limit, false), "allocation_size_overflow",
        ).map_err(builder_error)?;
        let allocate = context.append_basic_block(function, "allocation_size_valid");
        state.builder.build_conditional_branch(overflow, panic_block.expect("overflow panic block"), allocate)
            .map_err(builder_error)?;
        state.builder.position_at_end(allocate);
    }
    let size = match element_size {
        0 => integer.const_zero(),
        1 => length,
        _ => state.builder.build_int_nuw_mul(
            length, integer.const_int(element_size, false), "allocation_size",
        ).map_err(builder_error)?,
    };
    let continue_block = context.append_basic_block(function, "allocation_continue");
    let allocation_failure = if let Some(unwind) = relay_unwind {
        unwind
    } else if recover {
        context.append_basic_block(function, "allocation_absent")
    } else {
        panic_block.expect("ordinary allocation panic block")
    };
    let allocation = emit_managed_allocation_branch(
        context, state, size, alignment, allocation_failure, continue_block,
    )?;
    if recover {
        state.builder.position_at_end(allocation_failure);
        let absent = if guarded_array { super::aggregate_transfer::array_descriptor_type(context).const_zero() }
            else { sealed_absence_value(context, state)? };
        state.builder.build_return(Some(&absent)).map_err(builder_error)?;
    }
    if let Some(panic_block) = panic_block {
        state.builder.position_at_end(panic_block);
        let panic = state.module.get_function(CORE_SYSTEM_PANIC_SYMBOL)
            .ok_or_else(|| "core system-panic runtime declaration is missing".to_owned())?;
        state.builder.build_call(panic, &[], "system_panic").map_err(builder_error)?;
        state.builder.build_unreachable().map_err(builder_error)?;
    }
    state.builder.position_at_end(continue_block);
    Ok(RuntimeArrayConstruction { backing: allocation, length, signed })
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
) -> Result<(PointerValue<'ctx>, StructValue<'ctx>), String> {
    describe_array_attempt(context, state, element, length, qualifier, AllocationFailure::Nullable)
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
) -> Result<(PointerValue<'ctx>, StructValue<'ctx>), String> {
    let (pointer, release) = emit_physical_backing(context, state, element, length, qualifier, failure)?;
    let length = if matches!(failure, AllocationFailure::Nullable) {
        let present = state.builder.build_is_not_null(pointer, "array_materialized").map_err(builder_error)?;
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
    Ok((pointer, descriptor))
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
    ) -> Result<PointerValue<'ctx>, String> {
        let flag = entry_alloca(state, context.bool_type().into(), "object_release_live")?;
        let present = state.builder.build_is_not_null(self.pointer, "object_materialized")
            .map_err(builder_error)?;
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
        runtime_array::drop_inline_owners(context, state, self.pointer, ty)?;
        runtime_array::call_captured_release(context, state, self.pointer, self.release)?;
        state.builder.build_store(flag, context.bool_type().const_zero()).map_err(builder_error)?;
        state.builder.build_unconditional_branch(resume).map_err(builder_error)?;
        state.builder.position_at_end(resume);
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
) -> Result<NamedObjectStorage<'ctx>, String> {
    let mode = if fallible { AllocationFailure::Nullable } else { AllocationFailure::Panic };
    let (pointer, release) = emit_physical_backing(
        context, state, ty, context.i64_type().const_int(1, false), selection, mode,
    )?;
    let release = match (selection, release) {
        (Some(_), Some(release)) => release,
        (None, None) => default_object_release(context, state)?,
        _ => return Err("physical materialization lost its validated release contract".into()),
    };
    Ok(NamedObjectStorage { pointer, release })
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
) -> Result<(), String> {
    let selection = select_array_allocator(state, receiver.allocator.as_ref())?;
    let storage = materialize_named_object(context, state, &receiver.ty, selection, fallible)?;
    let live = storage.live_flag(context, state)?;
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
        let present = state.builder.build_load(context.bool_type(), live, "object_constructor_destination")
            .map_err(builder_error)?.into_int_value();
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
    Ok(())
}

fn emit_physical_backing<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    element: &ScalarType,
    length: inkwell::values::IntValue<'ctx>,
    qualifier: Option<ArrayAllocatorSelection<'ctx>>,
    failure: AllocationFailure,
) -> Result<(PointerValue<'ctx>, Option<runtime_array::AllocatorRelease<'ctx>>), String> {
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
                emit_authored_std_guard(state, CHECKED_NON_NULL,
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
        return Ok((result, release));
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
    Ok((allocation, release))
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

fn relay_failure_block<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, name: &str,
) -> Result<(inkwell::basic_block::BasicBlock<'ctx>, inkwell::basic_block::BasicBlock<'ctx>), String> {
    let continuation = state.builder.get_insert_block().ok_or("missing sealed relay continuation")?;
    let function = continuation.get_parent().ok_or("missing sealed relay function")?;
    Ok((continuation, context.append_basic_block(function, name)))
}

fn sealed_absence_value<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>,
) -> Result<inkwell::values::StructValue<'ctx>, String> {
    let payload = state.aggregate.as_ref().and_then(|aggregate| aggregate.plan().fallible_allocation_payload.as_ref())
        .ok_or("missing sealed fallible allocation absence payload")?;
    Ok(super::aggregate_transfer::fallible_allocation_result_type(context, payload)?.const_zero())
}

pub(super) fn emit_relay_absence<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
) -> Result<inkwell::basic_block::BasicBlock<'ctx>, String> {
    let (continuation, absent) = relay_failure_block(context, state, "allocation_absent")?;
    state.builder.position_at_end(absent);
    let value = sealed_absence_value(context, state)?;
    state.builder.build_return(Some(&value)).map_err(builder_error)?;
    state.builder.position_at_end(continuation);
    Ok(absent)
}

pub(super) fn emit_relay_unwind<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, pointer: PointerValue<'ctx>,
    prior: inkwell::basic_block::BasicBlock<'ctx>,
) -> Result<inkwell::basic_block::BasicBlock<'ctx>, String> {
    let (continuation, unwind) = relay_failure_block(context, state, "allocation_unwind")?;
    state.builder.position_at_end(unwind);
    emit_release_proven_owner(state, pointer)?;
    state.builder.build_unconditional_branch(prior).map_err(builder_error)?;
    state.builder.position_at_end(continuation);
    Ok(unwind)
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
