//! Closed inline callable bodies for direct prepared fixed-array owners.
#![allow(dead_code)]

use super::*;

#[derive(Debug, Eq, Hash, PartialEq)]
struct AnonymousCallableSite {
    source: SourceIdentity,
    owner: ByteSpan,
    binding: ByteSpan,
    element: ByteSpan,
    body: ByteSpan,
    ordinal: usize,
}

struct AnonymousCallablePool {
    target: ScalarTargetLayout,
    arms: HashMap<AnonymousCallableSite, PreparedAnonymousCallable>,
}

pub(crate) struct PreparedAnonymousCallable {
    prepared: PreparedScalarProject,
    results: reference::ProjectReferenceResults,
    projected: Option<control::ClosedProjectedOwner>,
    required_specializations: BTreeSet<String>,
}

impl PreparedAnonymousCallable {
    pub(crate) fn function(&self) -> &ScalarFunction {
        let ScalarItem::Function(function) = &self.prepared.project().modules[0].items[0]
            else { unreachable!("isolated callable row") };
        function
    }

    pub(crate) fn specializations(&self) -> &BTreeSet<String> { &self.required_specializations }

    pub(crate) fn projected(&self) -> Option<control::ClosedProjectedOwner> { self.projected.clone() }

    pub(crate) fn indexed_tree_shape(&self) -> Option<&control::projected_tree::IndexedTreeShape> {
        self.projected.as_ref()?.result_tree_shape()
    }

    pub(crate) fn cfg(&self) -> &ScalarReferenceCfg {
        self.results.reference_cfg(0, 0, None).expect("isolated callable CFG")
    }

    pub(crate) fn typed_nodes(&self) -> Result<control::CallableBodyCallNodes<'_>, String> {
        self.prepared.bind_callable_body_call_nodes(0, 0, None, &self.function().body)
    }
}

fn scalar(ty: &ScalarType) -> bool {
    matches!(ty, ScalarType::Bool | ScalarType::Char | ScalarType::I8 | ScalarType::I16
        | ScalarType::I32 | ScalarType::I64 | ScalarType::I128 | ScalarType::U8 | ScalarType::U16
        | ScalarType::U32 | ScalarType::U64 | ScalarType::U128 | ScalarType::F32 | ScalarType::F64)
}

pub(super) fn closed_scalar_signature(ty: &ScalarType) -> bool {
    let ScalarType::Callable { parameters, outputs } = ty else { return false; };
    matches!(outputs.outputs.as_slice(), [ScalarOutput { ty, .. }] if scalar(ty)) && parameters.iter().all(scalar)
}

pub(crate) fn inline_tree_signature(ty: &ScalarType) -> bool {
    let ScalarType::Callable { parameters, outputs } = ty else { return false; };
    parameters.iter().all(scalar)
        && matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
            ScalarType::RuntimeArray { element, .. } if matches!(element.as_ref(), ScalarType::Struct(_) | ScalarType::Named { .. })))
}

pub(crate) fn same_inline_tree_signature(left: &ScalarType, right: &ScalarType) -> bool {
    inline_tree_signature(left) && inline_tree_signature(right)
        && scalar_type_identity(left) == scalar_type_identity(right)
}

pub(crate) fn inline_checked_signature(ty: &ScalarType) -> bool {
    let ScalarType::Callable { parameters, outputs } = ty else { return false; };
    parameters.iter().all(scalar)
        && matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
            ScalarType::CheckedReference { inner, .. } if scalar(inner)))
}

pub(crate) fn same_inline_checked_signature(left: &ScalarType, right: &ScalarType) -> bool {
    inline_checked_signature(left) && inline_checked_signature(right)
        && scalar_type_identity(left) == scalar_type_identity(right)
}

pub(super) fn inline_fixed_signature(ty: &ScalarType) -> bool {
    closed_scalar_signature(ty) || inline_tree_signature(ty) || inline_checked_signature(ty)
}

pub(super) fn candidate_fixed_elements(binding: &ScalarBinding) -> Option<&[ScalarExpression]> {
    if binding.receivers.len() != 1 || binding.fallible_assignment.is_some() || binding.is_allocation { return None; }
    let ScalarType::Array { element, length, .. } = &binding.declared_type else { return None; };
    let ScalarExpression::ArrayLiteral { elements, .. } = &binding.value else { return None; };
    if !inline_fixed_signature(element) || *length != elements.len() as u64
        || !elements.iter().any(|item| matches!(item, ScalarExpression::AnonymousCallable { .. }))
    { return None; }
    if !elements.iter().all(|item| matches!(item, ScalarExpression::AnonymousCallable { .. })
        || (closed_scalar_signature(element) && matches!(item, ScalarExpression::Name { .. })))
    { return None; }
    Some(elements)
}

/// Exact authored parent/child corridor for private lexical generation. A
/// regular named factory is a different case; this must be the actual complete
/// initializer, with a single authored return of the nested callable.
pub(super) struct GeneratedCallableCandidate<'a> {
    pub(super) factory: &'a ScalarExpression,
    pub(super) count: &'a ScalarExpression,
    pub(super) child: &'a ScalarExpression,
    pub(super) element: &'a ScalarType,
    pub(super) invocation_index: Option<&'a (String, ByteSpan)>,
}

impl GeneratedCallableCandidate<'_> {
    pub(super) fn factory_signature(&self) -> ScalarType {
        let span = expression_span(self.child);
        ScalarType::Callable {
            parameters: vec![ScalarType::U64],
            outputs: ScalarOutputSequence {
                outputs: vec![ScalarOutput { ty: self.element.clone(), span }],
                span,
            },
        }
    }
}

pub(super) fn candidate_generated_callable(binding: &ScalarBinding) -> Option<GeneratedCallableCandidate<'_>> {
    if binding.receivers.len() != 1 || binding.fallible_assignment.is_some() || binding.is_allocation {
        return None;
    }
    let ScalarExpression::GeneratedArray { factory, count, .. } = &binding.value else { return None; };
    let element = match (&binding.declared_type, count.as_ref()) {
        (ScalarType::Array { element, length, .. }, ScalarExpression::Integer { value, .. })
            if u64::try_from(value).ok() == Some(*length) => element,
        (ScalarType::RuntimeArray { element, .. }, _) => element,
        _ => return None,
    };
    if !closed_scalar_signature(element) { return None; }
    let ScalarExpression::AnonymousCallable { parameters, body, .. } = factory.as_ref() else { return None; };
    let [index] = parameters.as_slice() else { return None; };
    if body.unsafe_context || body.items.len() != 1 || body.final_output_values.len() != 1 {
        return None;
    }
    let (child, _) = body.final_expressions().next()?;
    let ScalarExpression::AnonymousCallable { parameters, body, .. } = child else { return None; };
    let ScalarType::Callable { parameters: inputs, .. } = element.as_ref() else { return None; };
    if parameters.len() != inputs.len() || body.unsafe_context { return None; }
    let invocation_index = (index.0 != "_").then_some(index);
    if invocation_index.is_some_and(|index| parameters.iter().any(|child| child.0 == index.0)) {
        // Do not let the internal transport parameter erase authored lexical
        // shadowing. An unneeded non-underscore formal is not in this family.
        return None;
    }
    Some(GeneratedCallableCandidate { factory, count, child, element, invocation_index })
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct PreparedInlineOwner {
    pub(crate) module: usize,
    pub(crate) item: usize,
    pub(crate) block: usize,
    pub(crate) binding: usize,
    pub(crate) ordinal: usize,
    pub(crate) rank: usize,
}

struct OwnerTiedAnonymousPool {
    outer: PreparedScalarProject,
    outer_references: reference::ProjectReferenceResults,
    arms: BTreeMap<PreparedInlineOwner, PreparedAnonymousCallable>,
}

impl OwnerTiedAnonymousPool {
    fn arm_for(
        &self, module: usize, item: usize, binding: &ScalarBinding, rank: usize,
    ) -> Option<&PreparedAnonymousCallable> {
        let ScalarItem::Function(function) = self.outer.project().modules.get(module)?.items.get(item)?
            else { return None; };
        let nodes = self.outer.bind_callable_body_call_nodes(module, item, None, &function.body).ok()?;
        let (block, position) = nodes.binding_position(binding)?;
        let value = candidate_fixed_elements(binding)?.get(rank)?;
        let ordinal = nodes.expression_ordinal(value)?;
        self.arms.get(&PreparedInlineOwner { module, item, block, binding: position, ordinal, rank })
    }
}

#[cfg(test)]
fn prepare_owner_tied_pool(
    canonical: &CanonicalCstRoot, target: ScalarTargetLayout,
) -> Result<OwnerTiedAnonymousPool, Vec<Diagnostic>> {
    let declarations = derive_scalar_declarations_from_cst(canonical);
    if !declarations.diagnostics.is_empty() { return Err(declarations.diagnostics); }
    let source = declarations.source;
    let mut module = ScalarModule::new(source.clone(), declarations.items, Vec::new());
    module.structs = declarations.structs;
    module.enums = declarations.enums;
    module.target_layout = target;
    let outer = PreparedScalarProject::new(ScalarProject::new(vec![module], vec![source.clone()]))
        .map_err(|error| error.diagnostics.clone())?;
    let checked = analyze_scalar_build(&outer);
    if !checked.diagnostics().is_empty() { return Err(checked.diagnostics().to_vec()); }
    let (outer_references, arms) = checked.into_reference_results_and_inline_arms();
    // The analysis-only entry is not a general collector or a Build mode.
    let authored_count = canonical.root.descendants().filter(|node| node.kind() == SyntaxKind::CallableLiteral).count();
    if arms.len() != authored_count {
        return Err(vec![diagnostic(&source, &canonical.root, "inline callable is outside the admitted direct lexical array owner")]);
    }
    Ok(OwnerTiedAnonymousPool { outer, outer_references, arms })
}

pub(crate) fn actual_inline_element<'a>(
    outer: &'a PreparedScalarProject,
    owner: PreparedInlineOwner,
    nodes: &control::CallableBodyCallNodes<'a>,
) -> Result<&'a ScalarExpression, String> {
    let ScalarItem::Function(fun) = &outer.project().modules[owner.module].items[owner.item]
        else { return Err("inline owner changed its function".into()); };
    let ScalarBlockItem::LocalBinding(binding) = fun.body.items.get(owner.binding)
        .ok_or("inline owner lost its binding")? else { return Err("inline owner changed its binding kind".into()); };
    let value = candidate_fixed_elements(binding).and_then(|values| values.get(owner.rank))
        .ok_or("inline owner lost its element rank")?;
    if nodes.binding_position(binding) != Some((owner.block, owner.binding))
        || nodes.expression_ordinal(value) != Some(owner.ordinal)
        || !matches!(value, ScalarExpression::AnonymousCallable { .. })
    {
        return Err("inline callable no longer belongs to its exact prepared owner".into());
    }
    Ok(value)
}

pub(crate) struct PreparedGeneratedCallable {
    pub(crate) child: PreparedAnonymousCallable,
    pub(crate) captures_index: bool,
}

pub(crate) fn actual_generated_callable<'a>(
    outer: &'a PreparedScalarProject,
    owner: PreparedInlineOwner,
    nodes: &control::CallableBodyCallNodes<'a>,
) -> Result<&'a ScalarExpression, String> {
    let ScalarItem::Function(fun) = &outer.project().modules[owner.module].items[owner.item]
        else { return Err("generated owner changed its function".into()); };
    let Some(ScalarBlockItem::LocalBinding(binding)) = fun.body.items.get(owner.binding)
        else { return Err("generated callable lost its binding".into()); };
    let candidate = candidate_generated_callable(binding)
        .ok_or("generated callable changed its authored initializer")?;
    if nodes.binding_position(binding) != Some((owner.block, owner.binding))
        || nodes.expression_ordinal(candidate.factory) != Some(owner.ordinal) || owner.rank != 0
    { return Err("generated callable changed its exact prepared owner".into()); }
    Ok(&binding.value)
}

pub(super) fn collect_prepared_generated_callables(
    outer: &PreparedScalarProject,
) -> Result<BTreeMap<PreparedInlineOwner, PreparedGeneratedCallable>, Vec<Diagnostic>> {
    let mut arms = BTreeMap::new();
    for (module, actual) in outer.project().modules.iter().enumerate() {
        for (item, value) in actual.items.iter().enumerate() {
            let ScalarItem::Function(fun) = value else { continue; };
            if !fun.generic_parameters.is_empty() || !fun.overload_arms.is_empty() { continue; }
            let runtime_owners: HashSet<_> = fun.body.items.iter().filter_map(|item| {
                let ScalarBlockItem::LocalBinding(binding) = item else { return None; };
                matches!(binding.declared_type, ScalarType::RuntimeArray { .. })
                    .then(|| candidate_generated_callable(binding).map(|_| binding.name_span)).flatten()
            }).collect();
            let mut nodes = None;
            for value in &fun.body.items {
                let ScalarBlockItem::LocalBinding(binding) = value else { continue; };
                let Some(candidate) = candidate_generated_callable(binding) else { continue; };
                if nodes.is_none() {
                    let bound = outer.bind_callable_body_call_nodes(module, item, None, &fun.body)
                        .map_err(|_| vec![arm_diagnostic(&actual.source, fun.span, "missing prepared generated callable owner")])?;
                    if !runtime_owners.is_empty() && !bound.generated_runtime_callable_uses_are_closed(&fun.body, &runtime_owners) {
                        return Err(vec![arm_diagnostic(&actual.source, fun.span,
                            "a generated runtime callable owner allows only direct checked selection or an immediate array_len observation")]);
                    }
                    nodes = Some(bound);
                }
                let nodes = nodes.as_ref().expect("bound generated callable owner");
                let invalid = || vec![arm_diagnostic(&actual.source, binding.span, "missing exact generated callable binding or count")];
                let (block, position) = nodes.binding_position(binding).ok_or_else(invalid)?;
                let ordinal = nodes.expression_ordinal(candidate.factory).ok_or_else(invalid)?;
                if nodes.checked_expression_type(&binding.value) != Some(&binding.declared_type)
                    || nodes.checked_expression_type(candidate.factory) != Some(&candidate.factory_signature())
                    || nodes.checked_expression_type(candidate.count) != Some(&ScalarType::U64)
                { return Err(invalid()); }
                let key = PreparedInlineOwner { module, item, block, binding: position, ordinal, rank: 0 };
                let child = check_isolated_arm_with_capture(&actual.source, candidate.child.clone(),
                    candidate.element.clone(), actual.target_layout, candidate.invocation_index)?;
                if arms.insert(key, PreparedGeneratedCallable { child, captures_index: candidate.invocation_index.is_some() }).is_some() {
                    return Err(invalid());
                }
            }
        }
    }
    Ok(arms)
}

fn indexed_factory_declarations(module: &ScalarModule) -> HashMap<&str, (&ScalarItem, ByteSpan)> {
    module.items.iter().filter_map(|item| {
        let ScalarItem::Function(function) = item else { return None; };
        (function.generic_parameters.is_empty() && function.overload_arms.is_empty()
            && !function.body.unsafe_context && closed_scalar_signature(&function.signature))
            .then_some((function.name.as_str(), (item, function.name_span)))
    }).collect()
}

fn indexed_tree_factories(
    module: &ScalarModule, body: &ScalarBlock, declarations: &HashMap<&str, (&ScalarItem, ByteSpan)>,
) -> IsolatedDependencies {
    // Only generated-array initializers in the actual arm's own lexical
    // blocks may request helper declarations. A nested callable owns a
    // different scope and contributes no dependencies to its parent.
    enum Work<'a> { Block(&'a ScalarBlock), Expression(&'a ScalarExpression), Place(&'a ScalarPlace) }
    let mut work = vec![Work::Block(body)];
    let mut wanted = BTreeSet::new();
    while let Some(next) = work.pop() {
        match next {
            Work::Block(block) => {
                for item in &block.items {
                    match item {
                        ScalarBlockItem::LocalFunction(_) => {},
                        ScalarBlockItem::LocalBinding(binding) => {
                            if let (ScalarType::RuntimeArray { .. }, ScalarExpression::GeneratedArray { factory, .. }) =
                                (&binding.declared_type, &binding.value) {
                                if let ScalarExpression::Name { name, .. } = factory.as_ref() {
                                    wanted.insert(name.as_str());
                                }
                            }
                            work.push(Work::Expression(&binding.value));
                        }
                        ScalarBlockItem::Expression(expression) => work.push(Work::Expression(expression)),
                        ScalarBlockItem::Assignment(assignment) => {
                            work.extend(assignment.values.iter().map(Work::Expression));
                            work.extend(assignment.targets.iter().map(|target| Work::Place(&target.place)));
                        }
                    }
                }
            }
            Work::Expression(expression) => match expression {
                ScalarExpression::If { condition, then_branch, else_branch, .. } => {
                    work.push(Work::Expression(condition));
                    work.push(Work::Block(then_branch));
                    work.push(Work::Block(else_branch));
                }
                ScalarExpression::UnitIf { condition, then_branch, .. } => {
                    work.push(Work::Expression(condition));
                    work.push(Work::Block(then_branch));
                }
                ScalarExpression::Block(block) => work.push(Work::Block(block)),
                ScalarExpression::Binary { left, right, .. } => {
                    work.push(Work::Expression(left));
                    work.push(Work::Expression(right));
                }
                ScalarExpression::Unary { operand, .. } | ScalarExpression::ValueField { receiver: operand, .. } =>
                    work.push(Work::Expression(operand)),
                ScalarExpression::Call { arguments, .. } => work.extend(arguments.iter().map(Work::Expression)),
                ScalarExpression::IndexedInvoke { selected, arguments, .. } => {
                    work.push(Work::Expression(selected));
                    work.extend(arguments.iter().map(Work::Expression));
                }
                ScalarExpression::StructLiteral { fields, .. } =>
                    work.extend(fields.iter().map(|field| Work::Expression(&field.value))),
                ScalarExpression::ArrayLiteral { elements, .. } => work.extend(elements.iter().map(Work::Expression)),
                ScalarExpression::GeneratedArray { factory, count, .. } => {
                    work.push(Work::Expression(factory));
                    work.push(Work::Expression(count));
                }
                ScalarExpression::RawAddress { place, .. } | ScalarExpression::CheckedAddress { place, .. }
                | ScalarExpression::Dereference { place, .. } | ScalarExpression::IndexedRead { place, .. } =>
                    work.push(Work::Place(place)),
                _ => {}
            },
            Work::Place(place) => match place {
                ScalarPlace::Name { .. } | ScalarPlace::Contextual { .. } => {}
                ScalarPlace::Field { base, .. } => work.push(Work::Place(base)),
                ScalarPlace::Dereference { pointer, .. } => work.push(Work::Expression(pointer)),
                ScalarPlace::Index { base, index, .. } => {
                    work.push(Work::Place(base));
                    work.push(Work::Expression(index));
                }
            },
        }
    }
    let mut result = IsolatedDependencies::default();
    for name in wanted {
        if let Some(&(item, span)) = declarations.get(name) {
            result.factories.insert(SourceSpan::new(module.source.clone(), span));
            result.same_source.push(item.clone());
        }
    }
    result
}

pub(super) fn collect_prepared_inline_arms(
    outer: &PreparedScalarProject,
) -> Result<BTreeMap<PreparedInlineOwner, PreparedAnonymousCallable>, Vec<Diagnostic>> {
    let mut arms = BTreeMap::new();
    for (module, actual) in outer.project().modules.iter().enumerate() {
        let mut indexed_factories = None;
        for (item, value) in actual.items.iter().enumerate() {
            let ScalarItem::Function(fun) = value else { continue; };
            if !fun.generic_parameters.is_empty() || !fun.overload_arms.is_empty() { continue; }
            let source = &actual.source;
            let target = actual.target_layout;
            let candidates = fun.body.items.iter().filter_map(|item| match item {
                ScalarBlockItem::LocalBinding(binding) => candidate_fixed_elements(binding).map(|elements| (binding, elements)),
                _ => None,
            }).collect::<Vec<_>>();
            if candidates.is_empty() { continue; }
            let nodes = outer.bind_callable_body_call_nodes(module, item, None, &fun.body)
                .map_err(|_| vec![arm_diagnostic(source, fun.span, "missing prepared inline callable owner")])?;
            for (binding, values) in candidates {
                let (block, position) = nodes.binding_position(binding)
                    .ok_or_else(|| vec![arm_diagnostic(source, binding.span, "missing prepared inline callable binding")])?;
                let ScalarType::Array { element, .. } = &binding.declared_type else { unreachable!("typed fixed array"); };
                for (rank, value) in values.iter().enumerate() {
                    if !matches!(value, ScalarExpression::AnonymousCallable { .. }) { continue; }
                    let ordinal = nodes.expression_ordinal(value)
                        .filter(|_| nodes.checked_expression_type(value) == Some(element.as_ref()))
                        .ok_or_else(|| vec![arm_diagnostic(source, expression_span(value), "missing actual typed inline callable element")])?;
                    let key = PreparedInlineOwner { module, item, block, binding: position, ordinal, rank };
                    let ScalarExpression::AnonymousCallable { body, .. } = value else { unreachable!() };
                    // Standard projected allocation is prepared from an actual
                    // root declaration. Other scalar arms need no layout context.
                    let owning_result = inline_tree_signature(element) || inline_checked_signature(element);
                    let has_owner = owning_result || body.items.iter().any(|item| matches!(item,
                        ScalarBlockItem::LocalBinding(binding) if binding.is_allocation
                            && matches!(binding.declared_type, ScalarType::RuntimeArray { .. })));
                    let arm = check_isolated_arm_with_declarations(source, value.clone(), element.as_ref().clone(),
                        target, None, if has_owner { &actual.structs } else { &[] },
                        if has_owner { outer.checked_access() } else { None },
                        if owning_result {
                            indexed_tree_factories(actual, body, indexed_factories.get_or_insert_with(|| indexed_factory_declarations(actual)))
                        } else { Default::default() })?;
                    if arms.insert(key, arm).is_some() {
                        return Err(vec![arm_diagnostic(source, expression_span(value), "duplicate prepared inline callable element")]);
                    }
                }
            }
        }
    }
    Ok(arms)
}

pub(super) type InlineTreeCalls = BTreeMap<reference::aggregate::BodyKey, InlineTreeBody>;

pub(super) struct InlineTreeBody {
    pub(super) calls: BTreeMap<usize, control::projected_tree::IndexedTreeShape>,
    pub(super) table_operations: BTreeSet<usize>,
}

fn inline_tree_receipt_shape(
    shape: &control::projected_tree::IndexedTreeShape,
    owner: &ScalarFunction, table: &ScalarBinding,
) -> control::projected_tree::IndexedTreeShape {
    let mut shape = shape.clone();
    let authored = std::mem::take(&mut shape.formal_rows);
    for node in &mut shape.nodes {
        let control::IndexedOwnerRow::Stable(binding) = &node.row else { continue; };
        let Some(&formal) = authored.get(binding) else { continue; };
        let mut normalized = binding.clone();
        normalized.function_span = owner.span;
        normalized.declaration_span = table.name_span;
        normalized.block_span = owner.body.span;
        normalized.kind = ReferenceBindingKind::ProjectedTreeFormalLane { formal, lane: 0 };
        shape.formal_rows.insert(normalized.clone(), formal);
        node.row = control::IndexedOwnerRow::Stable(normalized);
    }
    shape
}

pub(super) fn collect_prepared_inline_tree_calls(
    outer: &PreparedScalarProject,
    arms: &mut BTreeMap<PreparedInlineOwner, PreparedAnonymousCallable>,
) -> Result<InlineTreeCalls, Vec<Diagnostic>> {
    use control::projected_tree::IndexedTreeShape;
    let mut tables = BTreeMap::<(usize, usize), HashMap<ByteSpan, (u64, Vec<(PreparedInlineOwner, IndexedTreeShape)>)>>::new();
    for (owner, arm) in &*arms {
        let Some(shape) = arm.indexed_tree_shape() else { continue; };
        let row = &outer.project().modules[owner.module];
        let missing = || vec![arm_diagnostic(&row.source, arm.function().span, "missing exact indexed tree table binding")];
        let Some(ScalarItem::Function(function)) = row.items.get(owner.item) else { return Err(missing()); };
        let Some(ScalarBlockItem::LocalBinding(binding)) = function.body.items.get(owner.binding) else { return Err(missing()); };
        let ScalarType::Array { length, .. } = &binding.declared_type else { return Err(missing()); };
        let shape = inline_tree_receipt_shape(shape, function, binding);
        let existing = tables.entry((owner.module, owner.item)).or_default()
            .entry(binding.name_span).or_insert_with(|| (*length, Vec::new()));
        if existing.0 != *length || u64::try_from(owner.rank).ok().is_none_or(|rank| rank >= *length)
            || owner.rank != existing.1.len()
        { return Err(missing()); }
        existing.1.push((*owner, shape));
    }
    let mut selected = BTreeMap::new();
    for ((module, item), tables) in tables {
        let row = &outer.project().modules[module];
        let ScalarItem::Function(function) = &row.items[item] else { unreachable!("proved indexed tree table owner") };
        let open = || vec![arm_diagnostic(&row.source, function.span, "inline owning callable table has an unclosed use")];
        let nodes = outer.bind_callable_body_call_nodes(module, item, None, &function.body).map_err(|_| open())?;
        let keys = tables.keys().copied().collect();
        let (calls, table_operations) = nodes.inline_tree_selected_calls(&function.body, &keys).ok_or_else(open)?;
        let mut table_shapes = HashMap::new();
        for (table, (length, members)) in tables {
            let incompatible = || vec![arm_diagnostic(&row.source, table, "inline indexed tree alternatives do not have one exact receipt ABI")];
            if u64::try_from(members.len()) != Ok(length) { return Err(incompatible()); }
            let first = &members.first().ok_or_else(incompatible)?.1;
            let common = if members.iter().all(|(_, shape)| shape == first) {
                first.clone()
            } else {
                let (merged, projection) = control::projected_tree::unify_receipt_alternatives(members.iter().map(|(id, shape)| (*id, shape)))
                    .ok_or_else(incompatible)?;
                for (member, mapping) in projection {
                    arms.get_mut(&member).and_then(|arm| arm.projected.as_mut())
                        .ok_or_else(incompatible)?.inline_tree_abi = Some(mapping);
                }
                merged
            };
            table_shapes.insert(table, common);
        }
        let shaped = calls.into_iter().map(|(call, table)| Ok((call, table_shapes.get(&table).ok_or_else(open)?.clone())))
            .collect::<Result<_, Vec<Diagnostic>>>()?;
        selected.insert((module, item, None), InlineTreeBody { calls: shaped, table_operations });
    }
    Ok(selected)
}

pub(super) struct InlineCheckedBody {
    pub(super) calls: BTreeMap<usize, std::sync::Arc<[ReferenceOrigin]>>,
    pub(super) direct: BTreeMap<usize, ReferenceBindingId>,
    pub(super) table_operations: BTreeSet<usize>,
}

pub(super) type InlineCheckedCalls =
    BTreeMap<reference::aggregate::BodyKey, std::sync::Arc<InlineCheckedBody>>;

pub(super) fn collect_prepared_inline_checked_calls(
    outer: &PreparedScalarProject,
    arms: &BTreeMap<PreparedInlineOwner, PreparedAnonymousCallable>,
) -> Result<InlineCheckedCalls, Vec<Diagnostic>> {
    let mut tables = BTreeMap::<(usize, usize), HashMap<ByteSpan, (u64, usize, Option<ReferenceOrigin>, Vec<ReferenceOrigin>)>>::new();
    for (owner, arm) in arms {
        if !inline_checked_signature(&arm.function().signature) { continue; }
        let row = &outer.project().modules[owner.module];
        let invalid = || vec![arm_diagnostic(&row.source, arm.function().span, "missing exact checked callable table member")];
        let _plan = arm.projected.as_ref().ok_or_else(invalid)?;
        let ScalarType::Callable { outputs, .. } = &arm.function().signature else { return Err(invalid()); };
        let [output] = outputs.outputs.as_slice() else { return Err(invalid()); };
        let ScalarType::CheckedReference { mutability, .. } = &output.ty else { return Err(invalid()); };
        let cfg = arm.cfg();
        let mut returns = cfg.points.iter().filter(|point| matches!(point.kind,
            CfgPointKind::ReturnOutput { output: 0, checked: true, .. }));
        let origins = returns.next().and_then(|point| point.possible_origins.as_ref()).ok_or_else(invalid)?;
        if returns.next().is_some() || origins.is_empty() { return Err(invalid()); }

        let ScalarItem::Function(function) = &row.items[owner.item] else { return Err(invalid()); };
        let Some(ScalarBlockItem::LocalBinding(binding)) = function.body.items.get(owner.binding) else {
            return Err(invalid());
        };
        let ScalarType::Array { element, length, .. } = &binding.declared_type else { return Err(invalid()); };
        if scalar_type_identity(element) != scalar_type_identity(&arm.function().signature) {
            return Err(invalid());
        }
        let cohort = tables.entry((owner.module, owner.item)).or_default()
            .entry(binding.name_span).or_insert((*length, 0, None, Vec::new()));
        if *length != cohort.0 || u64::try_from(owner.rank).ok().is_none_or(|rank| rank >= *length)
            || owner.rank != cohort.1
        {
            return Err(invalid());
        }
        cohort.1 += 1;
        for origin in origins {
            match &cfg.facts[origin.0] {
                actual @ ReferenceOrigin::Fresh { loan, .. }
                    if loan.mode == *mutability => cohort.3.push(actual.clone()),
                actual @ ReferenceOrigin::Null { .. } if cohort.2.is_none() => cohort.2 = Some(actual.clone()),
                ReferenceOrigin::Null { .. } => {},
                _ => return Err(invalid()),
            }
        }
    }
    let mut selected = BTreeMap::new();
    for ((module, item), tables) in tables {
        let row = &outer.project().modules[module];
        let ScalarItem::Function(function) = &row.items[item] else { unreachable!("authored checked table owner") };
        let open = || vec![arm_diagnostic(&row.source, function.span, "inline checked callable table has an unclosed use")];
        if tables.values().any(|(expected, actual, _, _)| u64::try_from(*actual) != Ok(*expected)) {
            return Err(open());
        }
        let nodes = outer.bind_callable_body_call_nodes(module, item, None, &function.body).map_err(|_| open())?;
        let keys = tables.keys().copied().collect();
        let selections = nodes.inline_owned_result_selected_calls(
            &function.body, &keys, inline_checked_signature,
            same_inline_checked_signature, true,
        ).ok_or_else(open)?;
        let mut origins = HashMap::new();
        for (table, (_, _, nullable, mut actual)) in tables {
            if actual.is_empty() { return Err(open()); }
            actual.extend(nullable);
            origins.insert(table, std::sync::Arc::<[ReferenceOrigin]>::from(actual));
        }
        let calls = selections.calls.into_iter().map(|(ordinal, table)| (ordinal, origins[&table].clone())).collect();
        selected.insert((module, item, None), std::sync::Arc::new(InlineCheckedBody { calls, direct: selections.direct, table_operations: selections.table_operations }));
    }
    Ok(selected)
}

fn diagnostic(source: &SourceIdentity, at: &CstNode, message: &str) -> Diagnostic {
    arm_diagnostic(source, wosy_syntax::byte_span(at), message)
}

fn arm_diagnostic(source: &SourceIdentity, at: ByteSpan, message: &str) -> Diagnostic {
    Diagnostic {
        code: "B0003".to_owned(), severity: DiagnosticSeverity::Error, message: message.to_owned(),
        labels: vec![DiagnosticLabel { kind: DiagnosticLabelKind::Primary,
            span: SourceSpan::new(source.clone(), at), message: message.to_owned() }],
        notes: Vec::new(),
    }
}

fn declaration_context(array: &CstNode) -> Option<(CstNode, CstNode, ScalarType, u64)> {
    let owner = array.ancestors().find(|node| node.kind() == SyntaxKind::FunctionDecl)?;
    let binding = array.ancestors().find(|node| node.kind() == SyntaxKind::LocalBinding)?;
    let outputs = binding.children().find(|node| node.kind() == SyntaxKind::OutputList)?;
    let mut values = outputs.children();
    let value = values.next()?;
    // The fixed list must be the entire initializer, not a nested array or
    // argument. Equal authored spans exclude wrappers carrying other tokens.
    if values.next().is_some() || wosy_syntax::byte_span(array) != wosy_syntax::byte_span(&value)
        || !array.ancestors().any(|node| node == value)
    { return None; }
    let receivers = binding.children().find(|node| node.kind() == SyntaxKind::ReceiverList)?;
    let mut receivers = receivers.children();
    let receiver = receivers.next()?;
    if receivers.next().is_some() { return None; }
    let ty = derive_type(&receiver.children().next()?);
    let ScalarType::Array { element, length, .. } = ty else { return None; };
    inline_fixed_signature(element.as_ref())
        .then_some((owner, binding, *element, length))
}

fn prepare_anonymous_pool(
    canonical: &CanonicalCstRoot, target: ScalarTargetLayout,
) -> Result<AnonymousCallablePool, Vec<Diagnostic>> {
    let source = &canonical.source;
    let mut pool = AnonymousCallablePool { target, arms: HashMap::new() };
    for array in canonical.root.descendants().filter(|node| node.kind() == SyntaxKind::ArrayLiteral) {
        if !array.children().any(|node| node.kind() == SyntaxKind::CallableLiteral) { continue; }
        let Some((owner, binding, signature, length)) = declaration_context(&array) else {
            return Err(vec![diagnostic(source, &array, "inline callables require a complete lexical fixed array with a scalar signature")]);
        };
        let elements = array.children().collect::<Vec<_>>();
        if length != elements.len() as u64 || elements.iter().any(|node| node.kind() != SyntaxKind::CallableLiteral) {
            return Err(vec![diagnostic(source, &array, "anonymous callable pool requires a complete inline list")]);
        }
        for (ordinal, literal) in elements.into_iter().enumerate() {
            let body = literal.children().find(|node| node.kind() == SyntaxKind::Block).expect("authored callable body");
            if body.descendants().any(|node| matches!(node.kind(),
                SyntaxKind::CallableLiteral | SyntaxKind::InvalidTemporaryPlace))
            {
                return Err(vec![diagnostic(source, &literal, "nested inline callables are not in this closed scalar pool")]);
            }
            let key = AnonymousCallableSite { source: source.clone(), owner: wosy_syntax::byte_span(&owner),
                binding: wosy_syntax::byte_span(&binding), element: wosy_syntax::byte_span(&literal),
                body: wosy_syntax::byte_span(&body), ordinal };
            let authored = derive_expression(&literal);
            let checked = check_isolated_arm(source, authored, signature.clone(), target)?;
            if pool.arms.insert(key, checked).is_some() {
                return Err(vec![diagnostic(source, &literal, "duplicate anonymous callable occurrence")]);
            }
        }
    }
    Ok(pool)
}

// These are actual checked occurrences in the isolated anonymous definition.
// A scalar ABI cannot export a reference; every admitted loan and dereference
// must name one of this definition's own lexical bindings.
fn closed_anonymous_scalar_locals(arm: &ScalarFunction, cfg: &ScalarReferenceCfg) -> bool {
    use CfgPointKind as K;
    if !closed_scalar_signature(&arm.signature) || arm.body.unsafe_context || !cfg.allocations.is_empty() {
        return false;
    }
    let locals: HashSet<_> = cfg.points.iter().filter_map(|point| match &point.kind {
        K::Bind { binding } if binding.function_span == arm.span => Some(binding),
        _ => None,
    }).collect();
    let parameters: HashSet<_> = arm.parameter_spans.iter().copied().collect();
    let belongs = |binding: &ReferenceBindingId| locals.contains(binding)
        || (binding.function_span == arm.span && parameters.contains(&binding.declaration_span));
    let own = |place: &ReferencePlaceId| belongs(&place.binding) && place.projections.is_empty();
    let issues: HashMap<_, _> = cfg.points.iter().filter_map(|point| match &point.kind {
        K::Borrow { place, loan } if own(place) && loan.origin_place == *place && loan.parent.is_none() =>
            Some((loan.creation_span, (point.id, loan))),
        _ => None,
    }).collect();
    let issued_to_local = |loan: &ReferenceLoanId, binding: &ReferenceBindingId, pointer: CfgPointId| {
        *binding == loan.origin_place.binding &&
            issues.get(&loan.creation_span).is_some_and(|(issued, exact)|
                *issued < pointer && *exact == loan)
    };
    let local_write = |point: &ReferenceFlowPoint| match &point.kind {
        K::Assign { target, rhs_point, .. } => *rhs_point < point.id && own(target),
        K::AssignThrough { place: ScalarPlace::Dereference { .. }, pointer_point, rhs_point, candidates, .. } =>
            *pointer_point < point.id && *rhs_point < point.id && !candidates.is_empty()
                && candidates.iter().all(|candidate|
                    candidate.loan.mode == ScalarReferenceMutability::Mutable
                        && issued_to_local(&candidate.loan, &candidate.place.binding, *pointer_point)
                        && match candidate.place.projections.as_slice() {
                            [] => true,
                            [ReferencePlaceProjection::Dereference(actual)] => actual.as_ref() == &candidate.loan,
                            _ => false,
                        }),
        _ => false,
    };
    let mut returns = 0;
    cfg.points.iter().all(|point| match &point.kind {
        K::Entry | K::ScopeEnter | K::ScopeExit | K::Return | K::Branch { .. } | K::Join => true,
        K::ReturnOutput { output: 0, checked: false, .. } => { returns += 1; true }
        K::Bind { binding } | K::Read { binding } => belongs(binding),
        K::Borrow { place, loan } => own(place) && loan.origin_place == *place && loan.parent.is_none(),
        K::ReadPlace { place: ScalarPlace::Dereference { .. }, pointer_point: Some(pointer), candidates, .. } =>
            *pointer < point.id && !candidates.is_empty() && candidates.iter().all(|candidate| {
                let [ReferencePlaceProjection::Dereference(loan)] = candidate.projections.as_slice()
                    else { return false; };
                issued_to_local(loan, &candidate.binding, *pointer)
            }),
        K::Assign { .. } | K::AssignThrough { .. } => local_write(point),
        K::CaptureAssignmentPrevious { writes } => !writes.is_empty() && writes.iter().all(|write|
            point.id < *write && cfg.points.get(write.0).is_some_and(local_write)),
        K::Evaluate(expression) => matches!(expression,
            ScalarExpression::Integer { .. } | ScalarExpression::Float { .. }
            | ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. }
            | ScalarExpression::Binary { operator: BinaryOperator::Add | BinaryOperator::Subtract
                | BinaryOperator::Multiply | BinaryOperator::Equal | BinaryOperator::NotEqual, .. }
            | ScalarExpression::Unary { .. }),
        _ => false,
    }) && returns == 1
}

fn check_isolated_arm(
    source: &SourceIdentity, expression: ScalarExpression, signature: ScalarType,
    target: ScalarTargetLayout,
) -> Result<PreparedAnonymousCallable, Vec<Diagnostic>> {
    check_isolated_arm_with_capture(source, expression, signature, target, None)
}

fn check_isolated_arm_with_capture(
    source: &SourceIdentity, expression: ScalarExpression, signature: ScalarType,
    target: ScalarTargetLayout, capture: Option<&(String, ByteSpan)>,
) -> Result<PreparedAnonymousCallable, Vec<Diagnostic>> {
    check_isolated_arm_with_declarations(source, expression, signature, target, capture, &[], None, Default::default())
}

fn check_isolated_arm_with_declarations(
    source: &SourceIdentity, expression: ScalarExpression, mut signature: ScalarType,
    target: ScalarTargetLayout, capture: Option<&(String, ByteSpan)>,
    structs: &[ScalarStruct], access: Option<&static_calls::CheckedAccessDeclarations>,
    dependencies: IsolatedDependencies,
) -> Result<PreparedAnonymousCallable, Vec<Diagnostic>> {
    let ScalarType::Callable { parameters: inputs, outputs } = &mut signature else { unreachable!("sealed scalar signature") };
    let ScalarExpression::AnonymousCallable { parameters: mut authored, body, span } = expression
        else { unreachable!("authored anonymous callable") };
    if authored.len() != inputs.len() {
        return Err(vec![arm_diagnostic(source, span, "inline callable parameter count differs from its array element signature")]);
    }
    if let Some(capture) = capture {
        // Only the authenticated authored factory formal is in this scope.
        // Its value is a private ABI input, not an added source argument.
        inputs.insert(0, ScalarType::U64);
        authored.insert(0, capture.clone());
    }
    let (parameters, parameter_spans) = authored.into_iter().unzip();
    let mut body = *body;
    for (value, output) in body.final_output_values.iter_mut().zip(&outputs.outputs) {
        value.ty = output.ty.clone();
    }
    // This adapter is never added to the authored project or emitted. Empty
    // spelling is not lexable, so it cannot shadow a name or be called.
    let arm = ScalarFunction { name: String::new(), name_span: span, signature, parameters,
        parameter_spans, body, span, generic_parameters: Vec::new(), overload_arms: Vec::new(), runtime_enum_match: None,
        reference_cfg: ScalarReferenceCfg {
            facts: Vec::new(), points: Vec::new(), initial_points: Vec::new(), allocations: BTreeSet::new(),
            array_receiver_release_candidates: Default::default(),
            nominal_qualified_owners: Default::default(), kinded_region_plan: None,
            regional_receiving_pairs: Vec::new(), regional_borrowed_pairs: Vec::new(),
            regional_return_pairs: Vec::new(), regional_borrowed_returns: Vec::new(),
            unwritten_raw_bindings: Default::default(), fallible_array_declarations: Vec::new(),
            fallible_array_guards: Vec::new(), indirect_checked_returns: Default::default(),
            specialized_policies: Vec::new(), observed_runtime_allocations: None, guarded_scalar_allocation: None,
            primary_call_points: HashMap::new(), runtime_array_read_sites: HashMap::new(),
            runtime_array_child_sites: Vec::new(), runtime_array_exclusive_sites: HashMap::new(),
            runtime_array_field_sites: HashMap::new(),
            checked_retirement: None,
            raw_indexed_array_roots: Default::default(),
        },
    };
    check_isolated_definition(source, arm, target, structs, access, false, dependencies, &|_, _| None)
}

// The LLVM reservation supplies an exact resolved declaration and selected
// concrete signature and its substitution row. A callable referring to other
// module definitions is not certified by this isolated reconstruction.
pub(crate) fn prepare_projected_specialization(
    module: &ScalarModule, specialized: &ScalarFunction, substitutions: &BTreeMap<String, ScalarType>,
    access: &static_calls::CheckedAccessDeclarations,
    build: &ScalarBuildValidation<'_>, template_cfg: &ScalarReferenceCfg,
    resolve_specialization: &impl Fn(&SourceSpan, &[ScalarTypeArgument]) -> Option<String>,
) -> Option<PreparedAnonymousCallable> {
    if !specialized.generic_parameters.is_empty() || !specialized.overload_arms.is_empty()
        || !closed_scalar_signature(&specialized.signature)
        || !specialized.body.items.iter().any(|item| matches!(item,
            ScalarBlockItem::LocalBinding(binding) if binding.is_allocation
                && matches!(binding.declared_type, ScalarType::RuntimeArray { .. })))
    { return None; }
    let mut definition = specialized.clone();
    definition.name.clear();
    definition.name_span = definition.span;
    super::resolution::substitute_projected_body_types(&mut definition.body, substitutions);
    let ScalarType::Callable { outputs, .. } = &definition.signature else { return None; };
    for (value, output) in definition.body.final_output_values.iter_mut().zip(&outputs.outputs) {
        value.ty = output.ty.clone();
    }
    let dependencies = isolated_scalar_dependencies(module, build, template_cfg)?;
    check_isolated_definition(&module.source, definition, module.target_layout,
        &module.structs, Some(access), true, dependencies, resolve_specialization).ok()
}

#[derive(Default)]
struct IsolatedDependencies {
    same_source: Vec<ScalarItem>,
    namespaces: Vec<ScalarNamespaceBinding>,
    other: Vec<ScalarModule>,
    calls: HashSet<SourceSpan>,
    generic_declarations: HashSet<SourceSpan>,
    factories: HashSet<SourceSpan>,
}

// Use only real, immutable callable declarations selected by the actual
// checked source call. The allowed effect is independent scalar computation;
// exact typing and the selected declaration are checked again in isolation.
fn isolated_scalar_dependencies(
    module: &ScalarModule, build: &ScalarBuildValidation<'_>, cfg: &ScalarReferenceCfg,
) -> Option<IsolatedDependencies> {
    let mut selected = IsolatedDependencies::default();
    let mut by_module = BTreeMap::<usize, Vec<ScalarItem>>::new();
    let project = build.prepared().project();
    let mut pending = vec![cfg];
    while let Some(body) = pending.pop() {
        for point in &body.initial_points {
            let CfgPointKind::Call { output: 0, expression: ScalarExpression::Call { type_arguments, .. },
                target: ResolvedCallTarget::ModuleCallable { source, declaration_span,
                    concrete: ConcreteCallSelection::Declaration }, .. } = &point.kind else { continue; };
            let id = SourceSpan::new(source.clone(), *declaration_span);
            if selected.calls.contains(&id) || selected.generic_declarations.contains(&id) { continue; }
            let (ordinal, row) = project.modules.iter().enumerate().find(|(_, row)| &row.source == source)?;
            let (item, callee) = row.items.iter().enumerate().find_map(|(i, candidate)| match candidate {
                ScalarItem::Function(fun) if fun.name_span == *declaration_span => Some((i, fun)),
                _ => None,
            })?;
            if !callee.overload_arms.is_empty() || callee.body.unsafe_context { continue; }
            let checked = build.reference_cfg(ordinal, item, None)?;
            if type_arguments.is_empty() {
                if !callee.generic_parameters.is_empty()
                    || (!crate::llvm::closed_scalar_target(callee, checked)
                        && !closed_anonymous_scalar_locals(callee, checked))
                { continue; }
                selected.calls.insert(id);
            } else {
                if callee.generic_parameters.len() != type_arguments.len() { continue; }
                selected.generic_declarations.insert(id);
                pending.push(checked);
            }
            let item = ScalarItem::Function(callee.clone());
            if source == &module.source { selected.same_source.push(item); }
            else { by_module.entry(ordinal).or_default().push(item); }
        }
    }
    let includes: HashSet<_> = by_module.keys().map(|&ordinal| &project.modules[ordinal].source)
        .chain(std::iter::once(&module.source)).collect();
    for (&ordinal, _) in &by_module {
        let source = &project.modules[ordinal].source;
        selected.namespaces.extend(module.namespace_bindings.iter().filter(|ns| &ns.target == source).cloned());
    }
    for (ordinal, items) in by_module {
        let row = &project.modules[ordinal];
        let namespaces = row.namespace_bindings.iter().filter(|ns| includes.contains(&ns.target)).cloned().collect();
        let mut dependency = ScalarModule::new(row.source.clone(), items, namespaces);
        dependency.target_layout = module.target_layout;
        dependency.layouts = ScalarTargetLayouts::new(module.target_layout);
        selected.other.push(dependency);
    }
    Some(selected)
}

pub(crate) fn exact_specialization_arguments(actual: &[ScalarTypeArgument], expected: &[ScalarType]) -> bool {
    actual.len() == expected.len() && actual.iter().zip(expected).all(|(a, e)|
        scalar_type_identity(&a.ty) == scalar_type_identity(e))
}

fn check_isolated_definition(
    source: &SourceIdentity, arm: ScalarFunction, target: ScalarTargetLayout,
    structs: &[ScalarStruct], access: Option<&static_calls::CheckedAccessDeclarations>, require_projection: bool,
    dependencies: IsolatedDependencies,
    resolve_specialization: &impl Fn(&SourceSpan, &[ScalarTypeArgument]) -> Option<String>,
) -> Result<PreparedAnonymousCallable, Vec<Diagnostic>> {
    let span = arm.span;
    // An anonymous slot has no module member or initialization entry.
    let mut module = ScalarModule::new(source.clone(), dependencies.same_source, dependencies.namespaces);
    for node in &mut module.initialization_nodes { node.item_index += 1; }
    module.items.insert(0, ScalarItem::Function(arm));
    module.structs = structs.to_vec();
    module.target_layout = target;
    module.layouts = ScalarTargetLayouts::new(target);
    let prepared = PreparedScalarProject::new_anonymous_arm(module, dependencies.other, access.is_some())
        .map_err(|error| error.diagnostics.clone())?;
    let checked = analyze_scalar_build(&prepared);
    if !checked.diagnostics().is_empty() { return Err(checked.diagnostics().to_vec()); }
    for (item, function) in prepared.project().modules[0].items.iter().enumerate().filter_map(|(item, entry)|
        if let ScalarItem::Function(function) = entry { Some((item, function)) } else { None })
    {
        if dependencies.factories.contains(&SourceSpan::new(source.clone(), function.name_span))
            && !checked.reference_cfg(0, item, None).is_some_and(|cfg| crate::llvm::closed_scalar_target(function, cfg))
        {
            return Err(vec![arm_diagnostic(source, span, "inline owning callable requires a pure exact named array factory")]);
        }
    }
    let cfg = checked.reference_cfg(0, 0, None).expect("ordinary callable CFG");
    let ScalarItem::Function(arm) = &prepared.project().modules[0].items[0] else { unreachable!() };
    let nodes = prepared.bind_callable_body_call_nodes(0, 0, None, &arm.body)
        .map_err(|_| vec![arm_diagnostic(source, span, "missing typed anonymous body")])?;
    let mut required_specializations = BTreeSet::new();
    let tree = inline_tree_signature(&arm.signature);
    let checked_result = inline_checked_signature(&arm.signature);
    let projected = match (access, prepared.checked_access()) {
        (Some(outer), Some(inner)) if outer.source == inner.source && outer.non_null == inner.non_null
            && outer.in_extent == inner.in_extent => {
                if tree {
                    checked.closed_inline_tree_result()
                } else if checked_result {
                    checked.closed_inline_checked_result()
                } else {
                    let calls = cfg.points.iter().filter_map(|point| {
                        let CfgPointKind::Call { output: 0,
                            expression: ScalarExpression::Call { type_arguments, .. },
                            target: ResolvedCallTarget::ModuleCallable {
                                source, declaration_span, concrete: ConcreteCallSelection::Declaration,
                            }, .. } = &point.kind else { return None; };
                        let site = SourceSpan::new(source.clone(), *declaration_span);
                        if dependencies.calls.contains(&site) && type_arguments.is_empty() { return Some(point.id); }
                        if dependencies.generic_declarations.contains(&site) {
                            let symbol = resolve_specialization(&site, type_arguments)?;
                            required_specializations.insert(symbol);
                            return Some(point.id);
                        }
                        None
                    }).collect();
                    checked.closed_projected_owner_with_calls(0, 0, None, &nodes, &calls)
                }
            },
        _ => None,
    };
    if projected.is_none() && (tree || checked_result || require_projection
        || (!crate::llvm::closed_scalar_target(arm, cfg) && !closed_anonymous_scalar_locals(arm, cfg))) {
        return Err(vec![arm_diagnostic(source, span, if tree { "inline callable did not prove its exact indexed tree result" }
            else if checked_result { "inline callable did not prove its exact checked result owner" }
            else { "inline callable pool admits only closed scalar computation" })]);
    }
    let results = checked.into_reference_results();
    Ok(PreparedAnonymousCallable { prepared, results, projected, required_specializations })
}

#[cfg(test)]
#[test]
fn anonymous_fixed_list_is_prepared_without_inheriting_authored_scope() {
    fn inspect(text: &str, layout: ScalarTargetLayout) -> Result<AnonymousCallablePool, Vec<Diagnostic>> {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/inline.w".into(), "r1".into());
        let parsed = crate::parse_source(source, text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let canonical = parsed.result.canonical_cst();
        assert!(derive_scalar_declarations_from_cst(canonical).diagnostics.is_empty());
        prepare_anonymous_pool(canonical, layout)
    }
    let ordinary = "%%start
unit() store = fn {
    u8()[2] operations = [fn() { 1 }, fn() { 2 }];
    operations;
};
%%end";
    let parameters = ordinary.replace("u8()[2]", "u8(u8)[2]")
        .replace("fn() { 1 }, fn() { 2 }", "fn(x) { x + 1 }, fn(y) { y + 2 }");
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for text in [ordinary, parameters.as_str()] {
            let actual = inspect(text, target).unwrap_or_else(|errors| panic!("{errors:?}"));
            assert_eq!(actual.target, target);
            assert_eq!(actual.arms.len(), 2);
            for (site, arm) in actual.arms {
                let function = arm.function();
                assert_eq!(site.element, function.span);
                assert!(function.name.is_empty());
                assert!(matches!(arm.cfg().points.first().map(|point| &point.kind), Some(CfgPointKind::Entry)));
                assert!(arm.cfg().points.iter().any(|point| matches!(point.kind, CfgPointKind::ReturnOutput { .. })));
                let Some(ScalarBlockItem::Expression(output)) = function.body.items.last()
                    else { panic!("authored scalar output") };
                let typed = arm.typed_nodes().unwrap();
                assert!(typed.expression_ordinal(output).is_some());
                assert_eq!(typed.checked_expression_type(output), Some(&ScalarType::U8));
                assert!(site.binding.start > site.owner.start && site.body.start > site.element.start);
            }
        }
        let capture = ordinary.replace("    u8()[2]", "    u8 outer = 1;\n    u8()[2]")
            .replace("fn() { 1 }", "fn() { outer }");
        let capture = capture.replace("\\n", "\n");
        let errors = inspect(&capture, target).err().expect("outer scope must not be captured");
        assert!(errors.iter().any(|d| d.code == "B0001"
            && d.labels.iter().any(|label| capture.get(label.span.range.start as usize..label.span.range.end as usize) == Some("outer"))),
            "{errors:?}");
        let wrong_arity = ordinary.replace("fn() { 1 }", "fn(x) { x }");
        let errors = inspect(&wrong_arity, target).err().expect("parameter arity must match");
        assert!(errors.iter().any(|d| d.message.contains("parameter count differs")), "{errors:?}");
        let incomplete = ordinary.replace("u8()[2]", "u8()[3]");
        assert!(inspect(&incomplete, target).is_err());
        let wrong_return = ordinary.replace("fn() { 1 }", "fn() { true }");
        assert!(inspect(&wrong_return, target).is_err());
    }
}

#[cfg(test)]
#[test]
fn anonymous_elements_are_tied_to_actual_prepared_fixed_array_owners() {
    let text = "%%start
u8() named = fn { 7 };
unit() owner = fn {
    u8()[2] first = [fn() { 1 }, fn() { 2 }];
    u8()[2] second = [named, fn() { 3 }];
    first;
    second;
};
%%end";
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/owner-inline.w".into(), "r1".into());
        let parsed = crate::parse_source(source.clone(), text.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let canonical = parsed.result.canonical_cst();
        let pool = prepare_owner_tied_pool(canonical, target).unwrap_or_else(|diagnostics| panic!("{diagnostics:?}"));
        assert_eq!(pool.arms.len(), 3);
        let [ScalarItem::Function(_), ScalarItem::Function(owner)] = pool.outer.project().modules[0].items.as_slice()
            else { panic!("exact authored owner") };
        let [ScalarBlockItem::LocalBinding(first), ScalarBlockItem::LocalBinding(second), ..] = owner.body.items.as_slice()
            else { panic!("both actual array bindings") };
        assert!(pool.outer_references.reference_cfg(0, 1, None).is_some());
        let first_zero = pool.arm_for(0, 1, first, 0).expect("first[0]");
        let first_one = pool.arm_for(0, 1, first, 1).expect("first[1]");
        let second_one = pool.arm_for(0, 1, second, 1).expect("second[1]");
        assert_ne!(first_zero.function().span, first_one.function().span);
        assert_ne!(first_one.function().span, second_one.function().span);
        assert!(pool.arm_for(0, 1, second, 0).is_none()); // named slot uses the old path
        assert!(pool.arm_for(0, 0, first, 0).is_none()); // other function
        assert!(pool.arm_for(0, 1, &first.clone(), 0).is_none()); // same source metadata, wrong actual node
        assert!(pool.arm_for(0, 1, first, 2).is_none()); // wrong rank
        assert!(derive_scalar_declarations_from_cst(canonical).diagnostics.is_empty());
        assert_eq!(pool.arms.len(), 3);
    }
}


#[cfg(test)]
#[test]
fn recursive_call_does_not_equate_fixed_and_runtime_generic_arguments() {
    let span = ByteSpan::new(0, 0);
    let fixed = ScalarType::Array {
        element: Box::new(ScalarType::U64), length: 8, length_span: span, span,
    };
    let runtime = ScalarType::RuntimeArray { element: Box::new(ScalarType::U64), span };
    assert!(scalar_type_equal(&fixed, &runtime), "assignment compatibility is intentionally wider");
    let args = [ScalarTypeArgument { ty: fixed.clone(), span }];
    assert!(exact_specialization_arguments(&args, &[fixed]));
    assert!(!exact_specialization_arguments(&args, &[runtime]));
}
