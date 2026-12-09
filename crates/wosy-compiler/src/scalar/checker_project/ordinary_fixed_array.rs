//! Proof-free startup consumption of a typed returned fixed array.
use super::*;
use super::super::reference::{OccurrenceEdge, OccurrenceNode, OccurrenceParent, PlainNameIdentity};
use super::super::checker_flow::{collect_exact_fixed_array_return, charge_call_work};
use wosy_syntax::SourceSpan;

/// Follow only real, authenticated returns from the reached start-up call.
/// An exact typed invocation, not a named proof, supplies each cell value.
pub(super) fn collect(
    project: &ScalarProject, calls: &ProjectCallSiteResults, root: PreparedCallable,
    result: &ScalarType, mut args: Vec<&BigInt>,
    trace: Option<&failure_search::SharedStartupTrace>,
) -> Option<Vec<BigInt>> {
    let ScalarType::Array { element, .. } = result else { return None; };
    if !is_integer_type(element) { return None; }
    let mut target = root;
    let mut active = HashSet::new();
    let mut returns = Vec::new();
    let mut work = 0;
    let value = loop {
        if !active.insert(target) { return None; }
        let body = calls.function_body(target.0, target.1, None)?;
        let owner = &project.modules.get(target.0)?.source;
        charge_call_work(&mut work, body.occurrences.len().checked_add(args.len())?)?;
        if !body.checker_fixed_index_analysis_frame() || body.contextual_formal().is_some()
            || !body.structure.module_storage_uses.is_empty() || !body.callable_escapes.is_empty()
            || body.structure.blocks.iter().any(|block| block.unsafe_context)
            || !matches!(body.boundary.results.as_slice(),[slot] if super::super::scalar_type_equal(&slot.ty, result))
            || body.boundary.parameters.len() != args.len()
            || !body.boundary.parameters.iter().zip(&args)
                .all(|(parameter, value)| is_integer_type(&parameter.ty)
                    && integer_literal_fits_type(value, &parameter.ty))
        { return None; }
        if body.call_occurrences.is_empty() {
            break collect_exact_fixed_array_return(body, result, &args, &mut [], &mut work,
                trace.map(|trace| (owner, trace)))?.0;
        }
        let site = forwarding_call(body, result)?;
        let signature = body.checked_call_signatures.get(&site)?;
        let child = authenticate_prepared_direct_edge(project, calls, target.0, body, site, signature)?;
        if child.0 != target.0 { return None; }
        let formal_ids = body.boundary.checker_parameter_bindings.as_deref()?;
        let mut forwarded = Vec::with_capacity(signature.parameters.len());
        for (i, ty) in signature.parameters.iter().enumerate() {
            let OccurrenceNode::Expression(argument) = body.structure.edges.get(&(
                OccurrenceParent::Expression(site), OccurrenceEdge::CallArgument(i),
            ))? else { return None; };
            let PlainNameIdentity::Lexical(source) = body.prepared_plain_name(*argument)? else { return None; };
            let position = formal_ids.iter().position(|candidate| candidate == source)?;
            if &body.boundary.parameters.get(position)?.ty != ty
                || body.structure.checked_types.expressions.get(argument)? != ty
            { return None; }
            forwarded.push(*args.get(position)?);
        }
        if let Some(trace) = trace {
            let site = SourceSpan::new(owner.clone(), body.occurrences.get(site.0)?.span);
            trace.borrow_mut().append(failure_search::PathStep::Call(site.clone()))?;
            returns.push(site);
        }
        target = child;
        args = forwarded;
    };
    if let Some(trace) = trace {
        for site in returns.into_iter().rev() {
            trace.borrow_mut().append(failure_search::PathStep::Return(site))?;
        }
    }
    Some(value)
}

/// No unknown operation or assertion can be skipped by following this
/// temporary result binding. Preserve exact lexical declaration identity.
fn forwarding_call(body: &FunctionCallSites, result: &ScalarType) -> Option<OccurrenceOrdinal> {
    let [call] = body.call_occurrences.as_slice() else { return None; };
    let ordinal = call.ordinal;
    let structure = &body.structure;
    if structure.blocks.len() != 1 || !body.conditionals.is_empty() { return None; }
    let block = structure.blocks.get(structure.root.0)?;
    match block.items.as_slice() {
        [BlockItem { kind: BlockItemKind::FinalOutput(slot), .. }] =>
            (slot.expression == ordinal && slot.output == 0).then_some(ordinal),
        [BlockItem { kind: BlockItemKind::Binding(region), .. }, BlockItem { kind: BlockItemKind::FinalOutput(slot), .. }] => {
            let ([receiver], BindingInitialization::Outputs(outputs)) = (region.receivers(), &region.initialization)
                else { return None; };
            let PlainNameIdentity::Lexical(id) = body.prepared_plain_name(slot.expression)? else { return None; };
            (super::super::scalar_type_equal(&receiver.ty, result) && receiver.contextual_storage.is_none()
                && id.kind == super::super::ReferenceBindingKind::Declared && id.declaration_span == receiver.span
                && outputs.primary == ordinal && outputs.secondary.is_empty() && slot.output == 0).then_some(ordinal)
        }
        _ => None,
    }
}

/// An uncalled provider with no contracts of its own contributes no authored
/// diagnostic. This test never downloads, invokes or assumes an array value.
pub(super) fn has_no_callable_obligations(
    project: &ScalarProject, calls: &ProjectCallSiteResults, mut target: PreparedCallable,
) -> Option<()> {
    let mut seen = HashSet::new();
    loop {
        if !seen.insert(target) { return None; }
        let body = calls.function_body(target.0, target.1, None)?;
        let [out] = body.boundary.results.as_slice() else { return None; };
        let ScalarType::Array { element, .. } = &out.ty else { return None; };
        if !is_integer_type(element) || !body.checker_fixed_index_analysis_frame()
            || body.contextual_formal().is_some() || !body.callable_escapes.is_empty()
            || !body.structure.module_storage_uses.is_empty() || body.structure.blocks.iter().any(|b| b.unsafe_context)
        { return None; }
        if body.call_occurrences.is_empty() {
            return closed_array_leaf(body);
        }
        let site = forwarding_call(body, &out.ty)?;
        let checked = body.checked_call_signatures.get(&site)?;
        let child = authenticate_prepared_direct_edge(project, calls, target.0, body, site, checked)?;
        if child.0 != target.0 { return None; }
        target = child;
    }
}


/// All branches and constructor bindings have typed pure array semantics.
/// This classifies independently callable roots; actual startup still
/// executes its selected branch and observes the resulting cells.
fn closed_array_leaf(body: &FunctionCallSites) -> Option<()> {
    use super::super::reference::CheckerArrayReturn;
    let structure = &body.structure;
    let mut pending = vec![structure.root];
    let mut seen = HashSet::new();
    while let Some(block) = pending.pop() {
        if !seen.insert(block) { return None; }
        let region = structure.blocks.get(block.0)?;
        let (last, prefix) = region.items.split_last()?;
        for item in prefix {
            let BlockItemKind::Binding(binding) = &item.kind else { return None; };
            let ([receiver], BindingInitialization::Outputs(outputs)) =
                (binding.receivers(), &binding.initialization) else { return None; };
            if receiver.contextual_storage.is_some() || !outputs.secondary.is_empty()
                || !matches!(receiver.ty, ScalarType::Array { ref element, .. } if is_integer_type(element))
                || !structure.checker_snapshot_locals.contains_key(&(block, item.position))
            { return None; }
        }
        let BlockItemKind::FinalOutput(slot) = &last.kind else { return None; };
        if slot.output != 0 { return None; }
        match structure.checker_array_returns.get(&slot.expression) {
            Some(CheckerArrayReturn::Constructor(_)) => (),
            Some(CheckerArrayReturn::Local { constructor }) if structure.checker_snapshot_locals.contains_key(constructor) => (),
            Some(_) => return None,
            None => {
                let ConditionalRegion::Value { condition, then_block, else_block, .. } =
                    body.conditionals.get(&slot.expression)? else { return None; };
                if !matches!(structure.checker_branches.get(condition),
                    Some(CheckerPredicate::Boolean(_) | CheckerPredicate::Integer(_)))
                { return None; }
                pending.extend([*then_block, *else_block]);
            }
        }
    }
    (seen.len() == structure.blocks.len()).then_some(())
}
