//! Exact ordinary descriptor values of resolved private lexical places.
use super::*;
use crate::scalar::reference::PreparedCallableValue;
use crate::scalar::{ByteSpan, ResolvedCallTarget};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Value {
    Declaration(PreparedCallableValue),
    Lexical(ByteSpan),
}

/// The lexical body itself is resolved by the typed walk. A local
/// descriptor does not copy captured storage at construction: actual
/// argument preparation reads the original places in the live caller.
pub(super) fn construct(
    calls: &FunctionCallSites, roots: &mut IntegerRoots<'_>, path: &mut IntegerInputs,
    position: (BlockOrdinal, usize), span: ByteSpan,
) -> Option<()> {
    let (slot, _, expected) = calls.structure.projected_lexical_closures.get(&position)?;
    if *expected != span { return None; }
    calls.checked_lexical_descriptor(span)?;
    for row in &mut path.0 {
        store(roots, row, slot, Value::Lexical(span), false)?;
    }
    Some(())
}

fn store(
    roots: &mut IntegerRoots<'_>, row: &mut IntegerRow, target: &ReferenceBindingId,
    value: Value, replace: bool,
) -> Option<()> {
    let work = roots.ordinary_local_work.get_or_insert(0);
    let slots = row.selected_callables.get_or_insert_with(Default::default);
    if replace && !slots.contains_key(target) { return None; }
    let clone = if Rc::strong_count(slots) > 1 { slots.len() } else { 0 };
    charge_call_work(work, clone.saturating_add(1))?;
    Rc::make_mut(slots).insert(target.clone(), value);
    Some(())
}

pub(super) fn install(
    calls: &FunctionCallSites,
    roots: &mut IntegerRoots<'_>,
    path: &mut IntegerInputs,
    target: &ReferenceBindingId,
    ty: &ScalarType,
    rhs: OccurrenceOrdinal,
    replace: bool,
) -> Option<()> {
    if !matches!(ty, ScalarType::Callable { .. })
        || crate::scalar::scalar_type_identity(calls.structure.checked_types.expressions.get(&rhs)?)
            != crate::scalar::scalar_type_identity(ty)
    {
        return None;
    }
    let declared = calls.structure.prepared_callable_value_uses.get(&rhs)
        .filter(|value| value.direct.is_some());
    let lexical = if declared.is_none() {
        let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(rhs)? else { return None; };
        Some(binding)
    } else {
        None
    };
    for row in &mut path.0 {
        let value = if let Some(declared) = declared { Value::Declaration(declared.clone()) }
            else { row.selected_callables.as_deref()?.get(lexical?)?.clone() };
        store(roots, row, target, value, replace)?;
    }
    Some(())
}

pub(super) fn selection<'a>(
    calls: &FunctionCallSites, row: &'a IntegerRow, call: OccurrenceOrdinal,
) -> Option<&'a Value> {
    let ResolvedCallTarget::LocalCallable(slot) = &calls.resolved_call_site(call)?.target else { return None; };
    row.selected_callables.as_deref()?.get(slot)
}

/// Materialize a closed integer result only when this particular activation's
/// formal operands and every referenced outer cell are singletons. Otherwise
/// transfer the symbolic capture and exact original row through grouped partitions.
pub(super) fn exact_lexical_result<'a>(
    caller: &'a FunctionCallSites, roots: &mut IntegerRoots<'a>, path: &mut IntegerInputs,
    site: OccurrenceOrdinal, receiver: &'a ReferenceBindingId, result_ty: &'a ScalarType,
) -> Option<bool> {
    if !matches!(caller.resolved_call_site(site).map(|call| &call.target),
        Some(ResolvedCallTarget::LocalCallable(_)))
    {
        return Some(false);
    }
    let mut selected = path.0.iter().map(|row| selection(caller, row, site));
    if !selected.any(|value| matches!(value, Some(Value::Lexical(_)))) { return Some(false); }
    let signature = caller.checked_call_signatures.get(&site)?;
    if !matches!(signature.outputs.outputs.as_slice(), [result] if &result.ty == result_ty)
        || !is_integer_type(result_ty) || roots.lookup(receiver).is_some()
    { return None; }
    let mut output_rows = Vec::with_capacity(path.0.len());
    for original in &path.0 {
        let Value::Lexical(span) = selection(caller, original, site)? else { return None; };
        let (body, captures) = caller.checked_lexical_descriptor(*span)?;
        let writes=closed_lexical_capture_writes(body,captures);
        if (!writes && !closed_read_only_body(body))
            || !body.boundary.parameters.iter().map(|formal| &formal.ty).eq(signature.parameters.iter())
            || !matches!(body.boundary.results.as_slice(), [out] if &out.ty == result_ty)
        { return None; }
        if writes {
            let returned=super::projected_closure::project_result(caller,body,captures,roots,original,site,true)?;
            output_rows.extend(returned.0);
            continue;
        }
        let entry = IntegerInputs(vec![original.clone()]);
        let concrete = (|| {
            let arguments = signature.parameters.iter().enumerate().map(|(i, ty)| {
                match nested_integer_operand(caller, site, i, roots, &entry, false, None)? {
                    NestedIntegerOperand::Exact((actual, value)) if actual == ty => Some(value),
                    NestedIntegerOperand::Axis(actual, axis) if actual == ty => original.get(axis)?.singleton_value(),
                    _ => None,
                }
            }).collect::<Option<Vec<_>>>()?;
            let values = captures.iter().map(|cell| {
                let (axis, ty) = roots.lookup(&cell.identity)?;
                if ty != &cell.ty || !is_integer_type(ty) { return None; }
                original.get(axis)?.singleton_value().cloned()
            }).collect::<Option<Vec<_>>>()?;
            Some((arguments, values))
        })();
        let Some((exact, values)) = concrete else {
            let returned = super::projected_closure::project_result(caller, body, captures, roots, original, site,false)?;
            output_rows.extend(returned.0);
            continue;
        };
        let step = if let Some((source, trace)) = &roots.startup_trace {
            use crate::scalar::checker_project::failure_search::PathStep;
            let step = wosy_syntax::SourceSpan::new((*source).clone(), caller.occurrences.get(site.0)?.span);
            trace.try_borrow_mut().ok()?.append(PathStep::Call(step.clone()))?;
            Some(step)
        } else { None };
        let trace = roots.startup_trace.as_ref().map(|(source, trace)| (*source, Rc::clone(trace)));
        let value = observe_exact_read_only(body, captures, &values, &exact, result_ty, trace)?;
        if let Some(step) = step {
            roots.startup_trace.as_ref()?.1.try_borrow_mut().ok()?
                .append(crate::scalar::checker_project::failure_search::PathStep::Return(step))?;
        }
        if let Some(history) = roots.callable_history {
            history.borrow().charge(body.occurrences.len().saturating_add(captures.len()).saturating_add(1))?;
        }
        let mut resumed = original.clone();
        resumed.cells.push(Rc::new(IntegerSet::singleton(&value)));
        output_rows.push(resumed);
    }
    roots.add(receiver, result_ty);
    path.0 = output_rows;
    Some(true)
}

/// Admit only original typed scalar capture places. A borrowing or opaque
/// effect is not treated as an ordinary lexical assignment.
pub(in crate::scalar) fn closed_lexical_capture_writes(
    body:&FunctionCallSites,captures:&[crate::scalar::reference::PreparedCaptureCell],
)->bool {
    !body.assignments.is_empty()
        && captures.iter().any(|cell|cell.replaced_by_body())
        && body.structure.checker_directives.is_empty()
        && !body.structure.has_ordinary_contextual_places()
        && !body.structure.checker_has_bool_contextual_declaration
        && body.contextual_formal().is_none() && body.arms.is_empty()
        && body.call_occurrences.is_empty() && body.callable_escapes.is_empty()
        && body.allocation_length_calls.is_empty() && body.structure.module_storage_uses.is_empty()
        && body.structure.blocks.iter().all(|block| !block.unsafe_context)
        && body.boundary.parameters.iter().all(|formal|is_integer_type(&formal.ty))
        && matches!(body.boundary.results.as_slice(),[result] if is_integer_type(&result.ty))
        && body.assignments.keys().all(|&(block,item)| {
            checked_scalar_assignment(body,crate::scalar::control::BlockPosition {block,item})
                .is_some_and(|(binding,ty,_,_)|captures.iter().any(|capture|
                    capture.replaced_by_body() && &capture.identity==binding && &capture.ty==ty && is_integer_type(ty)))
        })
}

pub(in crate::scalar) fn closed_read_only_body(body: &FunctionCallSites) -> bool {
    body.checker_pure_calling_frame()
        && body.call_occurrences.is_empty() && body.callable_escapes.is_empty()
        && body.contextual_formal().is_none() && body.structure.module_storage_uses.is_empty()
        && body.structure.blocks.iter().all(|block| !block.unsafe_context)
        && body.boundary.parameters.iter().all(|formal| is_integer_type(&formal.ty))
        && matches!(body.boundary.results.as_slice(), [result] if is_integer_type(&result.ty))
}


pub(in crate::scalar) fn observe_exact_read_only<'a>(
    body: &'a FunctionCallSites, captures: &'a [crate::scalar::reference::PreparedCaptureCell],
    captured: &[BigInt], arguments: &[&BigInt], result_ty: &ScalarType,
    trace: Option<(&'a wosy_syntax::SourceIdentity, crate::scalar::checker_project::failure_search::SharedStartupTrace)>,
) -> Option<BigInt> {
    if captures.len() != captured.len() || arguments.len() != body.boundary.parameters.len()
        || !closed_read_only_body(body)
        || !matches!(body.boundary.results.as_slice(), [result] if &result.ty == result_ty)
        || !body.boundary.parameters.iter().zip(arguments).all(|(slot, value)|
            crate::scalar::typecheck::integer_literal_fits_type(value, &slot.ty))
    { return None; }
    let mut cursor = ExactCallCursor::new(body, arguments, result_ty)?;
    for (cell, value) in captures.iter().zip(captured) {
        if !is_integer_type(&cell.ty) || !crate::scalar::typecheck::integer_literal_fits_type(value, &cell.ty)
        { return None; }
        cursor.block.path.append_local(IntegerSet::singleton(value));
        cursor.roots.add(&cell.identity, &cell.ty);
    }
    cursor.block.depth = cursor.roots.axes.len();
    cursor.roots.ordinary_local_work = Some(0);
    cursor.roots.startup_trace = trace;
    let ExactCallProgress::Done { active: false, result: ActualCallResult::Integer(value) } =
        cursor.advance::<false>(body, None, false, false, true, true, &mut |_| {})?
    else { return None; };
    crate::scalar::typecheck::integer_literal_fits_type(&value, result_ty).then_some(value)
}
