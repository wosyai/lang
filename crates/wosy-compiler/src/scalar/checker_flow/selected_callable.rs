//! Exact ordinary descriptor values of resolved private lexical places.
use super::*;
use crate::scalar::reference::PreparedCallableValue;
use crate::scalar::{ByteSpan, ResolvedCallTarget};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Value {
    Declaration(PreparedCallableValue),
    Lexical(ByteSpan),
    Returned {factory:(usize,usize), site:ByteSpan, owner:ReferenceBindingId, axes:Rc<[usize]>},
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

/// A descriptor assigned outside its creation block can retain its real
/// activation's cells. Reserve typed hidden coordinates only in this exact
/// activation; conditional locals cannot make those coordinates disappear.
/// The admitted caller is an acyclic lexical block tree whose factory sites
/// are evaluated at most once in this frame.
pub(super) fn prepare_promoted<'a>(
    caller:&'a FunctionCallSites,roots:&mut IntegerRoots<'a>,block:&mut IntegerBlockCursor,
    body_of:impl Fn((usize,usize))->Option<&'a FunctionCallSites>,
)->Option<()> {
    if roots.promoted_factory_cells.is_some() {return Some(());}
    let mut needed=caller.structure.checker_returned_callable_bindings.iter()
        .filter(|((scope,_),_)|*scope!=caller.structure.root)
        .collect::<Vec<_>>();
    if needed.is_empty() {return Some(());}
    needed.sort_unstable_by_key(|((scope,item),_)|(scope.0,*item));
    if !caller.checker_returns_unit()
        || !super::super::checker_project::closed_selected_callable_history(caller)
    {
        return Some(());
    }
    if block.block!=caller.structure.root || !block.branches.is_empty()
        || !block.terminal.is_empty() || block.next!=0 || roots.axes.len()!=block.depth
    {return None;}
    let mut installed=HashMap::new();
    for (_, (receiver,site,ty)) in needed {
        let factory=*caller.structure.checker_direct_targets.get(site)?;
        let provider=body_of(factory)?;
        let shape=super::super::checker_project::ordinary_factory::template(provider)?;
        if !crate::scalar::scalar_type_equal(shape.ty,ty) {return None;}
        let begin=roots.axes.len();
        for &parameter in &shape.parameters {
            let formal=provider.boundary.parameters.get(parameter)?;
            // This slot is only reserved. No source descriptor names it
            // until install_returned inserts an actual provider result.
            // A dormant reservation must not add an artificial symbolic
            // operand to an otherwise concrete authored startup row.
            let vacant=BigInt::default();
            if !crate::scalar::typecheck::integer_literal_fits_type(&vacant,&formal.ty) {return None;}
            let domain=IntegerSet::singleton(&vacant);
            charge_call_work(roots.ordinary_local_work.get_or_insert(0), block.path.0.len().saturating_add(1))?;
            roots.axes.push((receiver,&formal.ty));
            block.path.append_local(domain);
        }
        if installed.insert(receiver.clone(),Rc::from((begin..roots.axes.len()).collect::<Vec<_>>())).is_some()
        {return None;}
    }
    block.depth=roots.axes.len();
    roots.promoted_factory_cells=Some(installed);
    Some(())
}

/// An independently returned closure carries the cell identities of its
/// own factory activation. Aliases name the same environment; another
/// invocation gets distinct coordinates even when the argument is equal.
pub(super) fn install_returned<'a>(
    caller:&'a FunctionCallSites,body:&'a FunctionCallSites,
    roots:&mut IntegerRoots<'a>,path:&mut IntegerInputs,
    site:OccurrenceOrdinal,receiver:&'a ReferenceBindingId,ty:&ScalarType,
    factory:(usize,usize),
) -> Option<()> {
    let shape=super::super::checker_project::ordinary_factory::template(body)?;
    let signature=caller.checked_call_signatures.get(&site)?;
    if !crate::scalar::scalar_type_equal(shape.ty,ty)
        || !signature.parameters.iter().eq(body.boundary.parameters.iter().map(|slot|&slot.ty))
        || !matches!(signature.outputs.outputs.as_slice(),[slot] if crate::scalar::scalar_type_equal(&slot.ty,ty))
    {return None;}
    let axes=if let Some(axes)=roots.promoted_factory_cells.as_ref().and_then(|cells|cells.get(receiver)).cloned() {
        if axes.len()!=shape.parameters.len() {return None;}
        let mut output=IntegerInputs::default();
        for row in std::mem::take(&mut path.0) {
            let entry=IntegerInputs(vec![row]);
            let mut changes=vec![None;roots.axes.len()];
            for (&index,&axis) in shape.parameters.iter().zip(axes.iter()) {
                let formal=body.boundary.parameters.get(index)?;
                if roots.axes.get(axis)?!=&(receiver,&formal.ty) {return None;}
                changes[axis]=Some(match original_typed_integer_operand(caller,site,index,roots,&entry)? {
                    NestedIntegerOperand::Exact((ty,value)) if ty==&formal.ty=>
                        ParallelScalarSource::Literal(Rc::new(IntegerSet::singleton(value))),
                    NestedIntegerOperand::Axis(ty,source) if ty==&formal.ty=>ParallelScalarSource::Copy(source),
                    _=>return None,
                });
            }
            output.0.extend(entry.parallel_overwrite(&changes,roots.ordinary_local_work.get_or_insert(0))?.0);
        }
        *path=output;
        axes
    } else {
        let start=roots.axes.len();
        let axes=(start..start.checked_add(shape.parameters.len())?).collect::<Vec<_>>();
        for &index in &shape.parameters {
            let formal=body.boundary.parameters.get(index)?;
            let width=roots.axes.len();
            let mut rows=std::mem::take(path);
            let work=roots.ordinary_local_work.get_or_insert(0);
            charge_call_work(work,rows.0.len().saturating_add(1))?;
            for row in &mut rows.0 {
                let old=IntegerInputs(vec![row.clone()]);
                match original_typed_integer_operand(caller,site,index,roots,&old)? {
                    NestedIntegerOperand::Exact((ty,value)) if ty==&formal.ty=>
                        row.cells.push(Rc::new(IntegerSet::singleton(value))),
                    NestedIntegerOperand::Axis(ty,source) if ty==&formal.ty=>
                        row.append_alias(source,Rc::clone(row.get(source)?)),
                    _=>return None,
                }
                if row.len()!=width.checked_add(1)? {return None;}
            }
            roots.axes.push((receiver,&formal.ty));
            *path=rows;
        }
        Rc::<[usize]>::from(axes)
    };
    let span=caller.occurrences.get(site.0)?.span;
    if let Some((source,trace))=&roots.startup_trace {
        use crate::scalar::checker_project::failure_search::PathStep;
        let site=wosy_syntax::SourceSpan::new((*source).clone(),span);
        trace.try_borrow_mut().ok()?.append(PathStep::Call(site.clone()))?;
        trace.try_borrow_mut().ok()?.append(PathStep::Return(site))?;
    }
    if let Some(tracker)=roots.callable_history {
        let mut tracker=tracker.try_borrow_mut().ok()?;
        tracker.charge(body.occurrences.len().saturating_add(axes.len()))?;
        let call=tracker.boundary(span,false);
        let done=tracker.boundary(span,true);
        for row in &mut path.0 {
            tracker.append(row,call.clone());
            tracker.append(row,done.clone());
        }
    }
    for row in &mut path.0 {
        store(roots,row,receiver,Value::Returned {factory,site:shape.site,owner:receiver.clone(),axes:Rc::clone(&axes)},false)?;
    }
    Some(())
}

pub(super) fn has_returned_closure(body:&FunctionCallSites,path:&IntegerInputs,site:OccurrenceOrdinal)->bool {
    path.0.iter().any(|row|matches!(selection(body,row,site),Some(Value::Returned {..})))
}

pub(super) fn call_returned_closure<'a>(
    caller:&'a FunctionCallSites,roots:&mut IntegerRoots<'a>,path:&mut IntegerInputs,
    site:OccurrenceOrdinal,receiver:&'a ReferenceBindingId,ty:&'a ScalarType,
    root_module:Option<usize>,
    body_of:impl Fn((usize,usize))->Option<&'a FunctionCallSites>,
) -> Option<()> {
    if roots.lookup(receiver).is_some() {return None;}
    *path=returned_closure_rows(caller,roots,path,site,ty,root_module,body_of)?;
    roots.add(receiver,ty);
    Some(())
}

pub(super) fn returned_closure_rows<'a>(
    caller:&'a FunctionCallSites,roots:&mut IntegerRoots<'a>,path:&IntegerInputs,
    site:OccurrenceOrdinal,ty:&ScalarType,root_module:Option<usize>,
    body_of:impl Fn((usize,usize))->Option<&'a FunctionCallSites>,
)->Option<IntegerInputs> {
    let signature=caller.checked_call_signatures.get(&site)?;
    if !is_integer_type(ty) || !matches!(signature.outputs.outputs.as_slice(),[slot] if &slot.ty==ty)
    {return None;}
    let mut output=Vec::new();
    for row in &path.0 {
        let (leaf,captures,environment)=match selection(caller,row,site)? {
            Value::Returned {factory,site,owner,axes}=>{
                // A cursor leaving this binding's scope cannot reinterpret a
                // retired environment coordinate as another typed value.
                if axes.iter().any(|&axis|roots.axes.get(axis).is_none_or(|(id,_)|*id!=owner)) {return None;}
                let body=body_of(*factory)?;
                let shape=super::super::checker_project::ordinary_factory::template(body)?;
                if shape.site!=*site {return None;}
                let (leaf,captures)=body.checked_lexical_descriptor(*site)?;
                (leaf,captures,Some(super::projected_closure::FactoryEnvironment {
                    axes:axes.as_ref(),source:shape.source,
                    history_owner:root_module.map(|root|(factory.0!=root).then_some(factory.0)),
                }))
            }
            Value::Lexical(span)=>{
                let (leaf,captures)=caller.checked_lexical_descriptor(*span)?;
                (leaf,captures,None)
            }
            Value::Declaration(_)=>return None,
        };
        let writes=closed_lexical_capture_writes(leaf,captures);
        if (!writes && !closed_read_only_body(leaf))
            || !leaf.boundary.parameters.iter().map(|arg|&arg.ty).eq(&signature.parameters)
            || !matches!(leaf.boundary.results.as_slice(),[slot] if &slot.ty==ty)
        {return None;}
        output.extend(super::projected_closure::project_with_environment(
            caller,leaf,captures,roots,row,site,writes,environment)?.0);
    }
    Some(IntegerInputs(output))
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
                match original_typed_integer_operand(caller,site,i,roots,&entry)? {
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
