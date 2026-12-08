//! Captures are implicit typed operands of the already selected lexical body.
use super::*;
use super::projected_history_cursor::{apply_grouped_lane, project_grouped_parent, Atom};
use std::cell::RefCell;

/// Lexically resolved closures have a typed roster for every argument.
pub(super) fn argument<'a>(
    caller:&'a FunctionCallSites, site:OccurrenceOrdinal, slot:usize,
    roots:&IntegerRoots<'_>, path:&'a IntegerInputs,
) -> Option<NestedIntegerOperand<'a>> {
    let (expression, ty)=checked_scalar_call_argument_at(&caller.structure,site,slot,false,false)?;
    if let Some(value)=caller.structure.prepared_range_literals.get(&expression)
        .filter(|value|super::super::typecheck::integer_literal_fits_type(value,ty))
    {
        return Some(NestedIntegerOperand::Exact((ty,value)));
    }
    nested_integer_operand(caller,site,slot,roots,path,false,None)
}

/// The return partitions are over the real original argument and capture
/// axes. The caller keeps its other facts; the captured cells are not copies
/// made at descriptor construction, nor guesses from a function signature.
pub(super) fn project_result<'a>(
    caller: &'a FunctionCallSites, body: &'a FunctionCallSites,
    captures: &'a [crate::scalar::reference::PreparedCaptureCell],
    roots: &mut IntegerRoots<'a>, original: &IntegerRow, site: OccurrenceOrdinal,
    writable: bool,
) -> Option<IntegerInputs> {
    project_with_environment(caller,body,captures,roots,original,site,writable,None)
}

#[derive(Clone,Copy)]
pub(super) struct FactoryEnvironment<'run,'p> {
    pub(super) axes:&'run [usize],
    pub(super) source:&'p wosy_syntax::SourceIdentity,
    pub(super) history_owner:Option<Option<usize>>,
}

pub(super) fn project_with_environment<'a>(
    caller:&'a FunctionCallSites,body:&'a FunctionCallSites,
    captures:&'a [crate::scalar::reference::PreparedCaptureCell],
    roots:&mut IntegerRoots<'a>,original:&IntegerRow,site:OccurrenceOrdinal,
    writable:bool,environment:Option<FactoryEnvironment<'_,'a>>,
) -> Option<IntegerInputs> {
    if environment.is_some_and(|env|writable || env.axes.len()!=captures.len()) {return None;}
    let site_type = caller.checked_call_signatures.get(&site)?;
    let mut operands = Vec::with_capacity(site_type.parameters.len().checked_add(captures.len())?);
    let mut types = site_type.parameters.clone();
    let entry = IntegerInputs(vec![original.clone()]);
    for (slot, ty) in site_type.parameters.iter().enumerate() {
        operands.push(match argument(caller,site,slot,roots,&entry)? {
            NestedIntegerOperand::Exact((actual, value)) if actual == ty => Atom::Literal(value.clone()),
            NestedIntegerOperand::Axis(actual, axis) if actual == ty => Atom::Axis(axis),
            _ => return None,
        });
    }
    let mut destinations=Vec::new();
    for (position,capture) in captures.iter().enumerate() {
        let (axis,ty)=if let Some(environment)=environment {
            let axis=*environment.axes.get(position)?;
            (axis,roots.axes.get(axis)?.1)
        } else {roots.lookup(&capture.identity)?};
        if ty != &capture.ty || !is_integer_type(ty) { return None; }
        operands.push(Atom::Axis(axis));
        types.push(ty.clone());
        if writable && capture.replaced_by_body() { destinations.push((axis,&capture.identity)); }
    }
    if writable && destinations.is_empty() { return None; }
    let tracker = roots.callable_history;
    let span = caller.occurrences.get(site.0)?.span;
    let mut parent = original.clone();
    if let Some(tracker)=tracker {
        let mut trace=tracker.borrow_mut();
        let event=trace.boundary(span,false);
        trace.append(&mut parent,event);
    }
    let startup=roots.startup_trace.as_ref().map(|(source,trace)|(*source,Rc::clone(trace)));
    let step=startup.as_ref().map(|(source,_)|wosy_syntax::SourceSpan::new((*source).clone(),span));
    if let Some(((_,trace),step))=startup.as_ref().zip(step.as_ref()) {
        trace.try_borrow_mut().ok()?.append(super::super::checker_project::failure_search::PathStep::Call(step.clone()))?;
    }
    let mut work = roots.ordinary_local_work.unwrap_or_default();
    charge_call_work(&mut work, body.occurrences.len().checked_add(types.len())?)?;
    let mut row = project_grouped_parent(&parent, &operands, &types, &mut work)?;
    let mut child = IntegerRoots {
        callable_history: tracker,
        startup_trace:startup.as_ref().map(|(caller,trace)|
            (environment.map_or(*caller,|env|env.source),Rc::clone(trace))),
        allow_symbolic_history_locals: writable,
        projected_scalar_local_write: writable,
        allow_ordinary_affine_overwrites: writable,
        ordinary_local_work: Some(0),
        ordinary_comparison_work: Some(0),
        allow_ordinary_integer_locals: true,
        allow_extended_scalar_locals: true,
        ..IntegerRoots::default()
    };
    let formals = body.boundary.checker_parameter_bindings.as_deref()?;
    if formals.len() != site_type.parameters.len() { return None; }
    for (formal, declared) in formals.iter().zip(&body.boundary.parameters) {
        child.add(formal, &declared.ty);
    }
    for capture in captures {
        child.add(&capture.identity, &capture.ty);
    }
    child.parameters = child.axes.len();
    grouped_entry(&mut child, body, &mut row)?;
    let mut entry=IntegerInputs(vec![row]);
    if writable {child.prepare_original_parameter_places(body,&mut entry)?;}
    let mut cursor = IntegerBlockCursor::new(body.structure.root, child.axes.len(), entry);
    let receipts = RefCell::new(Vec::new());
    // A returned closure keeps its own source even when the caller and
    // factory are different files. Only the call/return edge is at the
    // caller's span; branches within the callable use its provider.
    let history_owner=tracker.zip(environment.and_then(|env|env.history_owner))
        .map(|(tracker,owner)|std::mem::replace(&mut tracker.borrow_mut().step_owner,owner));
    let progress = drive_integer_block::<false, false, _, false>(
        body, &mut child, &mut cursor, None, None, &mut None, &mut None,
        &mut &mut [][..], CaptureLexicalResult(&receipts,&destinations), false, None, None, None,
    );
    if let Some((tracker,owner))=tracker.zip(history_owner) {
        tracker.borrow_mut().step_owner=owner;
    }
    if !matches!(progress?, IntegerControl::Returned) || child.reached_obligation { return None; }
    let mut resumed = IntegerInputs::default();
    let original_size=roots.axes.len();
    for lane in receipts.into_inner() {
        let mut transferred=apply_grouped_lane(&parent,&operands,None,
            destinations.len()+1,original_size,lane,&mut work)?;
        if writable {
            let width=original_size.checked_add(1)?;
            let mut changes=vec![None;width];
            for (index,(destination,_)) in destinations.iter().enumerate() {
                changes[*destination]=Some(ParallelScalarSource::Copy(width.checked_add(index)?));
            }
            transferred=transferred.parallel_overwrite_with_temporary(&changes,destinations.len(),&mut work)?;
        }
        resumed.0.append(&mut transferred.0);
    }
    if resumed.is_unreachable() { return None; }
    if let Some(tracker)=tracker {
        let mut trace = tracker.borrow_mut();
        let event = trace.boundary(span, true);
        trace.charge(resumed.0.len())?;
        for row in &mut resumed.0 { trace.append(row, event.clone()); }
    }
    if let Some(((_,trace),step))=startup.zip(step) {
        trace.try_borrow_mut().ok()?.append(super::super::checker_project::failure_search::PathStep::Return(step))?;
    }
    roots.ordinary_local_work = Some(work);
    if resumed.0.iter().any(|row| row.affine.is_some()) { roots.affine_work.get_or_insert(0); }
    Some(resumed)
}

#[derive(Clone,Copy)]
struct CaptureLexicalResult<'run,'source>(
    &'run RefCell<Vec<GroupedReturnLane>>,
    &'run [(usize,&'source ReferenceBindingId)],
);

impl<'a> ScopedAuthoredReturn<'a> for CaptureLexicalResult<'_,'a> {
    const ENABLED: bool=false;
    const ALLOW_ORDINARY_INTEGER_LOCALS: bool=true;
    const OBSERVE_RESULT_PAIR: bool=true;
    const OBSERVE_GROUPED_TERMINAL_SPLIT: bool=true;
    const REQUIRE_TOTAL_RETURN: bool=true;
    fn allows_extended_scalar_locals(self)->bool {true}
    fn groups_single_output(self)->bool {true}
    fn at(self,_:&FunctionCallSites,_:BlockOrdinal,_:FinalOutputSlot,_:&ScalarType,
        _:&IntegerRoots<'_>,_:&IntegerInputs)->Option<&'a BigInt> {None}
    fn observe_result_pair(
        self,calls:&'a FunctionCallSites,block:BlockOrdinal,terminal:FinalOutputSlot,
        roots:&IntegerRoots<'a>,path:&IntegerInputs,
    )->Option<()> {
        let mut updated=self.0.borrow_mut();
        for row in &path.0 {
            let output=RefCell::new(Vec::new());
            CaptureGroupedReturn(&output,1).observe_result_pair(calls,block,terminal,
                roots,&IntegerInputs(vec![row.clone()]))?;
            let [mut lane]=output.into_inner().try_into().ok()?;
            for &(_,binding) in self.1 {
                let (axis,_)=roots.lookup(binding)?;
                lane.values.push(grouped_axis_origin(roots,row,axis,None)?);
            }
            updated.push(lane);
        }
        Some(())
    }
}
