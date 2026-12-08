//! Captures are implicit typed operands of the already selected lexical body.
use super::*;
use super::projected_history_cursor::{apply_grouped_lane, project_grouped_parent, Atom};
use std::cell::RefCell;

/// The return partitions are over the real original argument and capture
/// axes. The caller keeps its other facts; the captured cells are not copies
/// made at descriptor construction, nor guesses from a function signature.
pub(super) fn read_only_result<'a>(
    caller: &'a FunctionCallSites, body: &'a FunctionCallSites,
    captures: &'a [crate::scalar::reference::PreparedCaptureCell],
    roots: &mut IntegerRoots<'a>, original: &IntegerRow, site: OccurrenceOrdinal,
) -> Option<IntegerInputs> {
    let site_type = caller.checked_call_signatures.get(&site)?;
    let mut operands = Vec::with_capacity(site_type.parameters.len().checked_add(captures.len())?);
    let mut types = site_type.parameters.clone();
    let entry = IntegerInputs(vec![original.clone()]);
    for (slot, ty) in site_type.parameters.iter().enumerate() {
        operands.push(match nested_integer_operand(caller, site, slot, roots, &entry, false, None)? {
            NestedIntegerOperand::Exact((actual, value)) if actual == ty => Atom::Literal(value.clone()),
            NestedIntegerOperand::Axis(actual, axis) if actual == ty => Atom::Axis(axis),
            _ => return None,
        });
    }
    for capture in captures {
        let (axis, ty) = roots.lookup(&capture.identity)?;
        if ty != &capture.ty || !is_integer_type(ty) { return None; }
        operands.push(Atom::Axis(axis));
        types.push(ty.clone());
    }
    let tracker = roots.callable_history?;
    let span = caller.occurrences.get(site.0)?.span;
    let mut parent = original.clone();
    {
        let mut trace = tracker.borrow_mut();
        let event = trace.boundary(span, false);
        trace.append(&mut parent, event);
    }
    let mut work = roots.ordinary_local_work.unwrap_or_default();
    charge_call_work(&mut work, body.occurrences.len().checked_add(types.len())?)?;
    let mut row = project_grouped_parent(&parent, &operands, &types, &mut work)?;
    let mut child = IntegerRoots {
        callable_history: Some(tracker),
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
    let mut cursor = IntegerBlockCursor::new(body.structure.root, child.axes.len(), IntegerInputs(vec![row]));
    let receipts = RefCell::new(Vec::new());
    let progress = drive_integer_block::<false, false, _, false>(
        body, &mut child, &mut cursor, None, None, &mut None, &mut None,
        &mut &mut [][..], CaptureGroupedReturn(&receipts, 1), false, None, None, None,
    )?;
    if !matches!(progress, IntegerControl::Returned) || child.reached_obligation { return None; }
    let mut resumed = IntegerInputs::default();
    for lane in receipts.into_inner() {
        resumed.0.append(&mut apply_grouped_lane(&parent, &operands, None, 1, roots.axes.len(), lane, &mut work)?.0);
    }
    if resumed.is_unreachable() { return None; }
    {
        let mut trace = tracker.borrow_mut();
        let event = trace.boundary(span, true);
        trace.charge(resumed.0.len())?;
        for row in &mut resumed.0 { trace.append(row, event.clone()); }
    }
    roots.ordinary_local_work = Some(work);
    if resumed.0.iter().any(|row| row.affine.is_some()) { roots.affine_work.get_or_insert(0); }
    Some(resumed)
}
