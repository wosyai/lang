//! Collect paired entry/array cells from the real typed terminal.
use super::*;
use crate::scalar::{checker_directive::CheckerSnapshotNode, reference::{CheckerArrayReturn,CheckerLocalIntegerArray}};
use std::cell::RefCell;

#[derive(Clone, Copy)]
pub(super) struct CaptureArrayResult<'run>(pub(super) &'run RefCell<Vec<GroupedReturnLane>>);

impl<'a> ScopedAuthoredReturn<'a> for CaptureArrayResult<'_> {
    const ENABLED: bool = false;
    const ALLOW_ORDINARY_INTEGER_LOCALS: bool = true;
    const OBSERVE_FIXED_ARRAY: bool = true;
    const REQUIRE_TOTAL_RETURN: bool = true;

    fn allows_extended_scalar_locals(self) -> bool { true }

    fn at(self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs) -> Option<&'a BigInt> { None }

    fn observe_fixed_array(
        self, calls: &'a FunctionCallSites, slot: FinalOutputSlot, ty: &ScalarType,
        roots: &IntegerRoots<'a>, path: &IntegerInputs,
    ) -> Option<()> {
        let ScalarType::Array { element, length, .. } = ty else { return None; };
        if !is_integer_type(element) { return None; }
        let structure = &calls.structure;
        let (shape, captured) = match structure.checker_array_returns.get(&slot.expression)? {
            CheckerArrayReturn::Constructor(shape) => (shape, false),
            CheckerArrayReturn::Local { constructor } =>
                (structure.checker_snapshot_locals.get(constructor)?.as_ref(), true),
        };
        let CheckerSnapshotNode::Array(cells) = &shape.root else { return None; };
        if u64::try_from(cells.len()).ok()? != *length || cells.len() != shape.leaves.len() { return None; }
        let mut receipts = self.0.borrow_mut();
        for row in &path.0 {
            let (min, max) = super::super::typecheck::integer_bounds(element)?;
            let mut values = Vec::with_capacity(cells.len());
            for leaf in &shape.leaves {
                values.push(match FixedArrayRead::prepare(roots, leaf, captured, element)? {
                    FixedArrayRead::Literal(value) => GroupResultOrigin::Literal(value.clone()),
                    FixedArrayRead::Axis(axis) => grouped_axis_origin(roots,row,axis,None)?,
                    FixedArrayRead::Arithmetic(operation, left, right) =>
                        match compute_row_integer_operation(row, operation, left, right, &min, &max)? {
                            ComputedRowInteger::Singleton(value) => GroupResultOrigin::Literal(value),
                            ComputedRowInteger::Affine(axis, map) => grouped_axis_origin(roots,row,axis,Some(&map))?,
                        },
                });
            }
            receipts.push(capture_grouped_return_lane(roots,row,values)?);
        }
        Some(())
    }
}

pub(super) fn returned_array_cells<'a>(
    calls:&'a FunctionCallSites, cursor:&IntegerBlockCursor, effect:ExactCallEffect<'a>,
) -> Option<(&'a ReferenceBindingId,&'a CheckerLocalIntegerArray)> {
    let ExactCallEffect::FixedArray {call, owner:binding, ty}=effect else {return None;};
    let (owner,typed_site,typed_ty)=calls.structure.checker_returned_array_bindings
        .get(&(cursor.block,cursor.next.checked_sub(1)?))?;
    if call != *typed_site || binding != owner || ty != typed_ty { return None; }
    Some((owner,calls.structure.checker_local_integer_arrays.get(owner)?))
}

pub(in crate::scalar) fn closed_readonly_array_provider(body:&FunctionCallSites) -> bool {
    matches!(body.boundary.results.as_slice(),[slot] if matches!(&slot.ty,
        ScalarType::Array {element,..} if is_integer_type(element)))
        && body.boundary.parameters.iter().all(|slot| is_integer_type(&slot.ty))
        && body.checker_fixed_index_analysis_frame() && body.contextual_formal().is_none()
        && body.call_occurrences.is_empty() && body.structure.module_storage_uses.is_empty()
        && body.structure.checker_directives.is_empty()
        && body.callable_escapes.is_empty() && body.structure.blocks.iter().all(|block| !block.unsafe_context)
}

/// An actual scalar-input producer contributes cell relations, not a fresh
/// independent element range. The consumer's original typed observations
/// pick the returned cells; untouched positions need no coordinates.
pub(super) fn apply_direct_closed_array<'a>(
    caller: &'a FunctionCallSites, body: &'a FunctionCallSites,
    roots: &mut IntegerRoots<'a>, path: &mut IntegerInputs,
    call: OccurrenceOrdinal, output: &'a ScalarType,
    owner:&'a ReferenceBindingId, array:&'a CheckerLocalIntegerArray,
    provider_source: Option<&'a wosy_syntax::SourceIdentity>, provider_owner: Option<Option<usize>>,
) -> Option<()> {
    use super::projected_history_cursor::{apply_grouped_lane, project_grouped_parent, Atom};
    let ScalarType::Array { element, length, .. } = output else { return None; };
    if !is_integer_type(element) || !matches!(body.boundary.results.as_slice(),[slot]
        if crate::scalar::scalar_type_equal(&slot.ty, output))
        || !closed_readonly_array_provider(body)
    { return None; }
    let signature = caller.checked_call_signatures.get(&call)?;
    if !matches!(signature.outputs.outputs.as_slice(),[slot]
        if crate::scalar::scalar_type_equal(&slot.ty, output))
        || !signature.parameters.iter().all(is_integer_type)
        || !body.boundary.parameters.iter().map(|slot| &slot.ty).eq(&signature.parameters)
        || array.cells.keys().any(|&index| u64::try_from(index).map_or(true, |index| index >= *length))
    { return None; }
    let start=roots.axes.len();
    let dynamic=array.dynamic_returned_cell_identity.as_ref();
    let observed=&array.cells;
    let original = std::mem::take(path);
    let mut fuel = roots.ordinary_local_work.unwrap_or_default();
    for original in original.0 {
        let row = IntegerInputs(vec![original.clone()]);
        let operands = signature.parameters.iter().enumerate().map(|(axis, ty)| {
            Some(match nested_integer_operand(caller, call, axis, roots, &row, false, None)? {
                NestedIntegerOperand::Exact((actual, value)) if actual == ty => Atom::Literal(value.clone()),
                NestedIntegerOperand::Axis(actual, axis) if actual == ty => Atom::Axis(axis),
                _ => return None,
            })
        }).collect::<Option<Vec<_>>>()?;
        let marker = caller.occurrences.get(call.0)?.span;
        let traced = roots.startup_trace.as_ref().map(|(source, trace)| (*source, Rc::clone(trace)));
        let startup_site = if let Some((source, trace)) = &traced {
            let site = wosy_syntax::SourceSpan::new((*source).clone(), marker);
            trace.try_borrow_mut().ok()?.append(
                crate::scalar::checker_project::failure_search::PathStep::Call(site.clone()))?;
            Some(site)
        } else { None };
        let mut parent = original;
        let old_owner = roots.callable_history.map(|tracker| {
            let mut tracker = tracker.borrow_mut();
            let entry = tracker.boundary(marker, false);
            tracker.append(&mut parent, entry);
            let current = tracker.step_owner;
            if let Some(owner) = provider_owner { tracker.step_owner = owner; }
            current
        });
        charge_call_work(&mut fuel, body.occurrences.len().checked_add(signature.parameters.len())?)?;
        let mut row = project_grouped_parent(&parent, &operands, &signature.parameters, &mut fuel)?;
        let mut child = IntegerRoots {
            callable_history: roots.callable_history,
            ordinary_local_work: Some(0),
            ordinary_comparison_work: Some(0),
            startup_trace: traced.map(|(caller, trace)| (provider_source.unwrap_or(caller), trace)),
            allow_ordinary_integer_locals: true,
            allow_extended_scalar_locals: true,
            allow_snapshot_history: true,
            ..IntegerRoots::default()
        };
        let bindings = body.boundary.checker_parameter_bindings.as_deref()?;
        if bindings.len() != signature.parameters.len() { return None; }
        for (formal, slot) in bindings.iter().zip(&body.boundary.parameters) { child.add(formal, &slot.ty); }
        child.parameters = child.axes.len();
        grouped_entry(&mut child, body, &mut row)?;
        let mut cursor = IntegerBlockCursor::new(body.structure.root, child.axes.len(), IntegerInputs(vec![row]));
        let captured = RefCell::new(Vec::new());
        let progress = drive_integer_block::<false, false, _, false>(
            body, &mut child, &mut cursor, Some(output), None, &mut None, &mut None,
            &mut &mut [][..], CaptureArrayResult(&captured), false, None, None, None,
        );
        if let Some((tracker, owner)) = roots.callable_history.zip(old_owner) {
            tracker.borrow_mut().step_owner = owner;
        }
        if !matches!(progress?, IntegerControl::Returned) || child.reached_obligation { return None; }
        let mut resumed = IntegerInputs::default();
        for mut lane in captured.into_inner() {
            let width=if dynamic.is_some() {
                if u64::try_from(lane.values.len()).ok()?!=*length {return None;}
                charge_call_work(&mut fuel,lane.values.len())?;
                lane.values.len()
            } else {
                lane.values = observed.keys().map(|&index| lane.values.get(index).cloned()).collect::<Option<Vec<_>>>()?;
                observed.len()
            };
            resumed.0.append(&mut apply_grouped_lane(&parent, &operands, None, width,
                roots.axes.len(), lane, &mut fuel)?.0);
        }
        if resumed.is_unreachable() { return None; }
        if let Some(tracker) = roots.callable_history {
            let mut tracker = tracker.borrow_mut();
            let entry = tracker.boundary(marker, true);
            tracker.charge(resumed.0.len())?;
            for row in &mut resumed.0 { tracker.append(row, entry.clone()); }
        }
        if let Some(site) = startup_site {
            roots.startup_trace.as_ref()?.1.try_borrow_mut().ok()?.append(
                crate::scalar::checker_project::failure_search::PathStep::Return(site))?;
        }
        path.0.append(&mut resumed.0);
    }
    if let Some(hidden)=dynamic {
        let width=usize::try_from(*length).ok()?;
        let end=start.checked_add(width)?;
        if !path.0.iter().all(|r|r.len()==end) || roots.returned_integer_cell_axes.contains_key(owner) {return None;}
        for position in 0..width {
            if let Some(binding)=observed.get(&position) {
                roots.add(binding,element);
            } else {
                // This position has no source-level name. The array's
                // position map, not a fabricated binding, locates its axis.
                roots.axes.push((hidden,element));
            }
        }
        roots.returned_integer_cell_axes.insert(owner.clone(),start..end);
    } else {
        for binding in observed.values() { roots.add(binding, element); }
    }
    roots.ordinary_local_work = Some(fuel);
    if path.0.iter().any(|row| row.affine.is_some()) { roots.affine_work.get_or_insert(0); }
    Some(())
}
