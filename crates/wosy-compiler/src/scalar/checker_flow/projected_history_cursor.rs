//! Suspensible projected graph execution. The parent keeps its exact block/row
//! cursor while the child runs; only the waiting call's return partitions move.
use super::*;
use std::{cell::{Cell, RefCell}, collections::VecDeque};

type Target = (usize, usize);
mod ranked_return_paths;
use ranked_return_paths::{RankedCall, RankedStage};
// The callback variant is an authenticated callable-value operand and a
// finite, same-owner relay path. Only its remaining scalar argument is
// placed on the existing projected history cursor.
pub(in super::super) enum FiniteHistoryCall {
    Direct(Target),
    OrdinaryRank { target:Target, plan:super::super::checker_project::ordinary_invariant_return::Plan },
    Callback { target: Target, relays: Rc<[wosy_syntax::ByteSpan]> },
}

impl FiniteHistoryCall {
    fn target(&self) -> Target {
        match self { Self::Direct(target) | Self::OrdinaryRank {target,..} | Self::Callback { target,.. } => *target }
    }

    fn scalar_offset(&self) -> usize {
        usize::from(matches!(self,Self::Callback { .. }))
    }

    fn relay_spans(&self) -> &[wosy_syntax::ByteSpan] {
        match self { Self::Direct(_) | Self::OrdinaryRank {..} => &[], Self::Callback { relays,.. } => relays }
    }
}

struct Pending<'a> {
    effect: ExactCallEffect<'a>,
    route: Option<FiniteHistoryCall>,
    row: usize,
    receipts: VecDeque<CallableHistoryCall>,
    computed: VecDeque<(usize, ComputedUnitOperands)>,
    grouped: Option<(PreparedGroupedArguments,VecDeque<Vec<GroupedReturnLane>>)>,
}
enum Machine<'a> {
    Unit { roots: IntegerRoots<'a>, block: IntegerBlockCursor },
    Scalar { cursor: ExactCallCursor<'a>, inputs: Vec<Rc<IntegerSet>> },
    Group { roots: IntegerRoots<'a>, block: IntegerBlockCursor, returned: RefCell<Vec<GroupedReturnLane>> },
}
struct Frame<'a> {
    target: Target,
    machine: Machine<'a>,
    pending: Option<Pending<'a>>,
}
impl<'a> Machine<'a> {
    fn parts(&mut self) -> (&mut IntegerRoots<'a>, &mut IntegerBlockCursor) {
        match self {
            Self::Unit { roots, block } | Self::Group { roots, block, .. } => (roots, block),
            Self::Scalar { cursor, .. } => (&mut cursor.roots, &mut cursor.block),
        }
    }
    fn enter(body: &'a FunctionCallSites, tracker: &'a RefCell<CallableHistories<'a>>, entry: Option<CallableHistoryEntry>, symbolic: bool,
        field_read: Option<&'a dyn Fn(&ProjectedStorage, &FloatFieldCell) -> Option<projected_f32::ExactF32>>,
        array_read: Option<&'a observed_f32_array::Read<'a>>,
        math_call: Option<&'a ObservedFloatCall<'a>>,
        scalar_getter: Option<&'a ObservedScalarGetter<'a>>,
        provider_call: Option<&'a ObservedProviderCall<'a>>) -> Option<Self> {
        tracker.borrow().charge(body.occurrences.len().saturating_add(body.boundary.parameters.len()))?;
        if super::super::checker_project::closed_grouped_requirements(body) {
            let ids=body.boundary.checker_parameter_bindings.as_deref()?;
            let mut roots=IntegerRoots {
                callable_history:Some(tracker), ordinary_comparison_work:Some(0),ordinary_local_work:Some(0),
                allow_symbolic_history_locals:true, resumable_group_terminal:true,
                allow_ordinary_affine_overwrites:!body.assignments.is_empty(), ..IntegerRoots::default()
            };
            for (id,formal) in ids.iter().zip(&body.boundary.parameters) {roots.add(id,&formal.ty);}
            roots.parameters=roots.axes.len();
            let mut row=match entry {
                Some(CallableHistoryEntry(IntegerInputs(mut rows))) if rows.len()==1&&rows[0].len()==roots.parameters=>rows.pop()?,
                Some(_)=>return None,
                None=>roots.axes.iter().map(|(_,ty)| ordinary_parameter_set(ty,false).map(Rc::new))
                    .collect::<Option<IntegerRow>>()?,
            };
            grouped_entry(&mut roots,body,&mut row)?;
            let block=IntegerBlockCursor::new(body.structure.root,roots.axes.len(),IntegerInputs(vec![row]));
            return Some(Self::Group {roots,block,returned:RefCell::new(Vec::new())});
        }
        if !body.checker_returns_unit() {
            let [result] = body.boundary.results.as_slice() else { return None; };
            let CallableHistoryEntry(IntegerInputs(mut rows))=entry?;
            if rows.len()!=1 {return None;}
            let mut row=rows.pop()?;
            let shared_factor=row.len()==2 && row.linked_axes(0,1);
            let pair_order=!shared_factor && symbolic && super::super::checker_project::closed_pure_pair_order_scalar(body);
            let selected_ordered=symbolic && row.symbolic_order() && row.len()==2 && !shared_factor
                && super::super::checker_project::closed_selected_callable_history(body)
                && body.structure.blocks.get(body.structure.root.0).and_then(|block|block.items.last())
                    .is_some_and(|item|matches!(item.kind,BlockItemKind::FinalOutput(slot)
                        if matches!(body.resolved_call_site(slot.expression).map(|site|&site.target),
                            Some(crate::scalar::ResolvedCallTarget::LocalCallable(_)))));
            if row.symbolic_order() && row.len()==2 && !pair_order && !shared_factor && !selected_ordered {return None;}
            if pair_order || selected_ordered {row.allow_wide_order=true;}
            let selected_ordered_entry=if selected_ordered {
                let mut fuel=tracker.borrow().work.get();
                let orders=row.formal_orders(2,&mut fuel)?;
                tracker.borrow().work.set(fuel);
                Some(([Rc::clone(row.get(0)?),Rc::clone(row.get(1)?)],orders))
            } else {None};
            let wide=symbolic && super::super::checker_project::closed_wide_selected_scalar(body)
                && row.len()==body.boundary.parameters.len();
            let selected_wide_entry=if wide {
                row.allow_wide_order=true;
                let mut fuel=tracker.borrow().work.get();
                let orders=row.formal_orders(row.len(),&mut fuel)?;
                tracker.borrow().work.set(fuel);
                Some((row.cells.clone(),orders))
            } else {None};
            let inputs=if shared_factor {vec![Rc::clone(row.get(0)?)]} else {row.cells.clone()};
            let mut cursor = match inputs.as_slice() {
                // Affine-linked actual arguments have one independent entry axis.
                // Keep both typed lexical formals but emit a unary receipt
                // for the original affine factor instead of a Cartesian pair.
                [_] => ExactCallCursor::with_row(body, &result.ty, row, Some(0))?,
                [_, _] => {
                    row.projected_from = 1;
                    ExactCallCursor::with_rows(body, &result.ty, IntegerInputs(vec![row]), None, Some([0,1]))?
                }
                _ if wide=>ExactCallCursor::with_row(body,&result.ty,row,None)?,
                _ => return None,
            };
            cursor.roots.callable_history = Some(tracker);
            cursor.selected_ordered_entry=selected_ordered_entry;
            cursor.selected_wide_entry=selected_wide_entry;
            if result.ty==ScalarType::Bool {
                cursor.roots.ordinary_comparison_work=Some(0);
                cursor.roots.allow_extended_scalar_locals=true;
                cursor.roots.allow_projected_guard_calls = symbolic
                    && super::super::checker_project::closed_terminal_boolean_history(body);
            }
            if pair_order {
                cursor.roots.ordinary_comparison_work=Some(0);
                cursor.ordinary_pair_order_complete=true;
            }
            if symbolic && super::super::checker_project::closed_projected_integer_narrow_body(body) {
                cursor.allow_empty_projected_integer()?;
                cursor.roots.projected_history_prunes = Some(RefCell::new(Vec::new()));
            } else if symbolic && super::super::checker_project::closed_projected_integer_local_write_body(body) {
                cursor.allow_projected_scalar_local_write(body, true)?;
            }
            return Some(Self::Scalar { cursor, inputs });
        }
        let ids = body.boundary.checker_parameter_bindings.as_deref()?;
        if ids.len() != body.boundary.parameters.len() { return None; }
        let local_arrays=super::super::checker_project::closed_local_integer_array_cells(body)
            && !body.structure.checker_returned_array_bindings.is_empty();
        let snapshots = local_arrays || !body.structure.checker_selected_snapshots.is_empty();
        let typed_boolean=body.boundary.parameters.iter().any(|p|p.ty==ScalarType::Bool);
        let projected_guards = symbolic && (super::super::checker_project::closed_projected_unit_guard_root(body)
            || super::super::checker_project::closed_symbolic_directive_predicate_root(body));
        let additive = super::super::checker_project::closed_additive_history_unit(body);
        let lexical_context = symbolic && super::super::checker_project::closed_startup_contextual_locals(body);
        let formal_write = symbolic && super::super::checker_project::closed_symbolic_unit_formal_overwrite(body);
        let local_writes = symbolic && (formal_write || super::super::checker_project::closed_bound_scalar_local_writes(body));
        let selected_callables = symbolic && super::super::checker_project::closed_selected_callable_history(body);
        // A bound call can provide the second typed coordinate even when
        // the enclosing Unit frame has only one explicit integer formal.
        let bound_lexical_order=symbolic && !body.structure.checker_integer_call_locals.is_empty()
            && has_typed_lexical_order(&body.structure);
        let mut roots = IntegerRoots { callable_history: Some(tracker), observed_float_field_read: field_read, observed_f32_array_read: array_read, observed_float_call: math_call, observed_scalar_getter: scalar_getter, observed_provider_call: provider_call, allow_snapshot_history: snapshots,
            allow_symbolic_history_locals: symbolic,
            allow_selected_callable_locals: selected_callables,
            allow_local_integer_cells:local_arrays,
            closed_additive_guards: additive,
            allow_ordinary_integer_locals: additive || formal_write,
            allow_extended_scalar_locals: additive || lexical_context || typed_boolean || snapshots || projected_guards,
            ordinary_local_work: (additive || lexical_context || local_writes).then_some(0),
            allow_projected_guard_calls: projected_guards,
            ordinary_comparison_work: (additive || formal_write || lexical_context || projected_guards || typed_boolean || snapshots || selected_callables
                || bound_lexical_order || super::super::checker_project::closed_array_extent_history(body)
                || super::super::checker_project::closed_grouped_array_extent_history(body)).then_some(0),
            allow_ordinary_affine_overwrites: snapshots || local_writes,
            allow_ordinary_contextual_places: !snapshots && body.structure.has_ordinary_contextual_places(),
            ..IntegerRoots::default() };
        for (id, formal) in ids.iter().zip(&body.boundary.parameters) {
            if !matches!(formal.ty, ScalarType::F32 | ScalarType::F64) { roots.add(id, &formal.ty); }
        }
        roots.parameters = roots.axes.len();
        let mut entry = match entry {
            Some(CallableHistoryEntry(rows)) if !rows.0.is_empty() && rows.0.iter().all(|row|row.len()==roots.parameters&&row.iter().all(|d|!d.is_empty()))=>rows,
            Some(_) => return None,
            None=>IntegerInputs(vec![roots.axes.iter().map(|(_,ty)|ordinary_parameter_set(ty,typed_boolean || body.checker_has_authored_match_history()).map(Rc::new)).collect::<Option<IntegerRow>>()?]),
        };
        for row in &mut entry.0 {
        if row.symbolic_order() && !body.assignments.is_empty() {return None;}
        if additive { row.additive_parameter_count = roots.parameters; }
        if symbolic && body.assignments.is_empty()
            && ((roots.parameters>1 && (additive || has_typed_lexical_order(&body.structure))) || bound_lexical_order)
        {
            row.allow_wide_order=true;
            roots.ordinary_comparison_work.get_or_insert(0);
        }
        }
        if formal_write || (additive && super::super::checker_project::closed_ordinary_linear_writes(body))
        {
            roots.prepare_original_parameter_places(body,&mut entry)?;
        }
        let block = IntegerBlockCursor::new(body.structure.root, roots.axes.len(), entry);
        Some(Self::Unit { roots, block })
    }
}

enum Outcome<'a> { Park(ExactCallEffect<'a>), Return(CallableHistoryCall), Group(Vec<GroupedReturnLane>) }

#[cfg(feature = "internal-checker")]
pub(in super::super) struct ExactGroupedExecution<'a> {
    pub(in super::super) arguments: &'a [&'a BigInt],
    pub(in super::super) reached: &'a mut Vec<Target>,
    pub(in super::super) receipt: &'a mut Option<(Vec<BigInt>,Vec<CallableHistoryStep>)>,
}

pub(in super::super) fn drive_finite_history<'p>(
    root: Target, work: &Cell<usize>, observed: &Cell<bool>, discard_root_scalar: bool,
    mut exact_group:Option<ExactGroupedExecution<'_>>,
    mut actual_storage: Option<(&mut Rc<ProjectedStorage>, &mut dyn FnMut(Vec<CallableHistoryStep>) -> Option<()>)>,
    observed_prefix: &[(&'p ReferenceBindingId, &'p ScalarType, super::super::checker_project::ObservedExactValue)],
    field_read: Option<&dyn Fn(&ProjectedStorage, &FloatFieldCell) -> Option<projected_f32::ExactF32>>,
    array_read: Option<&observed_f32_array::Read<'_>>,
    math_call: Option<&ObservedFloatCall<'_>>,
    scalar_getter: Option<&ObservedScalarGetter<'_>>,
    provider_call: Option<&ObservedProviderCall<'_>>,
    provider_units: Option<&HashSet<Target>>,
    guard_frontiers: Option<&HashMap<Target, OccurrenceOrdinal>>,
    body_of: impl Fn(Target) -> Option<&'p FunctionCallSites>,
    resolve: impl Fn(Target, &FunctionCallSites, OccurrenceOrdinal, &CheckedCallSignature,
        Option<&super::super::reference::PreparedCallableValue>) -> Option<FiniteHistoryCall>,
    mut record: impl FnMut(Target, IntegerCheckFailure<'_>, Vec<CallableHistoryStep>) -> Option<bool>,
) -> Option<CallableHistoryCompletion> {
    let mut ranked_calls = Vec::<RankedCall>::new();
    let histories = RefCell::new(CallableHistories {
        shared: true, work, nodes: Vec::new(), interned: HashMap::new(), step_owner: None, stopped: false,
        outgoing_call: None, scalar_return_steps: None, unit_return_arity: None, unit_return_paths: None, received_unit_paths: None,
    });
    let body = body_of(root)?;
    if exact_group.is_none() && actual_storage.is_none() && observed_prefix.is_empty()
        && super::super::checker_project::closed_direct_grouped_requirements(body)
    {
        // An unused result-bearing callable is still an unrestricted
        // package root. Observe its own directives without publishing
        // constructed outputs to a nonexistent caller.
        let identities=body.boundary.checker_parameter_bindings.as_deref()?;
        let params=&body.boundary.parameters;
        if params.len()!=identities.len() { return None; }
        let mut roots=IntegerRoots {
            callable_history: Some(&histories), ordinary_comparison_work: Some(0),
            ordinary_local_work: Some(0), allow_symbolic_history_locals: true,
            allow_ordinary_affine_overwrites: !body.assignments.is_empty(), ..IntegerRoots::default()
        };
        let mut domains=Vec::new();
        for (identity,formal) in identities.iter().zip(params) {
            domains.push(Rc::new(ordinary_parameter_set(&formal.ty,false)?));
            roots.add(identity,&formal.ty);
        }
        roots.parameters=roots.axes.len();
        let mut row=IntegerRow::new(domains);
        grouped_entry(&mut roots,body,&mut row)?;
        let path=IntegerInputs(vec![row]);
        let mut block=IntegerBlockCursor::new(body.structure.root,roots.axes.len(),path);
        let receipts=RefCell::new(Vec::new());
        let mut valid=true;
        let mut sink=|mut failure:IntegerCheckFailure<'_>| {
            let mut track=histories.borrow_mut();
            let outcome=(|| {
                let node=failure.state.0.first()?.callable_history;
                track.charge(failure.state.0.len().saturating_add(failure.axes.len()))?;
                for row in &mut failure.state.0 {
                    if row.callable_history!=node { return None; }
                    row.callable_history=0;
                }
                record(root,failure,track.steps(node)?)
            })();
            match outcome {
                Some(true)=>track.stopped=true,
                Some(false)=>{},
                None=>{valid=false;track.stopped=true;}
            }
        };
        let mut failures=IntegerFailureCollection {continuation:IntegerRequirementContinuation::Empty,
            projected:None,allow_projected_calls:true,allow_contextual_local_transfers:false,sink:&mut sink};
        let result=drive_integer_block::<false,true,_,false>(body,&mut roots,&mut block,None,None,
            &mut None,&mut Some(&mut failures),&mut &mut [][..],CaptureGroupedReturn(&receipts, 2),false,None,None,None);
        if !valid { return None; }
        if histories.borrow().stopped { return Some(CallableHistoryCompletion::LimitReached); }
        match result? {
            IntegerControl::Returned => {},
            IntegerControl::Continue(path) if path.is_unreachable() => {},
            _=>return None,
        }
        return Some(CallableHistoryCompletion::Exhausted(roots.reached_obligation));
    }
    let entry = if let Some(exact)=exact_group.as_mut() {
        if actual_storage.is_some() || discard_root_scalar || !observed_prefix.is_empty()
            || !super::super::checker_project::closed_grouped_requirements(body)
            || exact.arguments.len()!=body.boundary.parameters.len() {return None;}
        let cells=exact.arguments.iter().zip(&body.boundary.parameters).map(|(value,formal)| {
            super::super::typecheck::integer_literal_fits_type(value,&formal.ty)
                .then(||Rc::new(IntegerSet::singleton(value)))
        }).collect::<Option<_>>()?;
        exact.reached.push(root);
        Some(CallableHistoryEntry(IntegerInputs(vec![IntegerRow::new(cells)])))
    } else if let Some((storage, _)) = actual_storage.as_ref() {
        if !body.boundary.parameters.is_empty() || !body.checker_returns_unit() { return None; }
        let mut row = IntegerRow::new(Vec::new());
        row.storage = Some(Rc::clone(storage));
        Some(CallableHistoryEntry(IntegerInputs(vec![row])))
    } else { None };
    let mut machine = if discard_root_scalar {
        let [result] = body.boundary.results.as_slice() else { return None; };
        if !(is_integer_type(&result.ty) || result.ty==ScalarType::Bool)
            || entry.is_some() || actual_storage.is_some() { return None; }
        histories.borrow().charge(body.occurrences.len().saturating_add(body.boundary.parameters.len()))?;
        let mut cursor = ExactCallCursor::arbitrary_root(body, &result.ty)?;
        cursor.roots.callable_history = Some(&histories);
        if body.structure.checker_has_extended_scalar_local { cursor.allow_extended_scalar_locals(); }
        if is_integer_type(&result.ty) && body.structure.blocks.get(body.structure.root.0)
            .and_then(|block|block.items.last()).is_some_and(|item|
                matches!(&item.kind,BlockItemKind::FinalOutput(slot) if body.structure.checker_direct_targets.contains_key(&slot.expression)))
        {
            cursor.allow_real_integer_tail_call();
        }

        if result.ty==ScalarType::Bool {
            cursor.roots.allow_projected_guard_calls = true;
            cursor.roots.ordinary_comparison_work=Some(0);
            cursor.allow_extended_scalar_locals();
        }
        Machine::Scalar { cursor, inputs: Vec::new() }
    } else {
        Machine::enter(body, &histories, entry, actual_storage.is_none(), field_read, array_read, math_call, scalar_getter, provider_call)?
    };
    if !observed_prefix.is_empty() {
        if actual_storage.is_none() { return None; }
        let Machine::Unit { roots, block } = &mut machine else { return None; };
        let [row] = block.path.0.as_mut_slice() else { return None; };
        for (id, ty, value) in observed_prefix {
            if value.ty() != **ty { return None; }
            use super::super::checker_project::ObservedExactValue;
            let value = match value {
                ObservedExactValue::Boolean(b) => BigInt::from(u8::from(*b)),
                ObservedExactValue::Integer(_, value) => value.clone(),
                // Preserve the exact observed prefix value outside the
                // compact integer axes for later typed Float uses.
                ObservedExactValue::F32(value) => {
                    row.install_observed_float((*id).clone(), *value)?;
                    continue;
                },
                ObservedExactValue::F64(_) | ObservedExactValue::Enum(..) => return None,
            };
            roots.add(id, ty);
            row.cells.push(Rc::new(IntegerSet::singleton(&value)));
        }
        roots.ordinary_comparison_work.get_or_insert(0);
        block.next = observed_prefix.len();
    }
    let mut stack = vec![Frame { target: root, machine, pending: None }];
    loop {
        let frame = stack.last_mut()?;
        let target = frame.target;
        let body = body_of(target)?;
        if frame.pending.is_none() {
            let (roots,block)=frame.machine.parts();
            if block.block==body.structure.root && block.next==0 {
                selected_callable::prepare_promoted(body,roots,block,|target|body_of(target))?;
            }
        }
        histories.borrow_mut().step_owner = (target.0 != root.0).then_some(target.0);
        let mut ready = VecDeque::new();
        let mut ready_site = None;
        if let Some(pending) = &mut frame.pending {
            let site = pending.effect.occurrence();
            let signature = if body.structure.checker_ordinary_directive_calls.contains_key(&site) {
                body.structure.checker_directives.get(&site)?.call_signature.as_ref()?
            } else { body.checked_call_signatures.get(&site)? };
            if let Machine::Scalar {cursor,..}=&mut frame.machine {
                if cursor.apply_returned_closure_tail(body,pending.effect,Some(root.0),|target|body_of(target))? {
                    frame.pending=None;
                    continue;
                }
            }
            let (roots, cursor) = frame.machine.parts();
            // A suspended guard resumes its current item, not the next one.
            // At the first item there is no preceding result binding to probe.
            if let Some((binding,typed,ty))=cursor.next.checked_sub(1)
                .and_then(|item| body.structure.checker_returned_callable_bindings.get(&(cursor.block,item)))
                .filter(|(_,typed,_)| *typed==site)
            {
                let ExactCallEffect::Scalar {call,binding:Some(slot),ty:output}=pending.effect else {return None;};
                if slot!=binding || call!=*typed || output!=ty {return None;}
                let FiniteHistoryCall::Direct(factory)=resolve(target,body,site,signature,None)? else {return None;};
                selected_callable::install_returned(body,body_of(factory)?,roots,&mut cursor.path,call,slot,ty,factory)?;
                if let Some(exact)=&mut exact_group {exact.reached.push(factory);}
                frame.pending=None;
                continue;
            }
            if selected_callable::has_returned_closure(body,&cursor.path,site) {
                let ExactCallEffect::Scalar {call,binding:Some(slot),ty}=pending.effect else {return None;};
                selected_callable::call_returned_closure(body,roots,&mut cursor.path,call,slot,ty,Some(root.0),|callee|body_of(callee))?;
                frame.pending=None;
                continue;
            }
            if let Some((binding,array))=projected_array_result::returned_array_cells(body,cursor,pending.effect) {
                let FiniteHistoryCall::Direct(provider)=resolve(target,body,site,signature,None)? else {return None;};
                let callee=body_of(provider)?;
                let owner=(provider.0!=root.0).then_some(provider.0);
                projected_array_result::apply_direct_closed_array(body,callee,roots,&mut cursor.path,site,
                    pending.effect.expected_for_frame()?,binding,array,None,Some(owner))?;
                if let Some(exact)=&mut exact_group { exact.reached.push(provider); }
                frame.pending=None;
                continue;
            }
            if let Some(group) = cursor.next.checked_sub(1)
                .and_then(|position| body.structure.checker_integer_call_groups.get(&(cursor.block, position)))
                .filter(|group| group.call == site)
            {
                if !matches!((pending.effect, group.bindings.first()),
                    (ExactCallEffect::Scalar { binding: Some(first), ty, .. }, Some((binding, slot_ty)))
                    if binding == first && slot_ty == ty)
                { return None; }
                let FiniteHistoryCall::Direct(provider) = resolve(target, body, site, signature, None)?
                    else { return None; };
                let callee = body_of(provider)?;
                let owner = (provider.0 != root.0).then_some(provider.0);
                if !callee.call_occurrences.is_empty()
                    && super::super::checker_project::closed_grouped_requirements(callee)
                {
                    if !pending.receipts.is_empty() || !pending.computed.is_empty() { return None; }
                    if pending.grouped.is_none() {
                        if pending.row!=0 || pending.route.is_some() { return None; }
                        let arguments=prepare_grouped_arguments(body,callee,group,signature,roots,&cursor.path)?;
                        pending.grouped=Some((arguments,VecDeque::new()));
                        pending.route=Some(FiniteHistoryCall::Direct(provider));
                    }
                    let (arguments,receipts)=pending.grouped.as_mut()?;
                    if pending.row!=receipts.len() { return None; }
                    let span=body.occurrences.get(site.0)?.span;
                    if let Some(row)=cursor.path.0.get(pending.row) {
                        let work=roots.ordinary_local_work.get_or_insert(0);
                        let mut entry=project_grouped_parent(row,&arguments.operands,&signature.parameters,work)?;
                        let mut tracker=histories.borrow_mut();
                        let call=tracker.boundary(span,false);
                        tracker.append(&mut entry,call);
                        drop(tracker);
                        pending.row+=1;
                        if let Some(exact)=&mut exact_group {exact.reached.push(provider);}
                        stack.push(Frame { target:provider, machine:Machine::enter(callee,&histories,
                            Some(CallableHistoryEntry(IntegerInputs(vec![entry]))),actual_storage.is_none(),field_read,array_read,
                            math_call,scalar_getter,provider_call)?, pending:None });
                        continue;
                    }
                    if pending.row!=cursor.path.0.len() { return None; }
                    let returned=histories.borrow().boundary(span,true);
                    let work=roots.ordinary_local_work.get_or_insert(0);
                    for (row,lanes) in std::mem::take(&mut cursor.path.0).into_iter().zip(std::mem::take(receipts)) {
                        for lane in lanes {
                            let mut result=apply_grouped_lane(&row,&arguments.operands,arguments.destinations.as_deref(),
                                group.bindings.len(),roots.axes.len(),lane,work)?;
                            for row in &mut result.0 {histories.borrow_mut().append(row,returned.clone());}
                            cursor.path.0.append(&mut result.0);
                        }
                    }
                    if arguments.destinations.is_none() {
                        for (binding,ty) in &group.bindings {roots.add(binding,ty);}
                    }
                    roots.ordinary_comparison_work.get_or_insert(0);
                    if cursor.path.0.iter().any(|row|row.affine.is_some()) {roots.affine_work.get_or_insert(0);}
                    frame.pending=None;
                    continue;
                }
                if pending.row!=0 || !pending.receipts.is_empty() || pending.route.is_some()
                    || pending.grouped.is_some() {return None;}
                if let Some(exact)=&mut exact_group {
                    if !cursor.path.is_unreachable() {exact.reached.push(provider);}
                }
                if super::super::checker_project::closed_direct_grouped_requirements(callee) {
                    let mut valid = true;
                    let mut check = |mut failure: IntegerCheckFailure<'_>| {
                        let mut tracker = histories.borrow_mut();
                        let pass = (|| {
                            let node = failure.state.0.first()?.callable_history;
                            tracker.charge(failure.state.0.len().saturating_add(failure.axes.len()))?;
                            for row in &mut failure.state.0 {
                                if row.callable_history != node { return None; }
                                row.callable_history = 0;
                            }
                            record(provider, failure, tracker.steps(node)?)
                        })();
                        match pass {
                            Some(true) => tracker.stopped = true,
                            Some(false) => {},
                            None => { valid = false; tracker.stopped = true; }
                        }
                    };
                    let progress = resume_grouped_requirements(body,callee,group,signature,roots,cursor,
                        Some((&histories,owner)),None,&mut check);
                    if !valid { return None; }
                    if histories.borrow().stopped { return Some(CallableHistoryCompletion::LimitReached); }
                    let active = progress?;
                    observed.set(observed.get() || active);
                } else {
                    resume_plain_result_group(body,callee,group,signature,roots,cursor,Some((&histories,owner)))?;
                }
                frame.pending = None;
                continue;
            }
            if let ExactCallEffect::Scalar {binding:Some(binding),ty,..}=pending.effect {
                if is_integer_type(ty)
                    && body.structure.checker_integer_call_locals.values().any(|origin|origin.call==site && &origin.binding==binding)
                    && actual_storage.is_none() && pending.row==0 && pending.route.is_none()
                    && pending.computed.is_empty() && pending.receipts.is_empty() && pending.grouped.is_none()
                    && matches!(body.resolved_call_site(site).map(|resolved|&resolved.target),
                        Some(super::super::ResolvedCallTarget::ModuleCallable { .. }))
                {
                    let choice=resolve(target,body,site,signature,None)?;
                    if let FiniteHistoryCall::OrdinaryRank {target:callee,plan}=choice {
                        use super::super::checker_project::ordinary_invariant_return::ProjectedOutput;
                        // The retained coordinates below must outlive the
                        // local call, its subsequent branches and the report.
                        // Validate only immutable original formals/literals in
                        // this frame; neither shadow locals nor another
                        // frame may reinterpret an activation's axes.
                        if target!=root || !body.assignments.is_empty()
                            || roots.lookup(binding).is_some() || callee.0!=target.0
                            || body.call_occurrences.iter().any(|call| {
                                let Some(signature)=body.checked_call_signatures.get(&call.ordinal) else {return true;};
                                !matches!(resolve(target,body,call.ordinal,signature,None),Some(FiniteHistoryCall::OrdinaryRank {..}))
                            })
                        {return None;}
                        let callee=body_of(callee)?;
                        let span=body.occurrences.get(site.0)?.span;
                        let output_axis=roots.axes.len();
                        let mut fuel=work.get();
                        let mut output=Vec::new();
                        for row in &cursor.path.0 {
                            let (operands,entry)=project_wide_scalar_call(body,site,signature,roots,row,&mut fuel)?;
                            charge_call_work(&mut fuel,callee.occurrences.len())?;
                            let lanes=plan.projected_output(callee,&entry.cells,&mut fuel)?;
                            let stages=plan.history_stages().map(|(formal,guard,backedge,taken)| {
                                let operand=match operands.get(formal)? {
                                    Atom::Axis(axis) if *axis<roots.parameters=>ranked_return_paths::Operand::Axis(*axis),
                                    Atom::Literal(value)=>ranked_return_paths::Operand::Exact(value.clone()),
                                    _=>return None,
                                };
                                Some(RankedStage {operand,guard,backedge,taken})
                            }).collect::<Option<Vec<_>>>()?;
                            let history_id=ranked_calls.iter().position(|call|call.stages==stages)
                                .unwrap_or_else(||{let next=ranked_calls.len();ranked_calls.push(RankedCall{stages});next});
                            let orders=entry.formal_orders(operands.len(),&mut fuel)?;
                            let mut tracker=histories.borrow_mut();
                            let called=tracker.boundary(span,false);
                            let returned=tracker.boundary(span,true);
                            tracker.charge(lanes.len().checked_mul(2)?)?;
                            'typed_lanes: for (mut typed_lane,result) in lanes {
                                // Two formals can denote the same actual. A
                                // split on either formal restricts that one
                                // actual, including every occurrence of it.
                                for (left,operand) in operands.iter().enumerate() {
                                    let Atom::Axis(axis)=operand else {continue;};
                                    for (right,other) in operands.iter().enumerate().skip(left+1) {
                                        if !matches!(other,Atom::Axis(same) if same==axis) {continue;}
                                        use super::super::symbolic_integer::IntegerIntersection;
                                        let common=match typed_lane[left].intersection(&typed_lane[right]) {
                                            IntegerIntersection::Changed(set)=>Rc::new(set),
                                            IntegerIntersection::Unchanged=>Rc::clone(&typed_lane[left]),
                                            IntegerIntersection::Empty=>continue 'typed_lanes,
                                        };
                                        typed_lane[left]=Rc::clone(&common);
                                        typed_lane[right]=common;
                                    }
                                }
                                let mut base=row.clone();
                                tracker.append(&mut base,called);
                                tracker.append(&mut base,CallableHistoryStep::UnresolvedRankedReturn(history_id));
                                let (values,formula)=match result {
                                    ProjectedOutput::Literal(value)=>(vec![GroupResultOrigin::Literal(value)],None),
                                    ProjectedOutput::Formal(slot)=>(vec![GroupResultOrigin::Parameter(slot)],None),
                                    ProjectedOutput::Additive(terms)=>(Vec::new(),Some(terms.into_iter()
                                        .map(|(at,coefficient)|Some((operands.get(at)?.clone(),coefficient)))
                                        .collect::<Option<Vec<_>>>()?)),
                                };
                                let count=values.len();
                                let lane=GroupedReturnLane {entry:typed_lane,orders:orders.clone(),values,history:base.callable_history};
                                let mut resumed=apply_grouped_lane(&base,&operands,None,count,output_axis,lane,&mut fuel)?;
                                for row in &mut resumed.0 {
                                    if let Some(formula)=&formula {row.append_rank_result_formula(formula,ty,&mut fuel)?;}
                                    tracker.append(row,returned);
                                }
                                if formula.is_some() {
                                    // A verified affine result is another original typed
                                    // coordinate in this frame, not an independent range.
                                    roots.allow_ordinary_integer_locals = true;
                                    roots.allow_extended_scalar_locals = true;
                                    roots.closed_additive_guards = true;
                                    roots.ordinary_local_work.get_or_insert(0);
                                    roots.ordinary_comparison_work.get_or_insert(0);
                                }
                                output.append(&mut resumed.0);
                            }
                        }
                        work.set(fuel);
                        if output.is_empty() {return None;}
                        cursor.path=IntegerInputs(output);
                        roots.add(binding,ty);
                        if cursor.path.0.iter().any(|row|row.affine.is_some()) {roots.affine_work.get_or_insert(0);}
                        frame.pending=None;
                        continue;
                    }
                }
                if is_integer_type(ty) && signature.parameters.len()>2
                    && body.structure.checker_integer_call_locals.values().any(|origin|origin.call==site && &origin.binding==binding)
                {
                    if actual_storage.is_some() || !pending.receipts.is_empty() || !pending.computed.is_empty()
                        || signature.parameters.iter().any(|parameter|!is_integer_type(parameter))
                        || roots.lookup(binding).is_some()
                    {return None;}
                    let FiniteHistoryCall::Direct(child)=resolve(target,body,site,signature,None)? else {return None;};
                    let callee=body_of(child)?;
                    if !super::super::checker_project::closed_wide_selected_scalar(callee) {return None;}
                    let span=body.occurrences.get(site.0)?.span;
                    if pending.row==0 && pending.grouped.is_none() {
                        pending.grouped=Some((PreparedGroupedArguments {operands:Vec::new(),destinations:None},VecDeque::new()));
                        pending.route=Some(FiniteHistoryCall::Direct(child));
                    }
                    let (_,receipts)=pending.grouped.as_mut()?;
                    if receipts.len()!=pending.row {return None;}
                    if let Some(row)=cursor.path.0.get(pending.row) {
                        let mut fuel=work.get();
                        let (operands,mut entry)=project_wide_scalar_call(body,site,signature,roots,row,&mut fuel)?;
                        work.set(fuel);
                        if operands.len()!=signature.parameters.len() {return None;}
                        let mut tracker=histories.borrow_mut();
                        let call=tracker.boundary(span,false);
                        tracker.append(&mut entry,call);
                        drop(tracker);
                        pending.row+=1;
                        stack.push(Frame {target:child,machine:Machine::enter(callee,&histories,
                            Some(CallableHistoryEntry(IntegerInputs(vec![entry]))),true,
                            field_read,array_read,math_call,scalar_getter,provider_call)?,pending:None});
                        continue;
                    }
                    if pending.row!=cursor.path.0.len() {return None;}
                    let returned=histories.borrow().boundary(span,true);
                    let mut fuel=work.get();
                    for (row,lanes) in std::mem::take(&mut cursor.path.0).into_iter().zip(std::mem::take(receipts)) {
                        let (operands,_)=project_wide_scalar_call(body,site,signature,roots,&row,&mut fuel)?;
                        if lanes.is_empty() {return None;}
                        for lane in lanes {
                            let mut output=apply_grouped_lane(&row,&operands,None,1,roots.axes.len(),lane,&mut fuel)?;
                            for row in &mut output.0 {histories.borrow_mut().append(row,returned.clone());}
                            cursor.path.0.append(&mut output.0);
                        }
                    }
                    work.set(fuel);
                    roots.add(binding,ty);
                    roots.ordinary_comparison_work.get_or_insert(0);
                    if cursor.path.0.iter().any(|row|row.affine.is_some()) {roots.affine_work.get_or_insert(0);}
                    frame.pending=None;
                    continue;
                }
            }
            if let Some(row) = cursor.path.0.get(pending.row) {
                if row.symbolic_order() && !matches!(pending.effect,ExactCallEffect::Unit(_))
                    && !matches!((pending.effect,signature.parameters.as_slice()),
                        (ExactCallEffect::Scalar {binding:Some(_),ty,..},[_,..])
                            if is_integer_type(ty) && signature.parameters.len()<=2
                                && signature.parameters.iter().all(is_integer_type))
                {return None;}
                if roots.allow_selected_callable_locals
                    && matches!(body.resolved_call_site(site).map(|site| &site.target),
                        Some(super::super::ResolvedCallTarget::LocalCallable(_)))
                {
                    // A descriptor can select different targets on adjacent
                    // source paths. The waiting receipt belongs to this
                    // exact row, not to the previous visit of this call site.
                    let selected_callable::Value::Declaration(value) = selected_callable::selection(body, row, site)?
                        else { return None; };
                    pending.route = Some(resolve(target, body, site, signature, Some(value))?);
                } else if pending.route.is_none() {
                    pending.route = Some(resolve(target, body, site, signature, None)?);
                }
                let route = pending.route.as_ref()?;
                let child = route.target();
                let offset = route.scalar_offset();
                let span = body.occurrences.get(site.0)?.span;
                histories.borrow().charge(row.len().saturating_add(2))?;
                let mut path = IntegerInputs(vec![row.clone()]);
                let is_unit = matches!(pending.effect, ExactCallEffect::Unit(_));
                if offset != 0 && (!is_unit || child.0 != target.0 || provider_units.is_some()) { return None; }
                let (computed, floats) = if is_unit {
                    compute_observed_unit_operands(body,site,signature,roots,path.0.first_mut()?)?
                } else { (Vec::new(),Vec::new()) };
                let mut tracker = histories.borrow_mut();
                let mark = tracker.boundary(span, false);
                let history_row = path.0.first_mut()?;
                tracker.append(history_row, mark);
                tracker.charge(route.relay_spans().len())?;
                for &relay in route.relay_spans() {
                    let mark = tracker.boundary(relay,false);
                    tracker.append(history_row,mark);
                }
                let mut fuel = work.get();
                let mut entry = match pending.effect {
                    ExactCallEffect::Unit(_) => {
                        let operands = projected_unit_operands(body, site, signature, roots, &path, &computed, &mut fuel, offset)?;
                        work.set(fuel);
                        ProjectedUnitHistory { operands: &operands, row: path.0.first()? }.entry(signature.parameters.get(offset..)?, work)?
                    }
                    ExactCallEffect::TailInteger { ty,.. } if target==root && discard_root_scalar
                        && is_integer_type(ty) && signature.parameters.len()==1 => {
                        actual_nested_argument(body,site,roots,&path,true,false,None)
                            .callable_history_entry(&signature.parameters,work)?
                    }
                    ExactCallEffect::Scalar { binding, ty, .. }
                        if binding.is_some() || (roots.allow_projected_guard_calls && *ty == ScalarType::Bool
                            && super::super::checker_project::direct_history_boolean_inputs(&signature.parameters) && cursor.guard.is_some()) => {
                        let arg = if let Some(receipt) = body.structure.checker_ordinary_directive_calls.get(&site) {
                            ordinary_directive_arguments(&receipt.operands,&signature.parameters,roots,&path,true,true,Some(&mut fuel))?
                        } else { match signature.parameters.len() {
                            1 => actual_nested_argument(body, site, roots, &path, true,
                                *ty==ScalarType::Bool && signature.parameters.first()==Some(&ScalarType::Bool), None),
                            2 => nested_pair_argument(body, site, roots, &path, true, true, true, *ty==ScalarType::Bool, None)?,
                            _ => return None,
                        }};
                        work.set(fuel);
                        arg.callable_history_entry(&signature.parameters, work)?
                    }
                    _ => return None,
                };
                let caller_row = path.0.first()?;
                for row in &mut entry.0.0 {
                    row.callable_history = caller_row.callable_history;
                    row.storage = caller_row.storage.clone();
                }
                drop(tracker);
                let child_body = body_of(child)?;
                if is_unit && caller_row.has_projected_storage() {
                    let ids = child_body.boundary.checker_parameter_bindings.as_deref()?;
                    if ids.len() != signature.parameters.len().checked_sub(offset)? { return None; }
                    for (slot,value) in floats {
                        if signature.parameters.get(slot)? != &ScalarType::F32 { return None; }
                        for row in &mut entry.0.0 {
                            row.install_observed_float(ids.get(slot.checked_sub(offset)?)?.clone(), value)?;
                        }
                    }
                }
                if !computed.is_empty() { pending.computed.push_back((pending.row,computed)); }
                pending.row += 1;
                if is_unit && provider_units.is_some_and(|units| units.contains(&child)) {
                    use super::super::checker_project::ObservedExactValue;
                    let ids=child_body.boundary.checker_parameter_bindings.as_ref()?;
                    let [row] = entry.0.0.as_mut_slice() else { return None; };
                    let mut integer=row.cells.iter();
                    let args=ids.iter().zip(&signature.parameters).map(|(id,ty)| {
                        match ty {
                            ty if is_integer_type(ty) => {
                                let value = integer.next()?.singleton_value()?;
                                super::super::typecheck::integer_literal_fits_type(value,ty)
                                    .then(|| ObservedExactValue::Integer(ty.clone(),value.clone()))
                            }
                            ScalarType::F32=>Some(ObservedExactValue::F32(row.read_observed_float(id)?)),
                            _=>None,
                        }
                    }).collect::<Option<Vec<_>>>()?;
                    if integer.next().is_some() || ids.len()!=signature.parameters.len() { return None; }
                    let node=row.callable_history;
                    let ordered_prefix=|| histories.borrow().steps(node);
                    let (None,trace,cost)=provider_call?(body,site,args,Rc::make_mut(row.storage.as_mut()?),Some(&ordered_prefix))?
                        else { return None; };
                    let mut tracker=histories.borrow_mut();
                    tracker.charge(cost.saturating_add(1))?;
                    if let Some(trace)=trace { tracker.append(row,CallableHistoryStep::ObservedFloatTrace(trace)); }
                    pending.receipts.push_back(CallableHistoryCall::UnitPartitions(vec![UnitHistoryPiece {
                        storage:row.storage.take(),domains:std::mem::take(&mut row.cells),
                        orders:Vec::new(),sum_facts:None,steps:ReturnHistory::Shared(row.callable_history),
                    }]));
                    continue;
                }
                if let Some(exact)=&mut exact_group {exact.reached.push(child);}
                stack.push(Frame { target: child, machine: Machine::enter(child_body, &histories, Some(entry), actual_storage.is_none(), field_read, array_read, math_call, scalar_getter, provider_call)?, pending: None });
                continue;
            }
            if pending.row != cursor.path.0.len() || pending.receipts.len() != pending.row { return None; }
            if matches!(pending.effect,ExactCallEffect::TailInteger {..}) {
                if target!=root || !discard_root_scalar || pending.route.as_ref()?.scalar_offset()!=0
                    || pending.receipts.iter().any(|receipt|
                        !matches!(receipt,CallableHistoryCall::ScalarPartitions(parts,_) if !parts.is_empty()))
                {return None;}
                return Some(CallableHistoryCompletion::Exhausted(observed.get() || roots.reached_obligation));
            }
            if let ExactCallEffect::Scalar { binding, ty, .. } = pending.effect {
                if *ty == ScalarType::Bool {
                    if !roots.allow_projected_guard_calls || !pending.computed.is_empty()
                        || pending.route.as_ref()?.scalar_offset() != 0
                    { return None; }
                    let receipts = std::mem::take(&mut pending.receipts);
                    if binding.is_none() {
                        let guard = cursor.guard.as_ref()?;
                        if guard.next.is_some() || guard.returned.is_some() { return None; }
                    } else if cursor.guard.is_some() || roots.lookup(binding?).is_some() {
                        return None;
                    }
                    let [mut rejected, mut accepted] = resume_boolean_lanes(
                        body, site, signature, roots, &mut cursor.path, receipts, &histories)?;
                    if let Some(binding) = binding {
                        roots.add(binding, ty);
                        rejected.append_local(IntegerSet::singleton(&BigInt::default()));
                        accepted.append_local(IntegerSet::singleton(&BigInt::from(1u8)));
                        rejected.0.extend(accepted.0);
                        cursor.path = rejected;
                    } else {
                        cursor.guard.as_mut()?.returned = Some([rejected, accepted]);
                    }
                    frame.pending = None;
                    continue;
                }
            }
            // The call item was parked before evaluating a row or emitting an effect.
            // Visit that item once with the now-owned receipts, then continue normally.
            cursor.next = cursor.next.checked_sub(1)?;
            roots.ready_history_call = Some(site);
            if !roots.ready_unit_arguments.is_empty() || roots.ready_callback_argument_offset != 0 { return None; }
            roots.ready_callback_argument_offset = pending.route.as_ref().map_or(0,FiniteHistoryCall::scalar_offset);
            roots.ready_unit_arguments = std::mem::take(&mut pending.computed);
            ready_site = Some(site);
            ready = std::mem::take(&mut pending.receipts);
            frame.pending = None;
        }
        let mut apply = |_: &FunctionCallSites, site, _: &CheckedCallSignature, _: NestedIntegerArgument<'_>, ty: &ScalarType| {
            if Some(site) != ready_site { return None; }
            accept_callable_history_return(&histories, ready.pop_front()?, ty)
        };
        let mut unpublishable = false;
        let mut sink = |mut failure: IntegerCheckFailure<'_>| {
            let mut tracker = histories.borrow_mut();
            let accepted = (|| {
                let node = failure.state.0.first()?.callable_history;
                tracker.charge(failure.state.0.len().saturating_add(failure.axes.len()))?;
                for row in &mut failure.state.0 {
                    if row.callable_history != node { return None; }
                    row.callable_history = 0;
                }
                let steps=tracker.steps(node)?;
                if steps.iter().any(|step|matches!(step,CallableHistoryStep::UnresolvedRankedReturn(_))) {
                    if target!=root {return None;}
                    ranked_return_paths::publish(failure,&steps,&ranked_calls,
                        &mut |failure,steps|record(target,failure,steps))
                } else {
                    record(target,failure,steps)
                }
            })();
            match accepted { Some(true) => tracker.stopped = true, Some(false) => {},
                None => { unpublishable = true; tracker.stopped = true; } }
        };
        let outcome = match &mut frame.machine {
            Machine::Unit { roots, block } => {
                let mut failed = IntegerFailureCollection { continuation: IntegerRequirementContinuation::Empty,
                    projected: None, allow_projected_calls: true, allow_contextual_local_transfers: false, sink: &mut sink };
                let progress = if let Some(&condition) = guard_frontiers.and_then(|frontiers| frontiers.get(&target)) {
                    // A true or unknown row would reach an unadmitted body.
                    // Never return a receipt for it or turn it into an empty lane.
                    if ready_site.is_some() || actual_storage.is_none() || block.next != 0 { return None; }
                    if block.path.0.len() != 1 { return None; }
                    let mut row = block.path.0.pop()?;
                    if !row.has_projected_storage() || evaluate_observed_boolean(body,condition,roots,&mut row)? { return None; }
                    let mut path = IntegerInputs(vec![row]);
                    histories.borrow_mut().append_rows(&mut path,body.occurrences.get(condition.0)?.span,false)?;
                    Some(IntegerControl::Continue(path))
                } else {
                    drive_integer_block::<false, true, _, false>(body, roots, block, None, None,
                        &mut Some(&mut apply), &mut Some(&mut failed), &mut &mut [][..], (), false, None, None, None)
                };
                if unpublishable { return None; }
                if histories.borrow().stopped { return Some(CallableHistoryCompletion::LimitReached); }
                match progress? {
                    IntegerControl::PendingCall(effect) => Outcome::Park(effect),
                    IntegerControl::Continue(path) => {
                        observed.set(observed.get() || roots.reached_obligation);
                        let mut pieces = Vec::with_capacity(path.0.len());
                        for row in path.0 {
                            let domains = row.cells.get(..roots.parameters)?;
                            histories.borrow().charge(domains.iter().map(|d| 1+d.interval_count()).sum())?;
                            let mut fuel=work.get();
                            let orders=row.formal_orders(roots.parameters,&mut fuel)?;
                            work.set(fuel);
                            pieces.push(UnitHistoryPiece { storage: row.storage, domains: domains.to_vec(), orders,
                                sum_facts: row.additive_sum_facts, steps: ReturnHistory::Shared(row.callable_history) });
                        }
                        Outcome::Return(CallableHistoryCall::UnitPartitions(pieces))
                    }
                    _ => return None,
                }
            }
            Machine::Group { roots, block, returned } => {
                let mut failed=IntegerFailureCollection {
                    continuation:IntegerRequirementContinuation::Empty,
                    projected:None,allow_projected_calls:true,allow_contextual_local_transfers:false,sink:&mut sink
                };
                let progress=drive_integer_block::<false,true,_,false>(body,roots,block,None,None,
                    &mut Some(&mut apply),&mut Some(&mut failed),&mut &mut [][..],
                    CaptureGroupedReturn(returned, 2),false,None,None,None);
                if unpublishable {return None;}
                if histories.borrow().stopped {return Some(CallableHistoryCompletion::LimitReached);}
                match progress? {
                    IntegerControl::PendingCall(effect)=>Outcome::Park(effect),
                    IntegerControl::Returned=>{
                        observed.set(observed.get() || roots.reached_obligation);
                        Outcome::Group(std::mem::take(returned.get_mut()))
                    },
                    IntegerControl::Continue(path) if path.is_unreachable()=>{
                        observed.set(observed.get() || roots.reached_obligation);
                        Outcome::Group(std::mem::take(returned.get_mut()))
                    },
                    _=>return None,
                }
            },
            Machine::Scalar { cursor, inputs } => {
                // A closed unary provider may return an affine expression
                // from its own typed branch. Do not lift this to a second
                // independent input axis or permit an unauthenticated call.
                let arithmetic = inputs.len() == 1 && body.checker_pure_calling_frame()
                    && body.call_occurrences.is_empty() && body.structure.module_storage_uses.is_empty();
                let boolean = cursor.tail == Some(&ScalarType::Bool);
                let independent = cursor.discards_symbolic_integer_return()
                    || (boolean && target==root && discard_root_scalar && cursor.discarded_return==Some(false));
                let requirements=super::super::checker_project::closed_projected_integer_requirement_body(body);
                let computed_contract=inputs.len()==1
                    && (requirements || cursor.roots.projected_history_prunes.is_some())
                    && !body.structure.checker_integer_final_operations.is_empty();
                let progress = if independent {
                    // The shared history already suspends unresolved bound
                    // calls. A ready receipt must not re-enter exact suspension.
                    let tail=cursor.roots.allow_real_integer_tail_call;
                    cursor.advance::<true>(body, Some(&mut apply), false, tail, false, true, &mut sink)
                } else if boolean {
                    cursor.advance::<true>(body, None, false, false, false, true, &mut sink)
                } else if super::super::checker_project::closed_selected_callable_history(body) {
                    // The selected descriptor may only be consumed after this
                    // exact checked call returns its owned scalar partition.
                    cursor.advance::<true>(body, Some(&mut apply), false, false, false, true, &mut sink)
                } else if requirements || cursor.roots.projected_history_prunes.is_some() {
                    cursor.advance::<true>(body, None, false, computed_contract, computed_contract, false, &mut sink)
                } else if cursor.roots.projected_scalar_local_write {
                    cursor.advance::<false>(body, None, false, false, false, true, &mut sink)
                } else {
                    cursor.advance::<false>(body, Some(&mut apply), false, arithmetic, arithmetic, false, &mut sink)
                };
                if unpublishable { return None; }
                if histories.borrow().stopped { return Some(CallableHistoryCompletion::LimitReached); }
                match progress? {
                    ExactCallProgress::Pending(effect) => Outcome::Park(effect),
                    ExactCallProgress::Done { active, result: ActualCallResult::Unit | ActualCallResult::EmptyUnit }
                        if independent && target == root => {
                        if !ready.is_empty() || cursor.roots.ready_history_call.is_some()
                            || !cursor.roots.ready_unit_arguments.is_empty()
                            || cursor.roots.ready_callback_argument_offset != 0 { return None; }
                        return Some(CallableHistoryCompletion::Exhausted(observed.get() || active));
                    }
                    ExactCallProgress::Done {active:false,result:ActualCallResult::Unit}
                        if !independent && cursor.selected_wide_entry.is_some()=>{
                        Outcome::Group(cursor.selected_wide_receipt.take()?)
                    }
                    ExactCallProgress::Done { active, result } if !independent && (boolean || !active || requirements || cursor.roots.projected_history_prunes.is_some()) => {
                        observed.set(observed.get() || active);
                        let Machine::Scalar { cursor, inputs } = stack.pop()?.machine else { return None; };
                        if !ready.is_empty() { return None; }
                        let receipt = finish_closed_scalar_history(cursor, inputs, result, &histories)?;
                        stack.last_mut()?.pending.as_mut()?.receipts.push_back(receipt);
                        continue;
                    }
                    _ => return None,
                }
            }
        };
        let (roots, _) = frame.machine.parts();
        if !ready.is_empty() || roots.ready_history_call.is_some() || !roots.ready_unit_arguments.is_empty()
            || roots.ready_callback_argument_offset != 0 { return None; }
        match outcome {
            Outcome::Park(effect) => frame.pending = Some(Pending {
                effect,route:None,row:0,receipts:VecDeque::new(),computed:VecDeque::new(),grouped:None,
            }),
            Outcome::Group(lanes) => {
                stack.pop()?;
                if let Some(parent)=stack.last_mut() {
                    parent.pending.as_mut()?.grouped.as_mut()?.1.push_back(lanes);
                } else {
                    if actual_storage.is_some() {return None;}
                    if let Some(exact)=&mut exact_group {
                        if let Some(lane)=lanes.first() {
                            if lanes.len()!=1 { return None; }
                            let values=lane.values.iter().map(|output| match output {
                                GroupResultOrigin::Literal(value)=>Some(value.clone()),
                                GroupResultOrigin::Parameter(index)=>Some(lane.entry.get(*index)?.singleton_value()?.clone()),
                                GroupResultOrigin::AffineParameter(index,transform)=>
                                    Some(transform.apply_point(lane.entry.get(*index)?.singleton_value()?)),
                            }).collect::<Option<_>>()?;
                            *exact.receipt=Some((values,histories.borrow().steps(lane.history)?));
                        }
                    }
                    return Some(CallableHistoryCompletion::Exhausted(observed.get()));
                }
            }
            Outcome::Return(mut receipt) => {
                stack.pop()?;
                if let Some(parent) = stack.last_mut() {
                    let pending = parent.pending.as_mut()?;
                    let relay_spans = pending.route.as_ref()?.relay_spans();
                    if !relay_spans.is_empty() {
                        let CallableHistoryCall::UnitPartitions(pieces) = &mut receipt else { return None; };
                        let mut tracker = histories.borrow_mut();
                        for piece in pieces {
                            tracker.charge(relay_spans.len())?;
                            let ReturnHistory::Shared(node) = piece.steps else { return None; };
                            let mut tail = IntegerRow { callable_history:node,..IntegerRow::default() };
                            for &relay in relay_spans.iter().rev() {
                                let mark = tracker.boundary(relay,true);
                                tracker.append(&mut tail,mark);
                            }
                            piece.steps = ReturnHistory::Shared(tail.callable_history);
                        }
                    }
                    pending.receipts.push_back(receipt);
                }
                else {
                    if let Some((storage, record_return)) = actual_storage.take() {
                        let CallableHistoryCall::UnitPartitions(pieces) = receipt else { return None; };
                        let [piece] = pieces.as_slice() else { return None; };
                        let ReturnHistory::Shared(node) = piece.steps else { return None; };
                        record_return(histories.borrow().steps(node)?)?;
                        *storage = Rc::clone(piece.storage.as_ref()?);
                    }
                    return Some(CallableHistoryCompletion::Exhausted(observed.get()));
                }
            }
        }
    }
}


#[derive(Clone)]
pub(super) enum Atom { Literal(BigInt), Axis(usize), Affine(usize,Rc<IntegerAffineTransform>) }

fn authenticated_group_arguments(
    caller:&FunctionCallSites, group:&super::super::reference::CheckerIntegerCallGroup,
    signature:&CheckedCallSignature, roots:&mut IntegerRoots<'_>, path:&IntegerInputs,
) -> Option<Vec<Atom>> {
    if group.arguments.as_slice().len()!=signature.parameters.len() {return None;}
    group.arguments.as_slice().iter().zip(&signature.parameters)
        .map(|((site, origin), ty)| {
            if caller.structure.checked_types.expressions.get(site)? != ty { return None; }
            let value = match origin {
                CheckerIntegerCallArgument::PlainName | CheckerIntegerCallArgument::ExactBoolean(None) => {
                    let PlainNameIdentity::Lexical(binding) = caller.prepared_plain_name(*site)? else { return None; };
                    let (axis, actual) = roots.lookup(binding)?;
                    if actual != ty { return None; }
                    return Some(Atom::Axis(axis));
                }
                CheckerIntegerCallArgument::AffineLexical { source, steps } => {
                    let PlainNameIdentity::Lexical(binding) = caller.prepared_plain_name(*source)? else { return None; };
                    let (axis, actual) = roots.lookup(binding)?;
                    if actual != ty { return None; }
                    let (min,max) = super::super::typecheck::integer_bounds(ty)?;
                    let steps = steps.iter().map(|(reflected, amount)|
                        IntegerAffineTransform::unit(*reflected,amount.clone())).collect::<Vec<_>>();
                    let mut composed = IntegerAffineTransform::unit(false,BigInt::from(0));
                    for step in &steps { composed = step.compose(&composed); }
                    for row in &path.0 {
                        let original = row.get(axis)?;
                        let mut values = Rc::clone(original);
                        for step in &steps {
                            step.fits(&values,&min,&max)?;
                            values = Rc::new(step.apply(&values,false));
                        }
                        charge_call_work(roots.ordinary_local_work.get_or_insert(0),
                            original.interval_count().saturating_mul(steps.len()).saturating_add(1))?;
                    }
                    return Some(Atom::Affine(axis,Rc::new(composed)));
                }
                CheckerIntegerCallArgument::Literal(value) => value.clone(),
                CheckerIntegerCallArgument::ExactBoolean(Some(value)) if *ty == ScalarType::Bool =>
                    BigInt::from(u8::from(*value)),
                _ => return None,
            };
            if *ty == ScalarType::Bool {
                bool_result_lane(&value)?;
            } else if !super::super::typecheck::integer_literal_fits_type(&value, ty) {
                return None;
            }
            Some(Atom::Literal(value))
        }).collect()
}

fn project_wide_scalar_call(
    body:&FunctionCallSites, site:OccurrenceOrdinal, signature:&CheckedCallSignature,
    roots:&IntegerRoots<'_>, row:&IntegerRow, work:&mut usize,
)->Option<(Vec<Atom>,IntegerRow)> {
    let path=IntegerInputs(vec![row.clone()]);
    let operands=projected_unit_operands(body,site,signature,roots,&path,&[],work,0)?
        .into_iter().map(|operand| match operand {
            CallableHistoryOperand::Axis(_,axis)=>Atom::Axis(axis),
            CallableHistoryOperand::Exact((_,value))=>Atom::Literal(value.clone()),
        }).collect::<Vec<_>>();
    let entry=project_grouped_parent(row,&operands,&signature.parameters,work)?;
    Some((operands,entry))
}

struct PreparedGroupedArguments {
    operands: Vec<Atom>,
    destinations: Option<Vec<usize>>,
}

fn prepare_grouped_arguments<'a>(
    caller:&FunctionCallSites, callee:&FunctionCallSites,
    group:&super::super::reference::CheckerIntegerCallGroup,
    signature:&CheckedCallSignature, roots:&mut IntegerRoots<'a>, path:&IntegerInputs,
) -> Option<PreparedGroupedArguments> {
    let formals=&callee.boundary.parameters;
    let identities=callee.boundary.checker_parameter_bindings.as_deref()?;
    if formals.len()!=identities.len() || formals.len()!=signature.parameters.len()
        || formals.len()!=group.arguments.as_slice().len()
        || group.bindings.len()>callee.boundary.results.len()
        || group.bindings.iter().zip(&callee.boundary.results).any(|((_,ty),output)| ty!=&output.ty)
    { return None; }
    if formals.iter().zip(&signature.parameters).any(|(formal,ty)| &formal.ty!=ty) {return None;}
    let operands=authenticated_group_arguments(caller,group,signature,roots,path)?;
    let destinations = if group.assignment {
        let mut used = HashSet::new();
        Some(group.bindings.iter().map(|(binding, ty)| {
            let (axis, actual) = roots.lookup(binding)?;
            (axis >= roots.parameters && actual==ty && used.insert(axis)).then_some(axis)
        }).collect::<Option<Vec<_>>>()?)
    } else {
        if group.bindings.iter().any(|(binding,_)| roots.lookup(binding).is_some()) { return None; }
        None
    };
    Some(PreparedGroupedArguments {operands,destinations})
}

pub(super) fn project_grouped_parent(row:&IntegerRow, operands:&[Atom],
    parameters:&[ScalarType], work:&mut usize) -> Option<IntegerRow> {
    let mut materialized=row.clone();
    let mut operands_in_frame=Vec::with_capacity(operands.len());
    for (operand,ty) in operands.iter().zip(parameters) {
        operands_in_frame.push(match operand {
            Atom::Literal(value)=>CallableHistoryOperand::Exact((ty,value)),
            Atom::Axis(axis)=>CallableHistoryOperand::Axis(ty,*axis),
            Atom::Affine(axis,transform)=>{
                let computed=materialized.len();
                let plan=materialized.prepare_affine(*axis,materialized.get(*axis)?,transform,work)?;
                materialized.append_affine(plan);
                CallableHistoryOperand::Axis(ty,computed)
            }
        });
    }
    let cost=Cell::new(0);
    let CallableHistoryEntry(IntegerInputs(mut rows))=
        ProjectedUnitHistory { operands:&operands_in_frame, row:&materialized }
            .entry_with_orders(parameters,&cost,false)?;
    if rows.len()!=1 {return None;}
    let mut child=rows.pop()?;
    charge_call_work(work,cost.get())?;
    child.callable_history=row.callable_history;
    if row.symbolic_order() {
        // Materialization has authenticated the actual transformed
        // argument. Project from that same row, including reflections,
        // rather than reconstructing an unsigned approximation of it.
        let axes=operands_in_frame.iter().enumerate().filter_map(|(slot,operand)|match operand {
            CallableHistoryOperand::Axis(_,axis)=>Some((*axis,slot,BigInt::default())),
            CallableHistoryOperand::Exact(..)=>None,
        }).collect::<Vec<_>>();
        let orders=materialized.project_orders(&axes,work)?;
        let mut projected=child.normalize_orders(&orders,work)?.0;
        if projected.len()!=1 {return None;}
        child=projected.pop()?;
    }
    Some(child)
}

pub(super) fn apply_grouped_lane(row:&IntegerRow, operands:&[Atom], destinations:Option<&[usize]>,
    output_count:usize, axis_count:usize, lane:GroupedReturnLane, work:&mut usize,
) -> Option<IntegerInputs> {
    let GroupedReturnLane {entry,values,history:ending,orders}=lane;
    if entry.len()!=operands.len() { return None; }
    let mut continuation=row.clone();
    for (operand,selected) in operands.iter().zip(&entry) {
        match operand {
            Atom::Axis(axis)=>{
                if !selected.is_subset_of(continuation.get(*axis)?) { return None; }
                continuation.replace_domain(*axis,Rc::clone(selected));
            },
            Atom::Affine(axis,transform)=>{
                let inverse=transform.apply(selected,true);
                if !inverse.is_subset_of(continuation.get(*axis)?) { return None; }
                continuation.replace_domain(*axis,Rc::new(inverse));
            },
            Atom::Literal(value)=>{
                if selected.singleton_value()!=Some(value) { return None; }
            }
        }
    }
    continuation.callable_history = ending;
    let mut changes=destinations.map(|_| vec![None;axis_count]);
    for (slot,value) in values.into_iter().take(output_count).enumerate() {
        let source = match value {
            GroupResultOrigin::Literal(value) => ParallelScalarSource::Literal(Rc::new(IntegerSet::singleton(&value))),
            GroupResultOrigin::Parameter(index) => match operands.get(index)? {
                Atom::Axis(axis)=> ParallelScalarSource::Copy(*axis),
                Atom::Affine(axis,transform)=>ParallelScalarSource::Affine(*axis,Rc::clone(transform)),
                Atom::Literal(..)=> ParallelScalarSource::Literal(Rc::clone(entry.get(index)?)),
            },
            GroupResultOrigin::AffineParameter(index,transform) => match operands.get(index)? {
                Atom::Axis(axis)=> ParallelScalarSource::Affine(*axis,transform),
                Atom::Affine(axis,argument)=>ParallelScalarSource::Affine(*axis,Rc::new(transform.compose(argument))),
                Atom::Literal(..)=> ParallelScalarSource::Literal(Rc::new(transform.apply(entry.get(index)?,false))),
            },
        };
        if let Some(changes)=changes.as_mut() {
            changes[*destinations?.get(slot)?]=Some(source);
        } else {
            match source {
                ParallelScalarSource::Copy(axis) => continuation.append_alias(axis,Rc::clone(continuation.get(axis)?)),
                ParallelScalarSource::Literal(value) => continuation.cells.push(value),
                ParallelScalarSource::Affine(axis,transform) => {
                    // Adding a deterministic affine view cannot discard or
                    // broaden the old row's constraints; it is re-closed below.
                    let plan=continuation.prepare_affine(axis,continuation.get(axis)?,&transform,work)?;
                    continuation.append_affine(plan);
                }
            }
        }
    }
    let zero=BigInt::default();
    let actual = |index| -> Option<Option<(usize,bool,&BigInt)>> {
        match operands.get(index)? {
            Atom::Axis(axis)=>Some(Some((*axis,false,&zero))),
            Atom::Affine(axis,map)=>Some(Some((*axis,map.reflected,&map.offset))),
            Atom::Literal(..)=>Some(None),
        }
    };
    let mut mapped=Vec::new();
    for edge in orders {
        if let (Some(left),Some(right))=(actual(edge.left)?,actual(edge.right)?) {
            mapped.push(edge.substitute(left,right));
        }
    }
    let mut transferred=continuation.normalize_orders(&mapped,work)?;
    if let Some(changes)=changes { transferred=transferred.parallel_overwrite(&changes,work)?; }
    Some(transferred)
}

/// Use the normal checker block cursor for a directive-bearing provider,
/// retaining the exact invocation lineage for all reached child obligations.
pub(super) fn resume_grouped_requirements<'a>(
    caller: &'a FunctionCallSites, callee: &'a FunctionCallSites,
    group: &'a super::super::reference::CheckerIntegerCallGroup,
    signature: &CheckedCallSignature, roots: &mut IntegerRoots<'a>, cursor: &mut IntegerBlockCursor,
    history: Option<(&'a RefCell<CallableHistories<'a>>, Option<usize>)>,
    startup: Option<(&'a wosy_syntax::SourceIdentity, super::super::checker_project::failure_search::SharedStartupTrace)>,
    sink: &mut dyn FnMut(IntegerCheckFailure<'a>),
) -> Option<bool> {
    let PreparedGroupedArguments {operands,destinations}=prepare_grouped_arguments(caller,callee,group,signature,roots,&cursor.path)?;
    let formals=&callee.boundary.parameters;
    let identities=callee.boundary.checker_parameter_bindings.as_deref()?;
    let at=caller.occurrences.get(group.call.0)?.span;
    let boundaries = history.map(|(tracker,_)| {
        let tracker = tracker.borrow();
        (tracker.boundary(at,false),tracker.boundary(at,true),tracker.step_owner)
    });
    let mut active = false;
    for mut row in std::mem::take(&mut cursor.path.0) {
        if let Some(((tracker,_),(entered,..)))=history.zip(boundaries.as_ref()) {
            tracker.borrow_mut().append(&mut row,entered.clone());
        }
        let work=roots.ordinary_local_work.get_or_insert(0);
        let mut child=project_grouped_parent(&row,&operands,&signature.parameters,work)?;
        let mut child_roots = IntegerRoots {
            callable_history: history.map(|(history,_)| history), startup_trace: startup.clone(),
            ordinary_comparison_work: Some(0), ordinary_local_work: Some(0),
            allow_symbolic_history_locals: true,
            allow_ordinary_affine_overwrites: !callee.assignments.is_empty(), ..IntegerRoots::default()
        };
        for (identity,formal) in identities.iter().zip(formals) {child_roots.add(identity,&formal.ty);}
        child_roots.parameters=child_roots.axes.len();
        grouped_entry(&mut child_roots,callee,&mut child)?;
        let mut child_cursor = IntegerBlockCursor::new(callee.structure.root,child_roots.axes.len(),IntegerInputs(vec![child]));
        let retained = RefCell::new(Vec::new());
        let mut failures = IntegerFailureCollection { continuation: IntegerRequirementContinuation::Empty,
            projected: None, allow_projected_calls: true, allow_contextual_local_transfers: false,sink };
        if let Some((history,owner))=history { history.borrow_mut().step_owner=owner; }
        let progress = drive_integer_block::<false,true,_,false>(callee,&mut child_roots,&mut child_cursor,
            None,None,&mut None,&mut Some(&mut failures),&mut &mut [][..], CaptureGroupedReturn(&retained, 2),false,None,None,None);
        if let Some(((tracker,_),(_,_,caller_owner)))=history.zip(boundaries.as_ref()) {
            tracker.borrow_mut().step_owner=*caller_owner;
            if tracker.borrow().stopped { return Some(true); }
        }
        match progress? {
            IntegerControl::Returned => {},
            IntegerControl::Continue(path) if path.is_unreachable() => {},
            _ => return None,
        }
        active |= child_roots.reached_obligation;
        for lane in retained.into_inner() {
            let work=roots.ordinary_local_work.get_or_insert(0);
            let mut transferred=apply_grouped_lane(&row,&operands,destinations.as_deref(),
                group.bindings.len(),roots.axes.len(),lane,work)?;
            if let Some(((tracker,_),(_,returned,_)))=history.zip(boundaries.as_ref()) {
                for continuation in &mut transferred.0 {
                    tracker.borrow_mut().append(continuation,returned.clone());
                }
            }
            cursor.path.0.append(&mut transferred.0);
        }
    }
    if destinations.is_none() {
        for (binding,ty) in &group.bindings { roots.add(binding,ty); }
    }
    roots.ordinary_comparison_work.get_or_insert(0);
    if cursor.path.0.iter().any(|row| row.affine.is_some()) { roots.affine_work.get_or_insert(0); }
    Some(active)
}

/// Execute one already exact physical activation through the same finite
/// grouped graph used for symbolic roots, then assign all receiver outputs.
pub(super) fn resume_observed_grouped_call<'a>(
    caller:&FunctionCallSites,callee:&FunctionCallSites,
    group:&'a super::super::reference::CheckerIntegerCallGroup, signature:&CheckedCallSignature,
    roots:&mut IntegerRoots<'a>,cursor:&mut IntegerBlockCursor,
    execute:&mut dyn FnMut(&[&BigInt])->Option<Option<Vec<BigInt>>>,
) -> Option<bool> {
    let PreparedGroupedArguments{operands,destinations}=prepare_grouped_arguments(caller,callee,group,signature,roots,&cursor.path)?;
    if cursor.path.0.len()>1 {return None;}
    for row in std::mem::take(&mut cursor.path.0) {
        let work=roots.ordinary_local_work.get_or_insert(0);
        let entry=project_grouped_parent(&row,&operands,&signature.parameters,work)?;
        let args=entry.cells.iter().map(|value|value.singleton_value()).collect::<Option<Vec<_>>>()?;
        let Some(values)=execute(&args)? else {continue;};
        if values.len()!=callee.boundary.results.len() {return None;}
        let lane=GroupedReturnLane{orders:Vec::new(),entry:entry.cells,values:values.into_iter().map(GroupResultOrigin::Literal).collect(),
            history:row.callable_history};
        let mut result=apply_grouped_lane(&row,&operands,destinations.as_deref(),group.bindings.len(),roots.axes.len(),lane,work)?;
        cursor.path.0.append(&mut result.0);
    }
    if destinations.is_none() { for (binding,ty) in &group.bindings {roots.add(binding,ty);} }
    roots.ordinary_comparison_work.get_or_insert(0);
    if cursor.path.0.iter().any(|row|row.affine.is_some()) {roots.affine_work.get_or_insert(0);}
    Some(!cursor.path.is_unreachable())
}

/// A pure direct tuple of checked formals and literals has no callee
/// effects to replay. Keep each caller row intact, sample its arguments once,
/// and attach all returned atoms to that same row. A typed false branch can
/// only refine the original coordinate, never a separately joined image.
pub(super) fn resume_plain_result_group<'a>(
    caller: &FunctionCallSites, callee: &FunctionCallSites,
    group: &'a super::super::reference::CheckerIntegerCallGroup,
    signature: &CheckedCallSignature, roots: &mut IntegerRoots<'a>,
    cursor: &mut IntegerBlockCursor, histories: Option<(&RefCell<CallableHistories<'a>>, Option<usize>)>,
) -> Option<Vec<(super::super::ByteSpan, bool)>> {
    let result = super::super::checker_project::plain_integer_result_group(callee)?;
    if callee.boundary.results.len() < group.bindings.len() || group.arguments.as_slice().len() != signature.parameters.len()
    { return None; }
    let destinations = if group.assignment {
        let mut used = std::collections::HashSet::new();
        let axes = group.bindings.iter().map(|(binding, ty)| {
            let (axis, actual) = roots.lookup(binding)?;
            (axis >= roots.parameters && actual == ty && used.insert(axis)).then_some(axis)
        }).collect::<Option<Vec<_>>>()?;
        Some(axes)
    } else {
        if group.bindings.iter().any(|(binding, _)| roots.lookup(binding).is_some()) { return None; }
        None
    };
    let arguments = authenticated_group_arguments(caller,group,signature,roots,&cursor.path)?;
    let outputs_for = |slots: &[(super::super::checker_project::PlainResultAtom, &ScalarType)],
                       rows: &IntegerInputs, work: &mut usize| slots.iter().enumerate()
        .map(|(position,(source, ty))| {
            if group.bindings.get(position).is_some_and(|(_, actual)| actual != *ty) { return None; }
            use super::super::checker_project::PlainResultAtom;
            match source {
                PlainResultAtom::Formal(index) => arguments.get(*index).cloned(),
                PlainResultAtom::Literal(value) => Some(Atom::Literal(value.clone())),
                PlainResultAtom::Affine { formal, reflected, offset } => {
                    let (min,max) = super::super::typecheck::integer_bounds(ty)?;
                    let step = IntegerAffineTransform::unit(*reflected,offset.clone());
                    // Only apply the operation in its real return arm. An
                    // unreceived trailing output was still evaluated.
                    match arguments.get(*formal)? {
                        Atom::Literal(value) => {
                            let actual = step.apply_point(value);
                            (min <= actual && actual <= max).then_some(Atom::Literal(actual))
                        }
                        Atom::Axis(axis) | Atom::Affine(axis,_) => {
                            let mapped = if let Atom::Affine(_, earlier) = arguments.get(*formal)? {
                                step.compose(earlier)
                            } else { step };
                            for row in &rows.0 {
                                let domain = row.get(*axis)?;
                                charge_call_work(work, domain.interval_count().saturating_add(1))?;
                                mapped.fits(domain,&min,&max)?;
                            }
                            Some(Atom::Affine(*axis,Rc::new(mapped)))
                        }
                    }
                }
            }
        }).collect::<Option<Vec<_>>>();
    let span = caller.occurrences.get(group.call.0)?.span;
    use super::super::checker_project::IntegerResultGroup;
    let mut lanes = Vec::new();
    let mut pending = vec![(callee.structure.root, std::mem::take(&mut cursor.path), Vec::new())];
    while let Some((node, path, prefix)) = pending.pop() {
        if path.0.is_empty() { continue; }
        charge_call_work(roots.ordinary_local_work.get_or_insert(0),
            1usize.saturating_add(path.0.len()).saturating_add(prefix.len()))?;
        match result.get(&node)? {
            IntegerResultGroup::Direct(outputs) => {
                let mut matches = outputs_for(outputs,&path,roots.ordinary_local_work.get_or_insert(0))?;
                matches.truncate(group.bindings.len());
                lanes.push((prefix, path, matches));
            }
            IntegerResultGroup::Branch { formal, operator, bound, condition, then_block, else_block } => {
                let (passing, failing) = match arguments.get(*formal)? {
                    Atom::Axis(axis) => path.split_axis(*axis, operator, bound)?,
                    Atom::Affine(axis, transform) => {
                        let (relation,bound) = transform.pull_back_cut(IntegerRelation::from_operator(operator)?,bound);
                        path.split_coordinate(*axis, |values| Some(values.split_relation(relation,&bound)))?
                    },
                    Atom::Literal(value) => {
                        let (yes, _) = IntegerSet::singleton(value).split(operator, bound)?;
                        if yes.is_empty() { (IntegerInputs::default(), path) }
                        else { (path, IntegerInputs::default()) }
                    }
                };
                if !failing.0.is_empty() {
                    let mut steps = prefix.clone();
                    steps.push((*condition,false));
                    pending.push((*else_block, failing, steps));
                }
                if !passing.0.is_empty() {
                    let mut steps = prefix;
                    steps.push((*condition,true));
                    pending.push((*then_block, passing, steps));
                }
            }
        }
    }
    let mut trace = histories.map(|(trace, _)| trace.borrow_mut());
    let boundaries = trace.as_ref().map(|trace| (trace.boundary(span, false), trace.boundary(span, true)));
    if histories.is_none() && lanes.len() > 1 { return None; }
    let selected = if histories.is_none() { lanes.first().map(|(steps, _, _)| steps.clone()).unwrap_or_default() } else { Vec::new() };
    for (steps, mut rows, outputs) in lanes {
        for row in &mut rows.0 {
            let cost = row.len().saturating_add(outputs.len()).saturating_add(2usize.saturating_add(steps.len()));
            if let Some((trace, (entered, _))) = trace.as_mut().zip(boundaries.as_ref()) {
                trace.charge(cost)?;
                trace.append(row, entered.clone());
                for &(condition, taken) in &steps {
                    let step = histories.and_then(|(_, owner)| owner)
                        .map_or(CallableHistoryStep::Branch(condition,taken),
                            |owner| CallableHistoryStep::ProviderBranch(owner,condition,taken));
                    trace.append(row, step);
                }
            } else {
                charge_call_work(roots.ordinary_local_work.get_or_insert(0), cost)?;
            }
            for output in outputs.iter().filter(|_| destinations.is_none()) {
                match output {
                    Atom::Axis(axis) => row.append_alias(*axis, Rc::clone(row.get(*axis)?)),
                    Atom::Affine(axis, transform) => {
                        let plan = row.prepare_affine(*axis,row.get(*axis)?,transform,
                            roots.ordinary_local_work.get_or_insert(0))?;
                        row.append_affine(plan);
                    }
                    Atom::Literal(value) => row.cells.push(Rc::new(IntegerSet::singleton(value))),
                }
            }
            if let Some((trace, (_, returned))) = trace.as_mut().zip(boundaries.as_ref()) {
                trace.append(row, returned.clone());
            }
        }
        if let Some(destinations) = &destinations {
            let mut changes = vec![None; roots.axes.len()];
            for (&axis, output) in destinations.iter().zip(&outputs) {
                changes[axis] = Some(match output {
                    Atom::Axis(old) => ParallelScalarSource::Copy(*old),
                    Atom::Affine(old, transform) => ParallelScalarSource::Affine(*old,Rc::clone(transform)),
                    Atom::Literal(value) => ParallelScalarSource::Literal(Rc::new(IntegerSet::singleton(value))),
                });
            }
            rows = rows.parallel_overwrite(&changes, roots.ordinary_local_work.get_or_insert(0))?;
        }
        cursor.path.0.append(&mut rows.0);
    }
    if destinations.is_none() {
        for (binding, ty) in &group.bindings { roots.add(binding, ty); }
    }
    if cursor.path.0.iter().any(|row| row.affine.is_some()) { roots.affine_work.get_or_insert(0); }
    roots.ordinary_comparison_work.get_or_insert(0);
    Some(selected)
}

fn resume_boolean_lanes(
    body: &FunctionCallSites, site: OccurrenceOrdinal, signature: &CheckedCallSignature,
    roots: &mut IntegerRoots<'_>, path: &mut IntegerInputs,
    receipts: VecDeque<CallableHistoryCall>, histories: &RefCell<CallableHistories<'_>>,
) -> Option<[IntegerInputs; 2]> {
    if path.0.len() != receipts.len() { return None; }
    if let [left,right]=signature.parameters.as_slice() {
        let lanes=resume_pair_boolean_lanes(body,site,[left,right],roots,path,receipts,histories)?;
        roots.ordinary_comparison_work=Some(roots.ordinary_comparison_work?.max(histories.borrow().work.get()));
        return Some(lanes);
    }
    let [input_ty] = signature.parameters.as_slice() else { return None; };
    let span = body.occurrences.get(site.0)?.span;
    let mut lanes = [IntegerInputs::default(), IntegerInputs::default()];
    for (row, receipt) in std::mem::take(&mut path.0).into_iter().zip(receipts) {
        let original = IntegerInputs(vec![row]);
        let arguments = if let Some(receipt)=body.structure.checker_ordinary_directive_calls.get(&site) {
            ordinary_directive_arguments(&receipt.operands,&signature.parameters,roots,&original,true,true,None)?
        } else { actual_nested_argument(body, site, roots, &original, true, *input_ty==ScalarType::Bool, None) };
        let [Some(argument), None] = arguments.callable_history_operands(false)? else { return None; };
        let CallableHistoryCall::ScalarPartitions(pieces, steps) = receipt else { return None; };
        if pieces.len() != steps.len() { return None; }
        let mut trace = histories.borrow_mut();
        let mut work = trace.work.get();
        for (piece, steps) in pieces.into_iter().zip(steps) {
            let mut joined = ScalarOutputRows::Guard {
                lanes: [IntegerInputs::default(), IntegerInputs::default()], work,
            };
            match argument {
                CallableHistoryOperand::Axis(_, axis) => {
                    transfer_unary_return_partitions(&original.0, axis, input_ty, &ScalarType::Bool,
                        roots.axes.len(), std::slice::from_ref(&piece), &mut joined,
                        &mut roots.affine_work, Some(&mut work))?;
                }
                CallableHistoryOperand::Exact((ty, value)) if ty == input_ty => {
                    charge_call_work(&mut work, piece.input.interval_count().saturating_add(1))?;
                    if !piece.input.contains(value) { continue; }
                    let literal = match &piece.output {
                        IntegerPartitionOutput::Singleton(output) => Rc::clone(output),
                        IntegerPartitionOutput::InputAlias if *input_ty == ScalarType::Bool =>
                            Rc::new(IntegerSet::singleton(value)),
                        _ => return None,
                    };
                    joined.push_singleton(original.0.first()?.clone(), literal)?;
                }
                _ => return None,
            }
            let ScalarOutputRows::Guard { lanes: rows, work: transfer_work } = joined else { return None; };
            // Both meters start from the same carried total. Add both
            // increments before restoring the structural return history.
            let before = trace.work.get();
            trace.work.set(work.checked_add(transfer_work.checked_sub(before)?)?);
            for (result, mut rows) in rows.into_iter().enumerate() {
                for row in &mut rows.0 {
                    trace.resume_history(row, &steps)?;
                    let returned = trace.boundary(span, true);
                    trace.append(row, returned);
                }
                lanes[result].0.extend(rows.0);
            }
            work = trace.work.get();
        }
    }
    roots.ordinary_comparison_work = Some(roots.ordinary_comparison_work?.max(histories.borrow().work.get()));
    Some(lanes)
}


fn resume_pair_boolean_lanes(
    body:&FunctionCallSites, site:OccurrenceOrdinal, types:[&ScalarType;2], roots:&IntegerRoots<'_>,
    path:&mut IntegerInputs, receipts:VecDeque<CallableHistoryCall>, histories:&RefCell<CallableHistories<'_>>,
)->Option<[IntegerInputs;2]> {
    let span=body.occurrences.get(site.0)?.span;
    if path.0.len()!=receipts.len() {return None;}
    let mut lanes=[IntegerInputs::default(),IntegerInputs::default()];
    for (row,receipt) in std::mem::take(&mut path.0).into_iter().zip(receipts) {
        let original=IntegerInputs(vec![row]);
        let argument=if let Some(receipt)=body.structure.checker_ordinary_directive_calls.get(&site) {
            let signature=body.structure.checker_directives.get(&site)?.call_signature.as_ref()?;
            ordinary_directive_arguments(&receipt.operands,&signature.parameters,roots,&original,true,true,None)?
        } else { nested_pair_argument(body,site,roots,&original,true,false,true,true,None)? };
        let [Some(left),Some(right)]=argument.callable_history_operands(false)? else {return None;};
        let operands=[left,right];
        let axes=operands.map(|operand| match operand {
            CallableHistoryOperand::Axis(_,axis)=>Some(axis),
            CallableHistoryOperand::Exact(_)=>None,
        });
        let CallableHistoryCall::ScalarPairPartitions(pair,hist)=receipt else {return None;};
        if pair.caller_axes!=[0,1] || pair.pieces.len()!=hist.len() {return None;}
        let mut trace=histories.borrow_mut();
        for (piece,steps) in pair.pieces.into_iter().zip(hist) {
            if piece.anchor!=1 || !piece.orders.is_empty() {return None;}
            for (position,operand) in operands.iter().enumerate() {
                if let CallableHistoryOperand::Exact((_,value))=operand {
                    if piece.inputs[position].singleton_value()!=Some(*value) {return None;}
                }
            }
            let mut work=trace.work.get();
            let before=work;
            let mut joined=ScalarOutputRows::Guard {lanes:[IntegerInputs::default(),IntegerInputs::default()],work};
            attach_pair_return(original.0.first()?,axes,types,&ScalarType::Bool,piece.inputs,&piece.output,&mut joined,&mut work)?;
            let ScalarOutputRows::Guard {lanes:partition,work:split_work}=joined else {return None;};
            trace.work.set(work.checked_add(split_work.checked_sub(before)?)?);
            for (index,mut rows) in partition.into_iter().enumerate() {
                for row in &mut rows.0 {
                    trace.resume_history(row,&steps)?;
                    let returned=trace.boundary(span,true);
                    trace.append(row,returned);
                }
                lanes[index].0.extend(rows.0);
            }
        }
    }
    Some(lanes)
}
