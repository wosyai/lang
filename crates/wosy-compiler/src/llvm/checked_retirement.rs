// Prepared checked-release owner lanes for LLVM. Ordinary checked arguments
// keep their current pointer representation; this sidecar is sent only for
// the exact formal slots required by the validated call-effect plan.
use super::*;
use wosy_syntax::ByteSpan;
use inkwell::values::IntValue;

#[derive(Clone, Copy, Debug)]
pub(super) struct PassedReleaseOwner<'ctx> {
    pub(super) backing: PointerValue<'ctx>,
    pub(super) live_slot: PointerValue<'ctx>,
}

pub(super) fn owner_sidecar_type(context: &Context) -> inkwell::types::StructType<'_> {
    let pointer = context.ptr_type(AddressSpace::default());
    context.struct_type(&[pointer.into(), pointer.into()], false)
}

pub(super) fn make_owner_sidecar<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    owner: PassedReleaseOwner<'ctx>,
) -> Result<inkwell::values::StructValue<'ctx>, String> {
    let descriptor = owner_sidecar_type(context).get_undef();
    let descriptor = builder.build_insert_value(descriptor, owner.backing, 0, "retire_backing")
        .map_err(builder_error)?.into_struct_value();
    Ok(builder.build_insert_value(descriptor, owner.live_slot, 1, "retire_live_slot")
        .map_err(builder_error)?.into_struct_value())
}

pub(super) fn open_owner_sidecar<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    argument: BasicValueEnum<'ctx>,
) -> Result<PassedReleaseOwner<'ctx>, String> {
    let BasicValueEnum::StructValue(descriptor) = argument else {
        return Err("checked-release callee requires its prepared owner argument".into());
    };
    if descriptor.get_type() != owner_sidecar_type(context) {
        return Err("checked-release callee changed the prepared owner ABI".into());
    }
    let backing = builder.build_extract_value(descriptor, 0, "owner_backing")
        .map_err(builder_error)?.into_pointer_value();
    let live_slot = builder.build_extract_value(descriptor, 1, "owner_live_slot")
        .map_err(builder_error)?.into_pointer_value();
    Ok(PassedReleaseOwner { backing, live_slot })
}

pub(super) fn retire_incoming_owner<'ctx>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, '_>,
    incoming: PassedReleaseOwner<'ctx>,
) -> Result<(), String> {
    // Liveness and onset are checked before emission. This is explicit
    // release, not a conditionally effective drop or a pointer-range test.
    declare_core_runtime(context, state.module);
    let release = state.module.get_function(CORE_FREE_SYMBOL)
        .ok_or("checked-release caller kept no standard deallocator declaration")?;
    state.builder.build_call(release, &[incoming.backing.into()], "")
        .map_err(builder_error)?;
    state.builder.build_store(incoming.live_slot, context.bool_type().const_zero())
        .map_err(builder_error)?;
    Ok(())
}


#[derive(Default)]
pub(super) struct RetirementEmitter<'ctx> {
    pub(super) release_sites: BTreeMap<(u32, u32), usize>,
    pub(super) outgoing: BTreeMap<(u32, u32), Vec<(usize, Vec<InvalidationCandidate>)>>,
    pub(super) incoming: BTreeMap<usize, PassedReleaseOwner<'ctx>>,
    pub(super) formal_slots: BTreeMap<(u32, u32), usize>,
    pub(super) local_slots: BTreeMap<(u32, u32), (PointerValue<'ctx>, PointerValue<'ctx>)>,
    address_seeds: BTreeMap<(u32, u32), ByteSpan>,
    rebound: BTreeSet<(u32, u32)>,
    selected_values: HashMap<IntValue<'ctx>, SelectedReleaseOwner<'ctx>>,
    selected_bindings: BTreeMap<(u32, u32), SelectedReleaseOwner<'ctx>>,
}

impl<'ctx> RetirementEmitter<'ctx> {
    pub(super) fn bind(
        context: &'ctx Context,
        builder: &Builder<'ctx>,
        function: &ScalarFunction,
        value: FunctionValue<'ctx>,
        cfg: &ScalarReferenceCfg,
    ) -> Result<Option<Box<Self>>, String> {
        let Some(plan) = &cfg.checked_retirement else { return Ok(None) };
        let key = |span: ByteSpan| (span.start, span.end);
        let mut frame = Box::new(Self::default());
        for (&event, &formal) in &plan.formal_sites {
            let site = cfg.points.get(event.0).ok_or("checked-release site has no prepared event")?;
            frame.release_sites.insert(key(site.source_span.range), formal);
        }
        for (&event, args) in &plan.outgoing {
            let site = cfg.points.get(event.0).ok_or("checked-release call has no prepared event")?;
            frame.outgoing.insert(key(site.source_span.range), args.clone());
        }
        let mut seeds = BTreeMap::new();
        for args in plan.outgoing.values() {
            for (_, candidates) in args {
                let bindings: BTreeSet<_> = candidates.iter().map(|candidate| &candidate.place.binding).collect();
                if bindings.len() < 2 { continue; }
                for candidate in candidates {
                    let loan = &candidate.loan;
                    if loan.parent.is_none() && cfg.allocations.contains(&candidate.place.binding) {
                        let value = candidate.place.binding.declaration_span;
                        let site = key(loan.creation_span);
                        seeds.entry(site).and_modify(|earlier: &mut Option<ByteSpan>| {
                            if *earlier != Some(value) { *earlier = None; }
                        }).or_insert(Some(value));
                    }
                }
            }
        }
        frame.address_seeds = seeds.into_iter().filter_map(|(span, owner)| owner.map(|owner| (span, owner))).collect();
        if !frame.address_seeds.is_empty() {
            for point in &cfg.points {
                if let CfgPointKind::Assign { target, .. } = &point.kind {
                    if target.projections.is_empty() {
                        frame.rebound.insert(key(target.binding.declaration_span));
                    }
                }
            }
        }
        let count = value.count_params() as usize;
        let base = count.checked_sub(plan.required_inputs.len()).ok_or("missing retirement formals")?;
        for (position, &formal) in plan.required_inputs.iter().enumerate() {
            let arg = value.get_nth_param((base + position) as u32).ok_or("missing retirement owner")?;
            let passed = open_owner_sidecar(context, builder, arg)?;
            frame.incoming.insert(formal, passed);
            let span = function.parameter_spans.get(formal).ok_or("missing retirement formal span")?;
            frame.formal_slots.insert(key(*span), formal);
        }
        Ok(Some(frame))
    }
}
#[derive(Clone)]
pub(super) struct SelectedReleaseOwner<'ctx> {
    // Compiler-side receipt, never encoded as runtime comparisons.
    pub(super) owners: BTreeSet<(u32, u32)>,
    pub(super) abi: StructValue<'ctx>,
}

pub(super) fn original_release_owner<'ctx>(
    context: &'ctx Context, state: &EmitState<'ctx, '_>, span: ByteSpan,
) -> Result<PassedReleaseOwner<'ctx>, String> {
    let frame = state.checked_retirement.as_ref().ok_or("missing prepared checked-release frame")?;
    let key = (span.start, span.end);
    if let Some(incoming) = frame.formal_slots.get(&key).and_then(|formal| frame.incoming.get(formal)) {
        return Ok(*incoming);
    }
    let (slot, live_slot) = frame.local_slots.get(&key).copied()
        .ok_or("prepared checked-release allocation has no lexical lifetime slot")?;
    let backing = state.builder.build_load(context.ptr_type(AddressSpace::default()), slot, "retire_original_backing")
        .map_err(builder_error)?.into_pointer_value();
    Ok(PassedReleaseOwner { backing, live_slot })
}

pub(super) fn join_selected_release<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, result: BasicValueEnum<'ctx>,
    then_value: BasicValueEnum<'ctx>, then_end: inkwell::basic_block::BasicBlock<'ctx>,
    else_value: BasicValueEnum<'ctx>, else_end: inkwell::basic_block::BasicBlock<'ctx>,
) -> Result<(), String> {
    let (BasicValueEnum::IntValue(result), BasicValueEnum::IntValue(then_value), BasicValueEnum::IntValue(else_value)) =
        (result, then_value, else_value) else { return Ok(()); };
    let Some(frame) = state.checked_retirement.as_deref_mut() else { return Ok(()); };
    let (Some(then_owner), Some(else_owner)) = (
        frame.selected_values.get(&then_value).cloned(), frame.selected_values.get(&else_value).cloned()
    ) else { return Ok(()); };
    let phi = state.builder.build_phi(owner_sidecar_type(context), "retire.selected_owner").map_err(builder_error)?;
    phi.add_incoming(&[(&then_owner.abi, then_end), (&else_owner.abi, else_end)]);
    frame.selected_values.insert(result, SelectedReleaseOwner {
        owners: then_owner.owners.union(&else_owner.owners).copied().collect(),
        abi: phi.as_basic_value().into_struct_value(),
    });
    Ok(())
}

pub(super) fn track_selected_release_expression<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>, expression: &ScalarExpression, value: &EmitValue<'ctx>,
) -> Result<(), String> {
    let EmitValue::Basic(BasicValueEnum::IntValue(value)) = value else { return Ok(()); };
    let Some(frame) = state.checked_retirement.as_ref().filter(|frame| !frame.address_seeds.is_empty())
        else { return Ok(()); };
    let selected = match expression {
        ScalarExpression::CheckedAddress { span, .. } => {
            let Some(declaration) = frame.address_seeds.get(&(span.start, span.end)).copied()
                else { return Ok(()); };
            let owner = original_release_owner(context, state, declaration)?;
            SelectedReleaseOwner {
                owners: BTreeSet::from([(declaration.start, declaration.end)]),
                abi: make_owner_sidecar(context, state.builder, owner)?,
            }
        }
        ScalarExpression::Name { .. } => {
            let Some(owner) = state.body_call_nodes.and_then(|nodes| nodes.lexical_expression_declaration(expression))
                .and_then(|declaration| frame.selected_bindings.get(&(declaration.start, declaration.end)))
                .cloned() else { return Ok(()); };
            owner
        }
        _ => return Ok(()),
    };
    state.checked_retirement.as_mut().unwrap().selected_values.insert(*value, selected);
    Ok(())
}

pub(super) fn remember_selected_release_binding<'ctx>(
    state: &mut EmitState<'ctx, '_>, binding: &crate::ScalarBinding, value: &EmitValue<'ctx>,
) {
    let Some(frame) = state.checked_retirement.as_deref_mut() else { return; };
    let [receiver] = binding.receivers.as_slice() else { return; };
    let key = (receiver.name_span.start, receiver.name_span.end);
    if frame.rebound.contains(&key) || !matches!(receiver.ty, ScalarType::CheckedReference { .. }) {
        return;
    }
    let EmitValue::Basic(BasicValueEnum::IntValue(value)) = value else { return; };
    if let Some(owner) = frame.selected_values.get(value).cloned() {
        frame.selected_bindings.insert(key, owner);
    }
}

pub(super) fn selected_owner_argument<'ctx>(
    state: &EmitState<'ctx, '_>, actual: &EmitValue<'ctx>, owners: &BTreeSet<(u32, u32)>,
) -> Option<StructValue<'ctx>> {
    let EmitValue::Basic(BasicValueEnum::IntValue(actual)) = actual else { return None; };
    let receipt = state.checked_retirement.as_ref()?.selected_values.get(actual)?;
    (&receipt.owners == owners).then_some(receipt.abi)
}
