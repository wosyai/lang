// Prepared checked-release owner lanes for LLVM. Ordinary checked arguments
// keep their current pointer representation; this sidecar is sent only for
// the exact formal slots required by the validated call-effect plan.
use super::*;
use wosy_syntax::ByteSpan;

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
