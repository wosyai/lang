//! Hidden transport for an owning reference result. The address travels in
//! the existing authored return type; allocation identity's release operation
//! travels with the authenticated result slot rather than in a global table.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct OwnerReceipt<'ctx> {
    pub(super) owned: inkwell::values::IntValue<'ctx>,
    pub(super) release: runtime_array::AllocatorRelease<'ctx>,
}

/// A call publishes one entry per result. A private scalar transport
/// can report that it owns no allocation without inventing a callback.
#[derive(Clone, Copy)]
pub(super) enum CallOwnerReceipt<'ctx> {
    PrivateScalar(inkwell::values::IntValue<'ctx>),
    Transferred(OwnerReceipt<'ctx>),
}

impl<'ctx> CallOwnerReceipt<'ctx> {
    pub(super) fn owned(self) -> inkwell::values::IntValue<'ctx> {
        match self { Self::PrivateScalar(owned) => owned, Self::Transferred(receipt) => receipt.owned }
    }

    pub(super) fn release(self) -> Option<runtime_array::AllocatorRelease<'ctx>> {
        match self { Self::PrivateScalar(_) => None, Self::Transferred(receipt) => Some(receipt.release) }
    }
}

fn receipt_type(context: &Context) -> StructType<'_> {
    let pointer = context.ptr_type(AddressSpace::default());
    context.struct_type(&[context.bool_type().into(), pointer.into(), pointer.into(), pointer.into()], false)
}

impl<'ctx> OwnerReceipt<'ctx> {
    pub(super) fn standard(context: &'ctx Context, owned: inkwell::values::IntValue<'ctx>) -> Self {
        let null = context.ptr_type(AddressSpace::default()).const_null();
        Self { owned, release: runtime_array::AllocatorRelease { code: null, environment: null, drop_view: null } }
    }

    pub(super) fn allocate_slot(
        context: &'ctx Context, state: &EmitState<'ctx, '_>, name: &str,
    ) -> Result<PointerValue<'ctx>, String> {
        let slot = entry_alloca(state, receipt_type(context).into(), name)?;
        state.builder.build_store(slot, receipt_type(context).const_zero()).map_err(builder_error)?;
        Ok(slot)
    }

    fn read_owned(
        context: &'ctx Context, builder: &Builder<'ctx>, slot: PointerValue<'ctx>,
    ) -> Result<inkwell::values::IntValue<'ctx>, String> {
        let field = builder.build_struct_gep(receipt_type(context), slot, 0, "returned_owned_slot")
            .map_err(builder_error)?;
        Ok(builder.build_load(context.bool_type(), field, "returned_is_owned")
            .map_err(builder_error)?.into_int_value())
    }

    /// Only called on the producer's actual owner branch. The inactive
    /// branch never reads these words and does not initialize them.
    fn read_live_release(
        context: &'ctx Context, builder: &Builder<'ctx>, slot: PointerValue<'ctx>,
    ) -> Result<runtime_array::AllocatorRelease<'ctx>, String> {
        let pointer = context.ptr_type(AddressSpace::default());
        let read = |i, label| {
            let field = builder.build_struct_gep(receipt_type(context), slot, i, "selected_release_field")
                .map_err(builder_error)?;
            Ok::<_, String>(builder.build_load(pointer, field, label).map_err(builder_error)?.into_pointer_value())
        };
        Ok(runtime_array::AllocatorRelease {
            code: read(1, "selected_free_code")?,
            environment: read(2, "selected_free_view")?,
            drop_view: read(3, "selected_drop_view")?,
        })
    }

    pub(super) fn write_release(
        context: &'ctx Context, builder: &Builder<'ctx>, slot: PointerValue<'ctx>,
        release: runtime_array::AllocatorRelease<'ctx>,
    ) -> Result<(), String> {
        let ty = receipt_type(context);
        for (position, value) in [release.code, release.environment, release.drop_view].into_iter().enumerate() {
            let field = builder.build_struct_gep(ty, slot, position as u32 + 1, "returned_release_slot")
                .map_err(builder_error)?;
            builder.build_store(field, value).map_err(builder_error)?;
        }
        Ok(())
    }

    pub(super) fn write_owned(
        context: &'ctx Context, builder: &Builder<'ctx>, slot: PointerValue<'ctx>,
        owned: inkwell::values::IntValue<'ctx>,
    ) -> Result<(), String> {
        let field = builder.build_struct_gep(receipt_type(context), slot, 0, "returned_owned_slot")
            .map_err(builder_error)?;
        builder.build_store(field, owned).map_err(builder_error)?;
        Ok(())
    }

    pub(super) fn read(
        context: &'ctx Context, builder: &Builder<'ctx>, slot: PointerValue<'ctx>,
    ) -> Result<Self, String> {
        let value = builder.build_load(receipt_type(context), slot, "returned_owner_receipt")
            .map_err(builder_error)?.into_struct_value();
        let field = |position, name| builder.build_extract_value(value, position, name).map_err(builder_error);
        Ok(Self {
            owned: field(0, "returned_is_owned")?.into_int_value(),
            release: runtime_array::AllocatorRelease {
                code: field(1, "returned_free_code")?.into_pointer_value(),
                environment: field(2, "returned_free_view")?.into_pointer_value(),
                drop_view: field(3, "returned_drop_view")?.into_pointer_value(),
            },
        })
    }
}


/// Physical allocation selected by the owner receipt. The WOSY result may
/// be an address inside it, in which case neither that address nor the
/// result's referent type describes what is actually retired.
pub(super) struct ReturnedBacking<'ctx, 'ty> {
    base: PointerValue<'ctx>,
    allocation_type: &'ty ScalarType,
    release: runtime_array::AllocatorRelease<'ctx>,
}

impl<'ctx, 'ty> ReturnedBacking<'ctx, 'ty> {
    pub(super) fn from_allocation(
        base: PointerValue<'ctx>,
        allocation_type: &'ty ScalarType,
        release: runtime_array::AllocatorRelease<'ctx>,
    ) -> Self {
        Self { base, allocation_type, release }
    }
}

pub(super) fn retire_returned_storage<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    backing: ReturnedBacking<'ctx, '_>,
) -> Result<(), String> {
    let ReturnedBacking { base, allocation_type, release } = backing;
    let function = state.builder.get_insert_block().and_then(|block| block.get_parent())
        .ok_or("returned allocation release outside a function")?;
    let standard_release = |state: &EmitState<'ctx, 'module>| -> Result<(), String> {
        declare_core_runtime(context, state.module);
        let routine = state.module.get_function(CORE_FREE_SYMBOL).ok_or("missing standard owner retirement")?;
        state.builder.build_call(routine, &[base.into()], "return_result_release").map_err(builder_error)?;
        Ok(())
    };
    // A statically standard receipt needs no allocator dispatch. This
    // inspects an LLVM constant, not the program's pointer at runtime.
    if release.drop_view == context.ptr_type(AddressSpace::default()).const_null() {
        return standard_release(state);
    }
    let selected = context.append_basic_block(function, "returned.storage.selected");
    let standard = context.append_basic_block(function, "returned.storage.standard");
    let resume = context.append_basic_block(function, "returned.storage.retired");
    let custom = state.builder.build_is_not_null(release.drop_view, "returned_owns_allocator")
        .map_err(builder_error)?;
    state.builder.build_conditional_branch(custom, selected, standard).map_err(builder_error)?;
    state.builder.position_at_end(selected);
    runtime_array::drop_inline_owners(context, state, base, allocation_type)?;
    runtime_array::call_captured_release(context, state, base, release)?;
    state.builder.build_unconditional_branch(resume).map_err(builder_error)?;
    state.builder.position_at_end(standard);
    standard_release(state)?;
    state.builder.build_unconditional_branch(resume).map_err(builder_error)?;
    state.builder.position_at_end(resume);
    Ok(())
}

/// An optional companion to the whole-object receipt. Only a result
/// whose prepared ownership plan transports a projected backing needs
/// this slot. Its two words are the materialized base and typed teardown.
pub(super) struct ProjectedBackingSlot<'ctx>(PointerValue<'ctx>, bool);

impl<'ctx> ProjectedBackingSlot<'ctx> {
    fn ty(context: &'ctx Context, carries_extent: bool) -> StructType<'ctx> {
        let pointer = context.ptr_type(AddressSpace::default()).into();
        if carries_extent {
            context.struct_type(&[pointer, pointer, context.i64_type().into()], false)
        } else {
            context.struct_type(&[pointer, pointer], false)
        }
    }

    /// The parameter was reserved from the same prepared output plan as
    /// the caller's slot; it must never be an authored checked argument.
    #[cfg(test)]
    fn from_output_parameter(pointer: PointerValue<'ctx>) -> Self { Self(pointer, false) }

    pub(super) fn pointer(&self) -> PointerValue<'ctx> { self.0 }

    /// Forward the materialized allocation and teardown without walking
    /// the input's checked address a second time.
    pub(super) fn forward_live(
        &self, context: &'ctx Context, builder: &Builder<'ctx>, destination: &Self,
    ) -> Result<(), String> {
        if self.1 != destination.1 { return Err("projected backing receipt extent shape mismatch".into()); }
        if self.0 != destination.0 {
            let raw = builder.build_load(Self::ty(context, self.1), self.0, "forwarded_original_backing")
                .map_err(builder_error)?;
            builder.build_store(destination.0, raw).map_err(builder_error)?;
        }
        Ok(())
    }

    pub(super) fn write_live_backing(
        &self, context: &'ctx Context, builder: &Builder<'ctx>,
        backing: PointerValue<'ctx>, routine: FunctionValue<'ctx>,
    ) -> Result<(), String> {
        self.write_backing_fields(context, builder, backing, routine, None)
    }

    pub(super) fn write_live_array(
        &self, context: &'ctx Context, builder: &Builder<'ctx>, backing: PointerValue<'ctx>,
        extent: inkwell::values::IntValue<'ctx>, routine: FunctionValue<'ctx>,
    ) -> Result<(), String> {
        self.write_backing_fields(context, builder, backing, routine, Some(extent))
    }

    fn retirement_type(&self, context: &'ctx Context) -> inkwell::types::FunctionType<'ctx> {
        let pointer = context.ptr_type(AddressSpace::default());
        if self.1 {
            context.void_type().fn_type(&[pointer.into(), context.i64_type().into(),
                pointer.into(), pointer.into(), pointer.into()], false)
        } else {
            context.void_type().fn_type(&[pointer.into(); 4], false)
        }
    }

    fn write_backing_fields(
        &self, context: &'ctx Context, builder: &Builder<'ctx>, backing: PointerValue<'ctx>,
        routine: FunctionValue<'ctx>, extent: Option<inkwell::values::IntValue<'ctx>>,
    ) -> Result<(), String> {
        if self.1 != extent.is_some() || routine.get_type() != self.retirement_type(context) {
            return Err("returned backing extent or teardown signature does not match its receipt".into());
        }
        let ty = Self::ty(context, self.1);
        let address = |index| builder.build_struct_gep(ty, self.0, index, "returned_backing_field")
            .map_err(builder_error);
        builder.build_store(address(0)?, backing).map_err(builder_error)?;
        builder.build_store(address(1)?, routine.as_global_value().as_pointer_value()).map_err(builder_error)?;
        if let Some(extent) = extent {
            builder.build_store(address(2)?, extent).map_err(builder_error)?;
        }
        Ok(())
    }

    /// Invoke only after the transported owner receipt is live; a branch
    /// that returns no owner has no backing to read and writes nothing here.
    pub(super) fn retire_live(
        &self, context: &'ctx Context, builder: &Builder<'ctx>,
        release: runtime_array::AllocatorRelease<'ctx>,
    ) -> Result<(), String> {
        let value = builder.build_load(Self::ty(context, self.1), self.0, "returned_original_allocation")
            .map_err(builder_error)?.into_struct_value();
        let base = builder.build_extract_value(value, 0, "returned_allocation_base")
            .map_err(builder_error)?.into_pointer_value();
        let routine = builder.build_extract_value(value, 1, "returned_backing_drop")
            .map_err(builder_error)?.into_pointer_value();
        let signature = self.retirement_type(context);
        if self.1 {
            let extent = builder.build_extract_value(value, 2, "returned_array_extent")
                .map_err(builder_error)?.into_int_value();
            builder.build_indirect_call(signature, routine,
                &[base.into(), extent.into(), release.code.into(), release.environment.into(), release.drop_view.into()], "")
                .map_err(builder_error)?;
        } else {
            builder.build_indirect_call(signature, routine,
                &[base.into(), release.code.into(), release.environment.into(), release.drop_view.into()], "")
                .map_err(builder_error)?;
        }
        Ok(())
    }
}

pub(super) enum BoundOwnerResultSlot<'ctx> {
    Whole(PointerValue<'ctx>),
    Projected { packed: PointerValue<'ctx>, owner: PointerValue<'ctx>, backing: ProjectedBackingSlot<'ctx> },
}

impl<'ctx> BoundOwnerResultSlot<'ctx> {
    pub(super) fn ownership_record(&self) -> PointerValue<'ctx> {
        match self { Self::Whole(record) | Self::Projected { owner: record, .. } => *record }
    }

    pub(super) fn whole(&self) -> Result<PointerValue<'ctx>, String> {
        match self {
            Self::Whole(record) => Ok(*record),
            Self::Projected { .. } => Err("projected owner requires the complete backing receipt".into()),
        }
    }

    pub(super) fn append_arguments(&self, arguments: &mut Vec<BasicMetadataValueEnum<'ctx>>) {
        let parameter = match self { Self::Whole(owner) => *owner, Self::Projected { packed, .. } => *packed };
        arguments.push(parameter.into());
    }

    fn packed_type(context: &'ctx Context, extent: bool) -> StructType<'ctx> {
        context.struct_type(&[receipt_type(context).into(), ProjectedBackingSlot::ty(context, extent).into()], false)
    }

    fn project_fields(
        context: &'ctx Context, builder: &Builder<'ctx>, packed: PointerValue<'ctx>, extent: bool,
    ) -> Result<Self, String> {
        let ty = Self::packed_type(context, extent);
        let owner = builder.build_struct_gep(ty, packed, 0, "projected_owner").map_err(builder_error)?;
        let backing = builder.build_struct_gep(ty, packed, 1, "projected_backing").map_err(builder_error)?;
        Ok(Self::Projected { packed, owner, backing: ProjectedBackingSlot(backing, extent) })
    }

    pub(super) fn append_parameter_types(
        context: &'ctx Context, shape: crate::scalar::OwnerResultSlot,
        parameters: &mut Vec<BasicMetadataTypeEnum<'ctx>>,
    ) {
        use crate::scalar::OwnerResultSlot as Shape;
        let pointer = context.ptr_type(AddressSpace::default());
        match shape {
            Shape::ExistingResult | Shape::SharedAlias { .. } => {}
            Shape::Whole | Shape::Projected | Shape::ProjectedArray => parameters.push(pointer.into()),
        }
    }

    /// Stage exactly the hidden shape declared by the producing instance.
    /// ExistingResult carries no ABI argument. A projected result
    /// adds one packed receipt pointer in output-lane order.
    pub(super) fn stage(
        context: &'ctx Context, state: &EmitState<'ctx, '_>,
        shape: crate::scalar::OwnerResultSlot, arguments: &mut Vec<BasicMetadataValueEnum<'ctx>>,
        whole_name: &str,
    ) -> Result<Option<Self>, String> {
        Self::stage_with_presence(context, state, shape, arguments, whole_name,
            crate::scalar::OwnerResultPresence::SelectedByReceipt, false)
    }

    fn stage_with_presence(
        context: &'ctx Context, state: &EmitState<'ctx, '_>,
        shape: crate::scalar::OwnerResultSlot, arguments: &mut Vec<BasicMetadataValueEnum<'ctx>>,
        whole_name: &str, presence: crate::scalar::OwnerResultPresence, clears_receipt_at_entry: bool,
    ) -> Result<Option<Self>, String> {
        use crate::scalar::OwnerResultSlot as Shape;
        if matches!(shape, Shape::ExistingResult | Shape::SharedAlias { .. }) { return Ok(None); }
        let slot = if matches!(shape, Shape::Projected | Shape::ProjectedArray) {
            let extent = shape == Shape::ProjectedArray;
            let packed = entry_alloca(state, Self::packed_type(context, extent).into(), "returned_original_backing")?;
            // The views must dominate every permitted receipt use just
            // like their one backing slot. Only writes, not addresses,
            // belong to the invocation's control path.
            let alloca = packed.as_instruction().ok_or("projected receipt is not an entry allocation")?;
            let view_builder = context.create_builder();
            if let Some(next) = alloca.get_next_instruction() {
                view_builder.position_before(&next);
            } else {
                view_builder.position_at_end(alloca.get_parent().ok_or("projected receipt lost its entry block")?);
            }
            let slot = Self::project_fields(context, &view_builder, packed, extent)?;
            if clears_receipt_at_entry || presence == crate::scalar::OwnerResultPresence::SelectedByReceipt {
                let builder = if clears_receipt_at_entry { &view_builder } else { state.builder };
                OwnerReceipt::write_owned(context, builder, slot.ownership_record(), context.bool_type().const_zero())?;
            }
            slot
        } else {
            Self::Whole(OwnerReceipt::allocate_slot(context, state, whole_name)?)
        };
        slot.append_arguments(arguments);
        Ok(Some(slot))
    }

    /// Move a projected output into an empty prepared owner slot. Do not
    /// load a nonexistent original backing; clear only the old ownership
    /// bit, leaving the checked value's representation untouched.
    #[cfg(test)]
    pub(super) fn transfer_projected_to_empty(
        self, destination: &Self, context: &'ctx Context, builder: &Builder<'ctx>,
    ) -> Result<(), String> {
        self.transfer_projected_to_empty_with_presence(destination, context, builder,
            crate::scalar::OwnerResultPresence::SelectedByReceipt).map(|_| ())
    }

    fn transfer_projected_to_empty_with_presence(
        self, destination: &Self, context: &'ctx Context, builder: &Builder<'ctx>,
        presence: crate::scalar::OwnerResultPresence,
    ) -> Result<inkwell::values::IntValue<'ctx>, String> {
        let (Self::Projected { owner: old, backing, .. }, Self::Projected { owner: new, backing: next, .. }) =
            (self, destination) else { return Err("projected transfer requires matching result shapes".into()); };
        let live_before_move = || match presence {
            crate::scalar::OwnerResultPresence::OnEveryNormalReturn => Ok(context.bool_type().const_int(1, false)),
            crate::scalar::OwnerResultPresence::SelectedByReceipt => OwnerReceipt::read_owned(context, builder, old),
        };
        if backing.1 != next.1 { return Err("projected owner layouts have different backing extent shapes".into()); }
        if old == *new {
            if backing.pointer() != next.pointer() {
                return Err("the owner parameter and backing parameter must move as one receipt".into());
            }
            return live_before_move();
        }
        if backing.pointer() == next.pointer() {
            return Err("different owners cannot share one live backing slot".into());
        }
        let move_storage = || {
            let release = OwnerReceipt::read_live_release(context, builder, old)?;
            backing.forward_live(context, builder, next)?;
            OwnerReceipt::write_release(context, builder, *new, release)?;
            OwnerReceipt::write_owned(context, builder, *new, context.bool_type().const_int(1, false))?;
            OwnerReceipt::write_owned(context, builder, old, context.bool_type().const_zero())
        };
        if presence == crate::scalar::OwnerResultPresence::OnEveryNormalReturn {
            move_storage()?;
            return live_before_move();
        }
        let owns_backing = live_before_move()?;
        let function = builder.get_insert_block().and_then(|block| block.get_parent())
            .ok_or("projected owner transfer outside a function")?;
        let live = context.append_basic_block(function, "projected_transfer.live");
        let done = context.append_basic_block(function, "projected_transfer.done");
        builder.build_conditional_branch(owns_backing, live, done).map_err(builder_error)?;
        builder.position_at_end(live);
        move_storage()?;
        builder.build_unconditional_branch(done).map_err(builder_error)?;
        builder.position_at_end(done);
        Ok(owns_backing)
    }

    fn retire_at_proven_authored_event(
        &self, context: &'ctx Context, builder: &Builder<'ctx>, remains_owned_on_other_paths: bool,
    ) -> Result<(), String> {
        let Self::Projected { owner, backing, .. } = self else {
            return Err("authored release requires the exact hidden owner receipt".into());
        };
        let release = OwnerReceipt::read_live_release(context, builder, *owner)?;
        backing.retire_live(context, builder, release)?;
        if remains_owned_on_other_paths {
            OwnerReceipt::write_owned(context, builder, *owner, context.bool_type().const_zero())?;
        }
        Ok(())
    }

    /// Consume a discarded projected output using the publication's
    /// ownership bit. Only the live path reads the backing companion;
    /// the checked address is neither inspected nor kept for retirement.
    pub(super) fn retire_unused_projected(
        self, context: &'ctx Context, builder: &Builder<'ctx>,
        presence: crate::scalar::OwnerResultPresence,
    ) -> Result<(), String> {
        let Self::Projected { owner, backing, .. } = self else {
            return Err("projected retirement requires the selected backing slot".into());
        };
        if presence == crate::scalar::OwnerResultPresence::OnEveryNormalReturn {
            let release = OwnerReceipt::read_live_release(context, builder, owner)?;
            return backing.retire_live(context, builder, release);
        }
        let owns_backing = OwnerReceipt::read_owned(context, builder, owner)?;
        let function = builder.get_insert_block().and_then(|block| block.get_parent())
            .ok_or("discarded projected result outside a function")?;
        let retire = context.append_basic_block(function, "projected_discard.live");
        let done = context.append_basic_block(function, "projected_discard.done");
        builder.build_conditional_branch(owns_backing, retire, done).map_err(builder_error)?;
        builder.position_at_end(retire);
        let release = OwnerReceipt::read_live_release(context, builder, owner)?;
        backing.retire_live(context, builder, release)?;
        builder.build_unconditional_branch(done).map_err(builder_error)?;
        builder.position_at_end(done);
        Ok(())
    }

    /// Bind the same shape on the producing body. An absent or mismatched
    /// hidden parameter is not a permission to use the public address.
    pub(super) fn receive(
        context: &'ctx Context, builder: &Builder<'ctx>,
        function: FunctionValue<'ctx>, index: &mut u32, shape: crate::scalar::OwnerResultSlot,
    ) -> Result<Option<Self>, String> {
        use crate::scalar::OwnerResultSlot as Shape;
        if matches!(shape, Shape::ExistingResult | Shape::SharedAlias { .. }) { return Ok(None); }
        let pointer = take_owner_parameter(function, index)?;
        if matches!(shape, Shape::Projected | Shape::ProjectedArray) {
            Ok(Some(Self::project_fields(context, builder, pointer, shape == Shape::ProjectedArray)?))
        } else { Ok(Some(Self::Whole(pointer))) }
    }
}

fn take_owner_parameter<'ctx>(
    function: FunctionValue<'ctx>, index: &mut u32,
) -> Result<PointerValue<'ctx>, String> {
    let param = function.get_nth_param(*index).ok_or("missing prepared ownership ABI parameter")?;
    let BasicValueEnum::PointerValue(pointer) = param
        else { return Err("prepared ownership ABI parameter is not a pointer".into()); };
    *index += 1;
    Ok(pointer)
}

pub(super) fn bind_whole_owner_outputs<'ctx>(
    function: FunctionValue<'ctx>, first_parameter: usize, outputs: impl IntoIterator<Item = usize>,
    slots: &mut BTreeMap<usize, BoundOwnerResultSlot<'ctx>>,
) -> Result<(), String> {
    let mut index = u32::try_from(first_parameter).map_err(|_| "owner parameters exceeded the LLVM index range")?;
    ordered_transport_slots(outputs.into_iter().map(|lane| (lane, crate::scalar::OwnerResultSlot::Whole)),
        slots, |_, _| take_owner_parameter(function, &mut index).map(BoundOwnerResultSlot::Whole).map(Some))
}

pub(super) fn bind_owner_outputs<'ctx>(
    context: &'ctx Context, builder: &Builder<'ctx>,
    function: FunctionValue<'ctx>, first_parameter: usize,
    outputs: impl IntoIterator<Item = (usize, crate::scalar::OwnerResultSlot)>,
    slots: &mut BTreeMap<usize, BoundOwnerResultSlot<'ctx>>,
) -> Result<(), String> {
    let mut index = u32::try_from(first_parameter).map_err(|_| "owner parameters exceeded the LLVM index range")?;
    ordered_transport_slots(outputs, slots, |_, shape| BoundOwnerResultSlot::receive(context, builder, function, &mut index, shape))
}

/// Both ends consume the same ordered rows. A shared result chooses an
/// already-bound backing but supplies no parameter or extra owner.
pub(super) fn ordered_transport_slots<'ctx>(
    outputs: impl IntoIterator<Item = (usize, crate::scalar::OwnerResultSlot)>,
    slots: &mut BTreeMap<usize, BoundOwnerResultSlot<'ctx>>,
    mut transport: impl FnMut(usize, crate::scalar::OwnerResultSlot) -> Result<Option<BoundOwnerResultSlot<'ctx>>, String>,
) -> Result<(), String> {
    use crate::scalar::OwnerResultSlot as Shape;
    let mut previous = None;
    for (output, shape) in outputs {
        if previous.is_some_and(|prev| prev >= output) {
            return Err("return ownership ABI must use each output once in lane order".into());
        }
        previous = Some(output);
        match shape {
            Shape::SharedAlias { owner_output } => {
                if owner_output >= output || !slots.contains_key(&owner_output) {
                    return Err("shared reference has no original backing slot in this result".into());
                }
            }
            Shape::ExistingResult => {}
            Shape::Whole | Shape::Projected | Shape::ProjectedArray => {
                let slot = transport(output, shape)?.ok_or("owned result has no physical transport")?;
                if slots.insert(output, slot).is_some() {
                    return Err("return ownership ABI contains a second result binding".into());
                }
            }
        }
    }
    Ok(())
}

pub(super) fn retire_projected_call_at<'ctx>(
    context: &'ctx Context, builder: &Builder<'ctx>,
    slots: &mut BTreeMap<usize, BoundOwnerResultSlot<'ctx>>,
    prepared: &crate::PreparedScalarProject, scope: &crate::SemanticExecutionAddress,
    instance: Option<&crate::SemanticInstanceId>, executed: crate::SemanticFlowPoint,
    edge: crate::SemanticFlowEdge, authorization: &crate::scalar::ProjectedDiscardEdge<'_>,
) -> Result<(), String> {
    let (lane, presence) = authorization.bind(prepared, scope, instance, executed, edge)
        .ok_or("projected call retirement does not belong to this execution edge")?;
    let slot = slots.remove(&lane).ok_or("projected call's original backing was not staged")?;
    slot.retire_unused_projected(context, builder, presence)
}

pub(super) struct InstalledProjectedCall<'ctx> {
    pub(super) owner_lane: usize,
    pub(super) presence: crate::scalar::OwnerResultPresence,
    pub(super) slot: BoundOwnerResultSlot<'ctx>,
}

impl<'ctx> InstalledProjectedCall<'ctx> {
    pub(super) fn retire_at_normal_scope_exit(
        self, context: &'ctx Context, builder: &Builder<'ctx>,
        prepared: &crate::PreparedScalarProject, scope: &crate::SemanticExecutionAddress,
        instance: Option<&crate::SemanticInstanceId>, executed: crate::SemanticFlowPoint,
        leave: crate::SemanticFlowPoint,
        receivers: &crate::scalar::ProjectedRetainedReceivers<'_>,
    ) -> Result<(), String> {
        let presence = receivers.normal_scope_retirement(prepared, scope, instance, executed, leave, self.owner_lane)
            .ok_or("parked receipt cannot retire on this scope edge")?;
        // This edge's status can differ from birth. The scope plan
        // authenticates the same private slot, including any earlier
        // authored discharge on a different runtime path.
        self.slot.retire_unused_projected(context, builder, presence)
    }
}

pub(super) fn move_projected_call_into_binding<'ctx>(
    published: &mut BTreeMap<usize, BoundOwnerResultSlot<'ctx>>,
    prepared: &crate::PreparedScalarProject, scope: &crate::SemanticExecutionAddress,
    instance: Option<&crate::SemanticInstanceId>, executed: crate::SemanticFlowPoint,
    installed: crate::SemanticFlowPoint, receiver_count: usize,
    receivers: &crate::scalar::ProjectedRetainedReceivers<'_>,
) -> Result<InstalledProjectedCall<'ctx>, String> {
    let mut group = None;
    let mut lanes = BTreeSet::new();
    for receiver in 0..receiver_count {
        let Some((lane, owner, presence)) = receivers.bind_receiver(
            prepared, scope, instance, executed, installed, receiver,
        ) else { continue; };
        if !lanes.insert(lane) || group.replace((owner, presence)).is_some_and(|old| old != (owner, presence)) {
            return Err("inconsistent physical owner in the receiving group".into());
        }
    }
    let (owner_lane, presence) = group.ok_or("binding does not receive this projected owner")?;
    if lanes.len() != receivers.installed_receiver_count() {
        return Err("partial receiving group needs per-edge ownership transport".into());
    }
    let slot = published.remove(&owner_lane).ok_or("receiving group has no original backing receipt")?;
    if !matches!(slot, BoundOwnerResultSlot::Projected { .. }) {
        return Err("receiving group has no projected backing".into());
    }
    // This exact installation transfers the compiler's sole private
    // handle. The caller frame already owns the physical receipt slot;
    // moving a public binder must not copy that slot or retest presence.
    Ok(InstalledProjectedCall { owner_lane, presence, slot })
}

pub(super) fn relay_projected_call_at_return<'ctx>(
    context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
    incoming: &mut BTreeMap<usize, BoundOwnerResultSlot<'ctx>>,
    prepared: &crate::PreparedScalarProject, scope: &crate::SemanticExecutionAddress,
    instance: Option<&crate::SemanticInstanceId>, executed: crate::SemanticFlowPoint,
    nodes: &CallableBodyCallNodes<'_>, block: &ScalarBlock, relay: &crate::scalar::ProjectedRelaySite<'_>,
) -> Result<(), String> {
    let leave = nodes.semantic_scope_exit(block).ok_or("relay has no prepared return edge")?;
    let (from, to, presence) = relay.bind(prepared, scope, instance, executed, leave)
        .ok_or("relay does not belong to this execution and return")?;
    let source = incoming.remove(&from).ok_or("relay has no selected source backing receipt")?;
    let target = state.return_owner_slots.get(&to).ok_or("relay has no prepared return backing slot")?;
    let live = source.transfer_projected_to_empty_with_presence(target, context, state.builder, presence)?;
    state.return_owner_flags.insert(to, live);
    Ok(())
}

/// The original type is known inside the producing branch, not at the
/// consumer of a checked reference. Encode its retirement as callable LLVM
/// code without storing heap metadata, recomputing the base from the result,
/// or evaluating the allocator binding a second time.
pub(super) fn projected_backing_retirement<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    allocation_type: &ScalarType,
    has_custom_allocator: bool,
) -> Result<FunctionValue<'ctx>, String> {
    let parent = state.builder.get_insert_block().ok_or("projected retirement outside a function")?;
    let mut symbol = format!("__wosy_internal_returned_backing_drop_{}_", u8::from(has_custom_allocator));
    for byte in format!("{allocation_type:?}").bytes() {
        use std::fmt::Write;
        write!(&mut symbol, "{byte:02x}").expect("write in retirement name");
    }
    if let Some(existing) = state.module.get_function(&symbol) { return Ok(existing); }
    let pointer = context.ptr_type(AddressSpace::default());
    let fn_type = context.void_type().fn_type(&[pointer.into(); 4], false);
    let routine = state.module.add_function(&symbol, fn_type, Some(Linkage::Private));
    state.builder.position_at_end(context.append_basic_block(routine, "entry"));
    let emit = (|| {
        let param = |index| routine.get_nth_param(index).map(BasicValueEnum::into_pointer_value)
            .ok_or("projected retirement missing backing parameter");
        let base = param(0)?;
        runtime_array::drop_inline_owners(context, state, base, allocation_type)?;
        if has_custom_allocator {
            let release = runtime_array::AllocatorRelease { code: param(1)?, environment: param(2)?, drop_view: param(3)? };
            runtime_array::call_captured_release(context, state, base, release)?;
        } else {
            declare_core_runtime(context, state.module);
            let free = state.module.get_function(CORE_FREE_SYMBOL).ok_or("missing standard owner retirement")?;
            state.builder.build_call(free, &[base.into()], "").map_err(builder_error)?;
        }
        state.builder.build_return(None).map_err(builder_error)?;
        Ok(routine)
    })();
    state.builder.position_at_end(parent);
    emit
}

/// Installed descriptor in the genuine field slot. Never capture a
/// construction temporary, a name lookup made after reassignment,
/// or an address reconstructed from the returned element.
pub(super) struct InstalledFieldElement<'ctx, 'p> {
    container: PointerValue<'ctx>,
    descriptor: PointerValue<'ctx>,
    element: ScalarType,
    path: Vec<crate::scalar::ScalarStructFieldId>,
    authorization: crate::scalar::ProjectedFieldElementSite<'p>,
}

impl<'ctx, 'p> InstalledFieldElement<'ctx, 'p> {
    pub(super) fn capture(
        context: &'ctx Context, state: &EmitState<'ctx, '_>, nodes: &CallableBodyCallNodes<'_>,
        binding: &crate::ScalarBinding, receiver: usize, container: PointerValue<'ctx>,
        prepared: &crate::PreparedScalarProject, scope: &crate::SemanticExecutionAddress,
        instance: Option<&crate::SemanticInstanceId>, authorization: crate::scalar::ProjectedFieldElementSite<'p>,
    ) -> Result<Self, String> {
        let installation = nodes.semantic_binding_install(binding).ok_or("field owner has no prepared installation")?;
        let fields = authorization.installed_fields(prepared, scope, instance, installation, receiver)
            .ok_or("field descriptor does not belong to this prepared receiver")?;
        let mut current = &binding.receivers.get(receiver).ok_or("missing genuine installed receiver")?.ty;
        let mut descriptor = container;
        let mut path = Vec::new();
        for (owner, name) in fields {
            let ScalarType::Struct(id) = current else { return Err("descriptor path is not an ordinary inline field".into()); };
            let record = memory::structure(state.structs, id.clone())?;
            if record.name != owner.name || crate::SemanticModuleId::from(&id.source) != owner.module {
                return Err("field receipt selected a different nominal owner".into());
            }
            let mut matching = record.fields.iter().filter(|field| field.name == name);
            let selected = matching.next().ok_or("missing exact field descriptor")?;
            if matching.next().is_some() || selected.packed_bits.is_some() {
                return Err("field descriptor must be an exact independent slot".into());
            }
            descriptor = memory::resolved_field_pointer(context, state, descriptor, &selected.id)?;
            path.push(selected.id.clone());
            current = &selected.ty;
        }
        let ScalarType::RuntimeArray { element, .. } = current
            else { return Err("selected field has no runtime-array descriptor".into()); };
        Ok(Self { container, descriptor, element: (**element).clone(), path, authorization })
    }

    pub(super) fn take_on(
        self, context: &'ctx Context, builder: &Builder<'ctx>, edge: crate::SemanticFlowEdge,
    ) -> Result<(StructValue<'ctx>, ScalarType), String> {
        if !self.authorization.publishes_on(edge) {
            return Err("prepared field descriptor must move on its publication edge".into());
        }
        let receipt = runtime_array::take_installed_descriptor(context, builder, self.descriptor)?;
        Ok((receipt, self.element))
    }
}

/// Reuse the ordinary array element teardown; the transported backing
/// already supplies the original data, exact extent when needed, and
/// the selected individual allocator receipt.
fn projected_field_array_retirement<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>, backing: &ProjectedBackingSlot<'ctx>,
    element: &ScalarType,
) -> Result<FunctionValue<'ctx>, String> {
    let has_elements_to_retire = runtime_array::has_inline_owner(state, element)?;
    if has_elements_to_retire != backing.1 {
        return Err("projected array extent does not match the element teardown obligations".into());
    }
    let previous = state.builder.get_insert_block().ok_or("field owner teardown outside a function")?;
    let mut symbol = "__wosy_internal_projected_field_array_drop".to_owned();
    if has_elements_to_retire {
        use std::fmt::Write;
        symbol.push('_');
        for byte in format!("{element:?}").bytes() {
            write!(&mut symbol, "{byte:02x}").expect("write in field teardown name");
        }
    }
    if let Some(body) = state.module.get_function(&symbol) { return Ok(body); }
    let body = state.module.add_function(&symbol, backing.retirement_type(context), Some(Linkage::Private));
    state.builder.position_at_end(context.append_basic_block(body, "entry"));
    let result = (|| {
        let parameter = |index| body.get_nth_param(index).ok_or("missing projected array teardown parameter");
        let base = parameter(0)?.into_pointer_value();
        let callback = if has_elements_to_retire {
            let length = parameter(1)?.into_int_value();
            runtime_array::drop_live_elements(context, state, base, |_| Ok(length), element)?;
            2
        } else { 1 };
        let release = runtime_array::AllocatorRelease {
            code: parameter(callback)?.into_pointer_value(),
            environment: parameter(callback + 1)?.into_pointer_value(),
            drop_view: parameter(callback + 2)?.into_pointer_value(),
        };
        runtime_array::call_proven_individual_release(context, state.builder, base, release)?;
        state.builder.build_return(None).map_err(builder_error)?;
        Ok(body)
    })();
    state.builder.position_at_end(previous);
    result
}

pub(super) fn publish_projected_field_array<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>,
    installed: InstalledFieldElement<'ctx, '_>, edge: crate::SemanticFlowEdge, output: usize,
) -> Result<(), String> {
    if output != installed.authorization.output() {
        return Err("field publication bound to a different output".into());
    }
    let Some(BoundOwnerResultSlot::Projected { owner, backing, .. }) = state.return_owner_slots.get(&output)
        else { return Err("field backing has no complete owner result slot".into()); };
    let (owner, backing) = (*owner, ProjectedBackingSlot(backing.0, backing.1));
    let routine = projected_field_array_retirement(context, state, &backing, &installed.element)?;
    let (descriptor, _) = installed.take_on(context, state.builder, edge)?;
    let base = runtime_array::data(state.builder, descriptor.into())?;
    let release = runtime_array::read_descriptor_release(state.builder, descriptor)?;
    if backing.1 {
        let extent = runtime_array::extent(state.builder, descriptor.into())?;
        backing.write_live_array(context, state.builder, base, extent, routine)?;
    } else {
        backing.write_live_backing(context, state.builder, base, routine)?;
    }
    OwnerReceipt::write_release(context, state.builder, owner, release)?;
    state.return_owner_flags.insert(output, context.bool_type().const_int(1, false));
    Ok(())
}

pub(super) struct BoundProjectedMaterialization<'ctx> {
    output: usize,
    allocated: ownership::MaterializedNamedBinding<'ctx>,
    allocation_type: ScalarType,
    captured_allocator: bool,
    presence: crate::scalar::OwnerResultPresence,
}

impl<'ctx> BoundProjectedMaterialization<'ctx> {
    pub(super) fn capture(
        nodes: &CallableBodyCallNodes<'_>, binding: &crate::ScalarBinding,
        prepared: &crate::PreparedScalarProject, scope: &crate::SemanticExecutionAddress,
        instance: Option<&crate::SemanticInstanceId>, receiver: usize,
        selected: crate::scalar::ProjectedOwnerSite<'_>, actual: ownership::MaterializedNamedBinding<'ctx>,
    ) -> Result<Self, String> {
        let installed = nodes.semantic_binding_install(binding)
            .ok_or("emitter materialization has no prepared installation site")?;
        if !selected.matches(prepared, scope, instance, installed, receiver) {
            return Err("emitter materialization is not the selected original allocation".into());
        }
        let slot = binding.receivers.get(receiver).ok_or("missing selected owner receiver")?;
        if actual.captured_allocator != selected.captured_allocator {
            return Err("materialized owner and typed return disagree on the allocator".into());
        }
        Ok(Self {
            output: selected.output, allocated: actual, allocation_type: slot.ty.clone(),
            captured_allocator: selected.captured_allocator, presence: selected.presence,
        })
    }
}

/// Experimental route for one already-selected authored body. The same
/// lane row declares and binds the result parameters. None of these rows
/// come from source text, names or the legacy return scanner.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub(super) enum ProjectedCallerDefinition {
    Callable(usize, usize),
    Specialized(usize, usize),
    Overload(usize, usize, usize),
    Lexical(usize, usize, Option<usize>),
    Startup(usize),
    StartupLexical(usize),
}

pub(super) enum ProjectedCallUse<'p> {
    Discard(crate::scalar::ProjectedDiscardEdge<'p>),
    Retain(crate::scalar::ProjectedRetainedReceivers<'p>),
    Relay(crate::scalar::ProjectedRelaySite<'p>),
}

impl ProjectedCallUse<'_> {
    fn owner_lane(&self) -> usize {
        match self { Self::Discard(row) => row.owner_lane(), Self::Retain(row) => row.owner_lane(),
            Self::Relay(row) => row.owner_lane() }
    }

    fn initial_presence(&self) -> crate::scalar::OwnerResultPresence {
        match self {
            Self::Discard(row) => row.initial_presence(),
            Self::Retain(row) => row.initial_presence(),
            Self::Relay(row) => row.initial_presence(),
        }
    }

    fn caller_instance(&self) -> Option<&crate::SemanticInstanceId> {
        match self { Self::Discard(row) => row.caller_instance(), Self::Retain(row) => row.caller_instance(),
            Self::Relay(row) => row.caller_instance() }
    }

    fn caller(&self) -> &crate::SemanticExecutionAddress {
        match self { Self::Discard(row) => row.caller(), Self::Retain(row) => row.caller(), Self::Relay(row) => row.caller() }
    }

    fn scope_retirement(
        &self, prepared: &crate::PreparedScalarProject, producer: &crate::SemanticExecutionAddress,
        instance: Option<&crate::SemanticInstanceId>,
    ) -> Option<crate::SemanticFlowPoint> {
        match self {
            Self::Discard(_) => None,
            Self::Retain(row) => row.exact_binding(prepared, producer, self.caller_instance(), instance).map(|(_, _, leave)| leave),
            Self::Relay(row) => row.exact_return(prepared, producer, self.caller_instance(), instance).map(|(_, leave)| leave),
        }
    }

    fn ordinary_event(
        &self, prepared: &crate::PreparedScalarProject, producer: &crate::SemanticExecutionAddress,
        instance: Option<&crate::SemanticInstanceId>,
    ) -> Option<(crate::SemanticFlowPoint, crate::SemanticFlowPoint)> {
        match self {
            Self::Discard(row) => row.exact_binding(prepared, producer, self.caller_instance(), instance).map(|(executed, edge)| (executed, edge.from)),
            Self::Retain(row) => row.exact_binding(prepared, producer, self.caller_instance(), instance)
                .map(|(executed, install, _)| (executed, install))
                .or_else(|| row.explicit_binding(prepared, producer, self.caller_instance(), instance)
                    .map(|(executed, install, _)| (executed, install))),
            Self::Relay(row) => row.exact_return(prepared, producer, self.caller_instance(), instance),
        }
    }
}

pub(super) struct ProjectedProducerDefinition<'p> {
    pub(super) prepared: &'p crate::PreparedScalarProject,
    pub(super) definition: crate::scalar::PreparedProducerPosition,
    pub(super) scope: &'p crate::SemanticExecutionAddress,
    pub(super) instance: Option<&'p crate::SemanticInstanceId>,
    pub(super) lanes: Vec<(usize, crate::scalar::OwnerResultSlot)>,
    pub(super) sites: Vec<crate::scalar::ProjectedOwnerSite<'p>>,
    pub(super) field_sites: Vec<crate::scalar::ProjectedFieldElementSite<'p>>,
    pub(super) ordinary_callers: Vec<(ProjectedCallerDefinition, ProjectedCallUse<'p>)>,
}

impl<'p> ProjectedProducerDefinition<'p> {
    pub(super) fn from_prepared_row(
        prepared: &'p crate::PreparedScalarProject, row: crate::scalar::PreparedTransportProducer<'p>,
    ) -> Self {
        use crate::scalar::{PreparedTransportCaller as Caller, PreparedTransportUse as Use};
        let ordinary_callers = row.calls.into_iter().map(|(caller, use_site)| {
            let caller = match caller {
                Caller::Ordinary(module, item) => ProjectedCallerDefinition::Callable(module, item),
                Caller::Specialized(module, item) => ProjectedCallerDefinition::Specialized(module, item),
                Caller::Overload(module, item, arm) => ProjectedCallerDefinition::Overload(module, item, arm),
                Caller::Lexical(module, item, arm) => ProjectedCallerDefinition::Lexical(module, item, arm),
                Caller::Startup(module) => ProjectedCallerDefinition::Startup(module),
            Caller::StartupLexical(module) => ProjectedCallerDefinition::StartupLexical(module),
            };
            let use_site = match use_site {
                Use::Discard(row) => ProjectedCallUse::Discard(row),
                Use::Retain(row) => ProjectedCallUse::Retain(row),
                Use::Relay(row) => ProjectedCallUse::Relay(row),
            };
            (caller, use_site)
        }).collect();
        Self { prepared, definition: row.definition, scope: row.scope, instance: row.instance,
            lanes: row.layout.lanes, sites: row.layout.projected_sites,
            field_sites: row.layout.projected_fields, ordinary_callers }
    }

    pub(super) fn validate(&self, project: &ScalarProject) -> Result<(), String> {
        use crate::scalar::OwnerResultSlot as Shape;
        use crate::{SemanticExecutionAddress as Scope, SemanticLexicalRoot as Root};
        use crate::scalar::PreparedProducerPosition as Positions;
        let exact = match (self.definition, self.scope) {
            (Positions::Callable(module, item), Scope::Callable(template)) =>
                self.valid_nominal_position(module, item, template),
            (Positions::Callable(module, item), Scope::Closure { root: Root::Callable(template), path })
                if !path.is_empty() => self.valid_nominal_position(module, item, template),
            (Positions::StartupLexical(module), Scope::Closure { root: Root::ModuleInitialization(actual), path })
                if !path.is_empty() && self.instance.is_none() =>
                    project.modules.get(module).is_some_and(|source|
                        crate::SemanticModuleId::from(&source.source) == *actual),
            _ => false,
        };
        if !std::ptr::eq(self.prepared.project(), project) || !exact {
            return Err("projected producer does not belong to this exact Prepare definition".into());
        }
        let lanes: BTreeSet<_> = self.lanes.iter().filter_map(|&(lane, shape)|
            matches!(shape, Shape::Projected | Shape::ProjectedArray).then_some(lane)).collect();
        if lanes.is_empty() || self.sites.len() + self.field_sites.len() != lanes.len()
            || (!self.is_named() && !self.field_sites.is_empty())
            || self.sites.iter().map(|site| site.output).chain(self.field_sites.iter().map(|site| site.output()))
                .collect::<BTreeSet<_>>() != lanes
        {
            return Err("each projected parameter must have one backing producer".into());
        }
        let mut placements = HashMap::<_, (crate::SemanticFlowPoint, BTreeSet<usize>)>::new();
        let mut discards = HashSet::new();
        let mut scope_retirements = HashSet::new();
        for &(caller, ref authorization) in &self.ordinary_callers {
            use crate::SemanticExecutionAddress as Scope;
            let (executed, retirement) = authorization.ordinary_event(self.prepared, self.scope, self.instance)
                .ok_or("projected call lacks an exact execution and retirement edge")?;
            // Point ordinals restart in every lexical body. Use its full
            // Prepare scope and concrete instance for endpoint uniqueness.
            let key = (authorization.caller(), authorization.caller_instance());
            let scope_conflict = !matches!(authorization, ProjectedCallUse::Relay(_))
                && authorization.scope_retirement(self.prepared, self.scope, self.instance)
                    .is_some_and(|endpoint| !scope_retirements.insert((key, endpoint)));
            let layout = placements.entry((key, executed)).or_insert_with(|| (retirement, BTreeSet::new()));
            let discard_conflict = matches!(authorization, ProjectedCallUse::Discard(_))
                && !discards.insert((key, retirement));
            if scope_conflict || discard_conflict || layout.0 != retirement
                || !layout.1.insert(authorization.owner_lane())
            {
                return Err("projected calls need distinct endpoints or an explicit joint cleanup order".into());
            }
            let scope = match caller {
                ProjectedCallerDefinition::Callable(module, item) if authorization.caller_instance().is_none() =>
                    self.prepared.bind_emission_template(module, item, None).filter(|row| row.generic_arity == 0).map(Scope::Callable),
                ProjectedCallerDefinition::Specialized(module, item) if authorization.caller_instance().is_some()
                    && !matches!(authorization, ProjectedCallUse::Relay(_)) =>
                    self.prepared.bind_emission_template(module, item, None)
                        .filter(|row| authorization.caller_instance().is_some_and(|instance| instance.template == *row))
                        .map(Scope::Callable),
                ProjectedCallerDefinition::Overload(module, item, arm)
                    if !matches!(authorization, ProjectedCallUse::Relay(_)) =>
                    self.prepared.bind_emission_template(module, item, Some(arm))
                        .filter(|row| match authorization.caller_instance() {
                            None => row.generic_arity == 0,
                            Some(instance) => instance.template == *row,
                        }).map(Scope::Callable),
                ProjectedCallerDefinition::Callable(..) | ProjectedCallerDefinition::Specialized(..) | ProjectedCallerDefinition::Overload(..) =>
                    return Err("projected caller requires an exact supported prepared template instance".into()),
                ProjectedCallerDefinition::Lexical(module, item, arm)
                    if (self.is_named() || self.exact_lexical_parent(authorization.caller(), authorization.caller_instance()))
                        && !matches!(authorization, ProjectedCallUse::Relay(_)) => {
                    let parent = self.prepared.bind_emission_template(module, item, arm)
                        .filter(|row| match authorization.caller_instance() {
                            None => row.generic_arity == 0,
                            Some(instance) => row.instance(instance.type_arguments.clone()).as_ref() == Some(instance),
                        });
                    match (parent, authorization.caller()) {
                        (Some(expected), Scope::Closure { root: crate::SemanticLexicalRoot::Callable(actual), path })
                            if expected == *actual && !path.is_empty() => Some(authorization.caller().clone()),
                        _ => None,
                    }
                }
                ProjectedCallerDefinition::Lexical(..) =>
                    return Err("projected lexical caller has no exact supported entry".into()),
                ProjectedCallerDefinition::StartupLexical(module)
                    if (self.is_named() || self.exact_lexical_parent(authorization.caller(), authorization.caller_instance()))
                    && authorization.caller_instance().is_none()
                    && !matches!(authorization, ProjectedCallUse::Relay(_)) => {
                    let expected = self.prepared.project().modules.get(module)
                        .map(|row| crate::SemanticModuleId::from(&row.source));
                    match authorization.caller() {
                        Scope::Closure { root: crate::SemanticLexicalRoot::ModuleInitialization(actual), path }
                            if !path.is_empty() && expected.as_ref() == Some(actual) => Some(authorization.caller().clone()),
                        _ => None,
                    }
                }
                ProjectedCallerDefinition::StartupLexical(_) =>
                    return Err("startup lexical caller has no exact supported emitted body".into()),
                ProjectedCallerDefinition::Startup(module) if authorization.caller_instance().is_none()
                    && (matches!(authorization, ProjectedCallUse::Discard(_))
                        || matches!(authorization, ProjectedCallUse::Retain(row)
                            if row.startup_block_retirement(self.prepared, self.scope, self.instance))) => {
                    self.prepared.project().modules.get(module).map(|row| Scope::ModuleInitialization((&row.source).into()))
                }
                ProjectedCallerDefinition::Startup(_) =>
                    return Err("retained startup backing requires module shutdown ownership".into()),
            };
            let permitted_descriptor = self.is_named()
                || self.exact_lexical_parent(authorization.caller(), authorization.caller_instance());
            if scope.as_ref() != Some(authorization.caller()) || !permitted_descriptor
                || (authorization.caller() == self.scope && authorization.caller_instance() == self.instance)
            {
                return Err("projected call must belong to the exact prepared caller".into());
            }
        }
        if !placements.is_empty() && (self.lanes.iter().any(|(_, shape)| *shape == Shape::Whole)
            || placements.values().any(|(_, selected)| selected != &lanes))
        {
            return Err("each call must discharge all owners in the exact producer ABI".into());
        }
        Ok(())
    }

    fn exact_lexical_parent(
        &self, caller: &crate::SemanticExecutionAddress, caller_instance: Option<&crate::SemanticInstanceId>,
    ) -> bool {
        use crate::{SemanticExecutionAddress as Address, SemanticLexicalRoot as Root};
        if self.instance != caller_instance { return false; }
        let Address::Closure { root, path } = self.scope else { return false; };
        let Some((_, enclosing)) = path.split_last() else { return false; };
        match (caller, root) {
            (Address::Callable(actual), Root::Callable(expected)) => enclosing.is_empty() && actual == expected,
            (Address::ModuleInitialization(actual), Root::ModuleInitialization(expected)) =>
                enclosing.is_empty() && actual == expected,
            (Address::Closure { root: actual, path }, expected) => actual == expected && path == enclosing,
            _ => false,
        }
    }

    fn valid_nominal_position(
        &self, module: usize, item: usize, template: &crate::SemanticTemplateId,
    ) -> bool {
        self.prepared.emission_definition_slot(template)
            .is_some_and(|(actual_module, actual_item, _)|
                (actual_module, actual_item) == (module, item))
            && match self.instance {
                Some(instance) if template.generic_arity != 0 =>
                    template.instance(instance.type_arguments.clone()).as_ref() == Some(instance),
                None => template.generic_arity == 0,
                _ => false,
            }
    }

    fn overload_arm(&self) -> Option<usize> {
        let template = match self.scope {
            crate::SemanticExecutionAddress::Callable(template)
            | crate::SemanticExecutionAddress::Closure {
                root: crate::SemanticLexicalRoot::Callable(template), ..
            } => template,
            _ => return None,
        };
        self.prepared.emission_definition_slot(template)?.2
    }

    pub(super) fn is_named(&self) -> bool {
        matches!(self.scope, crate::SemanticExecutionAddress::Callable(_))
    }

    pub(super) fn startup_cases(&'p self) -> HashMap<wosy_syntax::SourceIdentity, Vec<ProjectedCallerCase<'p>>> {
        let mut result = HashMap::<_, Vec<_>>::new();
        for &(address, ref use_site) in &self.ordinary_callers {
            if let ProjectedCallerDefinition::Startup(module) = address {
                result.entry(self.prepared.project().modules[module].source.clone())
                    .or_default().push(ProjectedCallerCase { definition: self, use_site, specialized_symbol: None });
            }
        }
        result
    }

    pub(super) fn bind_body<'ctx>(
        &self, nodes: &CallableBodyCallNodes<'_>, body: &ScalarBlock,
    ) -> Result<ProjectedProducer<'ctx, 'p>, String> {
        bind_projected_producer_body(self.prepared, self.scope, self.instance, &self.sites, &self.field_sites, nodes, body)
    }
}

pub(super) fn bind_projected_lexical_body<'ctx, 'p>(
    prepared: &'p crate::PreparedScalarProject,
    parent: &crate::SemanticExecutionAddress,
    parent_nodes: &CallableBodyCallNodes<'_>,
    occurrence: crate::scalar::control::AuthoredLexicalOccurrence<'_>,
    nodes: &CallableBodyCallNodes<'_>,
    scope: &'p crate::SemanticExecutionAddress,
    instance: Option<&'p crate::SemanticInstanceId>,
    sites: &[crate::scalar::ProjectedOwnerSite<'p>],
) -> Result<ProjectedProducer<'ctx, 'p>, String> {
    use crate::SemanticExecutionAddress as Address;
    use crate::SemanticLexicalRoot as Root;
    let site = parent_nodes.semantic_closure_site(occurrence)
        .ok_or("projected lexical producer has no exact prepared construction")?;
    let Address::Closure { root, path } = scope
        else { return Err("projected lexical producer expected a closure address".into()); };
    let Some((last, enclosing)) = path.split_last()
        else { return Err("projected lexical producer lacks a closure path".into()); };
    let same_enclosing = match (parent, root) {
        (Address::Callable(expected), Root::Callable(actual)) => enclosing.is_empty() && expected == actual,
        (Address::ModuleInitialization(expected), Root::ModuleInitialization(actual)) =>
            enclosing.is_empty() && expected == actual,
        (Address::Closure { root: expected, path }, _) => expected == root && enclosing == path,
        _ => false,
    };
    if *last != site || !same_enclosing {
        return Err("projected lexical producer has a different prepared closure path".into());
    }
    bind_projected_producer_body(prepared, scope, instance, sites, &[], nodes, occurrence.body())
}

fn bind_projected_producer_body<'ctx, 'p>(
    prepared: &'p crate::PreparedScalarProject, scope: &'p crate::SemanticExecutionAddress,
    instance: Option<&'p crate::SemanticInstanceId>, sites: &[crate::scalar::ProjectedOwnerSite<'p>],
    fields: &[crate::scalar::ProjectedFieldElementSite<'p>], nodes: &CallableBodyCallNodes<'_>, body: &ScalarBlock,
) -> Result<ProjectedProducer<'ctx, 'p>, String> {
    let root = nodes.block_ordinal(body).ok_or("missing original projected body anchor")?;
    for site in sites {
        let Some((crate::SemanticFlowPoint::Install { block, .. }, 0)) =
            site.producer_install(prepared, scope, instance)
            else { return Err("projected producer needs an exact materialization".into()); };
        if block != root {
            return Err("nested original storage requires an edge-specific scope handoff".into());
        }
    }
    for field in fields {
        let Some((crate::SemanticFlowPoint::Install { block, .. }, _)) = field.installation(prepared, scope, instance)
            else { return Err("projected field producer needs an exact installation".into()); };
        if block != root {
            return Err("nested projected field storage must preserve the exact moved holder".into());
        }
    }
    ProjectedProducer::new(prepared, scope, instance, sites.iter().copied(), fields.iter().copied())
}

/// Exact prepared origins in one emitted partition. Independent
/// producers are not given one common ABI or ordered by emitted name.
#[derive(Default)]
struct ReservedTransport<'p> {
    plain: Option<&'p ProjectedProducerDefinition<'p>>,
    generic: BTreeMap<&'p crate::SemanticInstanceId, &'p ProjectedProducerDefinition<'p>>,
}

#[derive(Default)]
struct ReservedCallers<'p> {
    plain: Vec<ProjectedCallerCase<'p>>,
    generic: BTreeMap<&'p crate::SemanticInstanceId, Vec<ProjectedCallerCase<'p>>>,
}

pub(super) struct ProjectedPartition<'p> {
    named: HashMap<(usize, usize), &'p ProjectedProducerDefinition<'p>>,
    reserved: HashMap<(usize, usize, Option<usize>), ReservedTransport<'p>>,
    specialized: HashMap<String, &'p ProjectedProducerDefinition<'p>>,
    declared: HashMap<(&'p crate::SemanticExecutionAddress, Option<&'p crate::SemanticInstanceId>), std::sync::Arc<str>>,
    lexical: HashMap<(usize, usize, Option<usize>, Option<crate::SemanticInstanceId>),
        Vec<&'p ProjectedProducerDefinition<'p>>>,
    lexical_callers: HashMap<(usize, usize, Option<usize>), ReservedCallers<'p>>,
    specialized_lexical_callers: HashMap<String, Vec<ProjectedCallerCase<'p>>>,
    callers: HashMap<(usize, usize), Vec<ProjectedCallerCase<'p>>>,
    reserved_callers: HashMap<(usize, usize, Option<usize>), ReservedCallers<'p>>,
    specialized_callers: HashMap<String, Vec<ProjectedCallerCase<'p>>>,
    pub(super) startup: HashMap<wosy_syntax::SourceIdentity, Vec<ProjectedCallerCase<'p>>>,
    startup_lexical: HashMap<usize, Vec<ProjectedCallerCase<'p>>>,
    startup_providers: HashMap<usize, Vec<&'p ProjectedProducerDefinition<'p>>>,
}

impl<'p> ProjectedPartition<'p> {
    pub(super) fn new(
        project: &ScalarProject, definitions: &[&'p ProjectedProducerDefinition<'p>],
    ) -> Result<Self, String> {
        let mut rows = Self { named: HashMap::new(), reserved: HashMap::new(), specialized: HashMap::new(),
            declared: HashMap::new(), lexical: HashMap::new(), lexical_callers: HashMap::new(), specialized_lexical_callers: HashMap::new(),
            callers: HashMap::new(), reserved_callers: HashMap::new(),
            specialized_callers: HashMap::new(), startup: HashMap::new(),
            startup_lexical: HashMap::new(), startup_providers: HashMap::new() };
        let mut scopes = HashSet::new();
        for &definition in definitions {
            definition.validate(project)?;
            if !scopes.insert((definition.scope, definition.instance)) {
                return Err("multiple projected producers target the same prepared execution scope".into());
            }
            use crate::scalar::PreparedProducerPosition as Positions;
            let arm = definition.overload_arm();
            match definition.definition {
                Positions::Callable(module, item) if !definition.is_named() => {
                    rows.lexical.entry((module, item, arm, definition.instance.cloned()))
                        .or_default().push(definition);
                }
                Positions::Callable(module, item) if arm.is_some() || definition.instance.is_some() => {
                    let entries = rows.reserved.entry((module, item, arm)).or_default();
                    if let Some(instance) = definition.instance {
                        entries.generic.insert(instance, definition);
                    } else { entries.plain = Some(definition); }
                }
                Positions::Callable(module, item) => {
                    rows.named.insert((module, item), definition);
                }
                Positions::StartupLexical(module) => {
                    rows.startup_providers.entry(module).or_default().push(definition);
                }
            }
            for &(caller, ref use_site) in &definition.ordinary_callers {
                let case = ProjectedCallerCase { definition, use_site, specialized_symbol: None };
                match caller {
                    ProjectedCallerDefinition::Callable(module, item) =>
                        rows.callers.entry((module, item)).or_default().push(case),
                    ProjectedCallerDefinition::Specialized(module, item) => {
                        let instance = use_site.caller_instance().ok_or("missing exact specialized caller")?;
                        rows.reserved_callers.entry((module, item, None)).or_default().generic
                            .entry(instance).or_default().push(case);
                    }
                    ProjectedCallerDefinition::Overload(module, item, arm) => {
                        let row = rows.reserved_callers.entry((module, item, Some(arm))).or_default();
                        if let Some(instance) = use_site.caller_instance() {
                            row.generic.entry(instance).or_default().push(case);
                        } else { row.plain.push(case); }
                    }
                    ProjectedCallerDefinition::Lexical(module, item, arm) => {
                        let selected = rows.lexical_callers.entry((module, item, arm)).or_default();
                        if let Some(instance) = use_site.caller_instance() {
                            selected.generic.entry(instance).or_default().push(case);
                        } else { selected.plain.push(case); }
                    }
                    ProjectedCallerDefinition::StartupLexical(module) => rows.startup_lexical.entry(module).or_default().push(case),
                    ProjectedCallerDefinition::Startup(_) => {}
                }
            }
            for (source, cases) in definition.startup_cases() {
                rows.startup.entry(source).or_default().extend(cases);
            }
        }
        for (&body, cases) in &rows.callers {
            if rows.named.contains_key(&body) && compose_relay_layout(cases)?.is_some() {
                return Err("local and forwarded results need a joint destination ABI".into());
            }
        }
        Ok(rows)
    }

    pub(super) fn named(&self, site: (usize, usize)) -> Option<&'p ProjectedProducerDefinition<'p>> {
        self.named.get(&site).copied()
    }

    pub(super) fn reserve_specialization(
        &mut self, site: (usize, usize), arm: Option<usize>,
        substitutions: &BTreeMap<String, ScalarType>, emitted: &str,
    ) -> Result<Option<&'p ProjectedProducerDefinition<'p>>, String> {

        let key = (site.0, site.1, arm);
        let variants = self.reserved.get(&key);
        let callers = self.reserved_callers.get_mut(&key);
        let lexical_callers = self.lexical_callers.get_mut(&key);
        let prepared = variants.and_then(|entries| entries.plain.or_else(|| entries.generic.values().next().copied()))
            .map(|plan| plan.prepared)
            .or_else(|| {
                [callers.as_deref(), lexical_callers.as_deref()].into_iter().flatten().find_map(|rows|
                    rows.plain.first().or_else(|| rows.generic.values().find_map(|cases| cases.first()))
                        .map(|case| case.definition.prepared))
            });
        let Some(prepared) = prepared else { return Ok(None); };
        let template = prepared.bind_emission_template(site.0, site.1, arm)
            .ok_or("emitted reservation has no exact Prepare body")?;
        let active = if template.generic_arity == 0 {
            if !substitutions.is_empty() { return Err("non-generic body received a substitution".into()); }
            None
        } else {
            Some(prepared.bind_emission_instance(site.0, site.1, arm, substitutions)
                .ok_or("emitted substitutions do not bind to the exact Prepare template")?)
        };
        for (callers, by_symbol) in [
            (callers, &mut self.specialized_callers),
            (lexical_callers, &mut self.specialized_lexical_callers),
        ] {
            let Some(callers) = callers else { continue };
            let cases = match active.as_ref() {
                Some(active) => callers.generic.remove(active),
                None if !callers.plain.is_empty() => Some(std::mem::take(&mut callers.plain)),
                None => None,
            };
            if let Some(cases) = cases {
                if by_symbol.insert(emitted.to_owned(), cases).is_some() {
                    return Err("duplicate emitted entry for one exact caller".into());
                }
            }
        }
        let Some(variants) = variants else { return Ok(None); };
        let selected = match active.as_ref() {
            Some(id) => variants.generic.get_key_value(id).map(|(&id, &plan)| (Some(id), plan)),
            None => variants.plain.map(|plan| (None, plan)),
        };
        let Some((instance, plan)) = selected else { return Ok(None); };
        if self.specialized.insert(emitted.to_owned(), plan).is_some()
            || self.declared.insert((plan.scope, instance), emitted.into()).is_some()
        {
            return Err("duplicate emitted definition for one Ownership reservation".into());
        }
        Ok(Some(plan))
    }

    pub(super) fn finish_specialization_reservations(&mut self) -> Result<(), String> {
        if self.reserved.values().map(|row| usize::from(row.plain.is_some()) + row.generic.len()).sum::<usize>() != self.declared.len() {
            return Err("required projected reservation has no authorized emitted definition".into());
        }
        if self.reserved_callers.values().any(|row| !row.plain.is_empty() || !row.generic.is_empty()) {
            return Err("projected call belongs to a specialization not emitted by Prepare".into());
        }
        if self.lexical_callers.iter().any(|(&(_, _, arm), row)| !row.generic.is_empty()
            || arm.is_some() && !row.plain.is_empty()) {
            return Err("projected lexical caller's specialization was not emitted".into());
        }
        for case in self.callers.values_mut()
            .chain(self.lexical_callers.values_mut().map(|row| &mut row.plain))
            .chain(self.specialized_lexical_callers.values_mut())
            .chain(self.startup.values_mut()).chain(self.specialized_callers.values_mut()).flatten() {
            let key = (case.definition.scope, case.definition.instance);
            if let Some(symbol) = self.declared.get(&key) {
                case.specialized_symbol = Some(symbol.clone());
            }
        }
        Ok(())
    }

    pub(super) fn specialized(&self, emitted: &str) -> Option<&'p ProjectedProducerDefinition<'p>> {
        self.specialized.get(emitted).copied()
    }

    pub(super) fn specialized_callers(&self, emitted: &str) -> &[ProjectedCallerCase<'p>] {
        self.specialized_callers.get(emitted).map(Vec::as_slice).unwrap_or_default()
    }

    pub(super) fn callers(&self, site: (usize, usize)) -> &[ProjectedCallerCase<'p>] {
        self.callers.get(&site).map(Vec::as_slice).unwrap_or_default()
    }

    pub(super) fn lexical_caller_bodies(
        &self, parent: (usize, usize, Option<usize>), specialized: Option<&str>,
        nodes: Option<&CallableBodyCallNodes<'_>>, lexical: Option<&super::closure_cells::PreparedLexicalEmission<'_, '_>>,
    ) -> Result<HashMap<*const ScalarBlock, Vec<ProjectedCallerCase<'p>>>, String> {
        let cases = match specialized {
            Some(symbol) => self.specialized_lexical_callers.get(symbol),
            None => self.lexical_callers.get(&parent).map(|row| &row.plain),
        };
        let Some(cases) = cases.filter(|rows| !rows.is_empty()) else { return Ok(HashMap::new()); };
        let nodes = nodes.ok_or("prepared lexical caller has no bound parent")?;
        self.bind_lexical_caller_paths(nodes.lexical_constructions(), |child| nodes.semantic_closure_site(child),
            lexical.ok_or("prepared lexical caller has no reserved entry")?, cases)
    }

    pub(super) fn requires_startup_lexical(&self, module: Option<usize>) -> bool {
        module.map_or(!self.startup_lexical.is_empty() || !self.startup_providers.is_empty(),
            |module| self.startup_lexical.contains_key(&module) || self.startup_providers.contains_key(&module))
    }

    pub(super) fn startup_lexical_providers(&self, module: usize) -> Result<PreparedLexicalProviderPaths<'p>, String> {
        PreparedLexicalProviderPaths::new(self.startup_providers.get(&module).into_iter().flatten().copied())
    }

    pub(super) fn startup_lexical_caller_bodies(
        &self, module: usize, nodes: &InitializerCallNodes<'_>,
        lexical: &super::closure_cells::PreparedLexicalEmission<'_, '_>,
    ) -> Result<HashMap<*const ScalarBlock, Vec<ProjectedCallerCase<'p>>>, String> {
        let Some(cases) = self.startup_lexical.get(&module) else { return Ok(HashMap::new()); };
        self.bind_lexical_caller_paths(nodes.lexical_constructions(), |child| nodes.semantic_closure_site(child), lexical, cases)
    }

    fn bind_lexical_caller_paths<'src>(
        &self, roots: &[crate::scalar::control::AuthoredLexicalOccurrence<'src>],
        root_site: impl Fn(crate::scalar::control::AuthoredLexicalOccurrence<'src>) -> Option<crate::SemanticClosureSite>,
        lexical: &super::closure_cells::PreparedLexicalEmission<'_, '_>, cases: &[ProjectedCallerCase<'p>],
    ) -> Result<HashMap<*const ScalarBlock, Vec<ProjectedCallerCase<'p>>>, String> {
        let mut result = HashMap::<_, Vec<_>>::new();
        let mut children = HashMap::with_capacity(lexical.bodies.len());
        for body in &lexical.bodies {
            if children.insert(std::ptr::from_ref(body.occurrence.body()), &body.nodes).is_some() {
                return Err("multiple emitted lexical callers share one authored body".into());
            }
        }
        let mut requested = HashMap::<_, Vec<_>>::new();
        for case in cases {
            let crate::SemanticExecutionAddress::Closure { path, .. } = case.use_site.caller() else {
                return Err("prepared lexical caller lost its invocation scope".into());
            };
            requested.entry(path.as_slice()).or_default().push(case.clone());
        }
        fn visit<'p, 'src>(
            roots: &[crate::scalar::control::AuthoredLexicalOccurrence<'src>],
            site_for: impl Fn(crate::scalar::control::AuthoredLexicalOccurrence<'src>) -> Option<crate::SemanticClosureSite>,
            children: &HashMap<*const ScalarBlock, &CallableBodyCallNodes<'_>>,
            path: &mut Vec<crate::SemanticClosureSite>,
            requested: &mut HashMap<&[crate::SemanticClosureSite], Vec<ProjectedCallerCase<'p>>>,
            result: &mut HashMap<*const ScalarBlock, Vec<ProjectedCallerCase<'p>>>,
        ) -> Result<(), String> {
            for &child in roots {
                let Some(site) = site_for(child) else { continue; };
                path.push(site);
                let body = std::ptr::from_ref(child.body());
                if let Some(cases) = requested.remove(path.as_slice()) {
                    if result.insert(body, cases).is_some() {
                        return Err("two prepared lexical paths name one emitted caller".into());
                    }
                }
                if !requested.is_empty() {
                    let nodes = children.get(&body).ok_or("prepared lexical parent has no reserved body")?;
                    // Erase the closure type at the recursive boundary.
                    visit_bodies(nodes, children, path, requested, result)?;
                }
                path.pop();
            }
            Ok(())
        }
        fn visit_bodies<'p>(
            nodes: &CallableBodyCallNodes<'_>, children: &HashMap<*const ScalarBlock, &CallableBodyCallNodes<'_>>,
            path: &mut Vec<crate::SemanticClosureSite>,
            requested: &mut HashMap<&[crate::SemanticClosureSite], Vec<ProjectedCallerCase<'p>>>,
            result: &mut HashMap<*const ScalarBlock, Vec<ProjectedCallerCase<'p>>>,
        ) -> Result<(), String> {
            visit(nodes.lexical_constructions(), |child| nodes.semantic_closure_site(child), children, path, requested, result)
        }
        visit(roots, root_site, &children, &mut Vec::new(), &mut requested, &mut result)?;
        if !requested.is_empty() {
            return Err("missing exact emitted lexical caller construction path".into());
        }
        Ok(result)
    }

    pub(super) fn has_callable_lexical_providers(&self) -> bool { !self.lexical.is_empty() }

    pub(super) fn take_lexical_providers(
        &mut self, slot: (usize, usize, Option<usize>), instance: Option<&crate::SemanticInstanceId>,
    ) -> Result<PreparedLexicalProviderPaths<'p>, String> {
        PreparedLexicalProviderPaths::new(
            self.lexical.remove(&(slot.0, slot.1, slot.2, instance.cloned()))
                .into_iter().flatten())
    }

    pub(super) fn finish_lexical_providers(&self) -> Result<(), String> {
        if self.lexical.is_empty() { Ok(()) }
        else { Err("projected lexical provider belongs to a parent not emitted by Prepare".into()) }
    }
}

/// Outstanding descriptor-provider paths are bound by the same checked
/// closure reservation pass that actually emits their entry signatures.
#[derive(Default)]
pub(super) struct PreparedLexicalProviderPaths<'p> {
    by_path: HashMap<&'p [crate::SemanticClosureSite], &'p ProjectedProducerDefinition<'p>>,
}

impl<'p> PreparedLexicalProviderPaths<'p> {
    fn new(plans: impl Iterator<Item = &'p ProjectedProducerDefinition<'p>>) -> Result<Self, String> {
        let mut paths = HashMap::new();
        for plan in plans {
            let crate::SemanticExecutionAddress::Closure { path, .. } = plan.scope else {
                return Err("projected lexical provider requires an exact Prepare closure".into());
            };
            if path.is_empty() || paths.insert(path.as_slice(), plan).is_some() {
                return Err("duplicate or empty projected provider path".into());
            }
        }
        Ok(Self { by_path: paths })
    }

    pub(super) fn is_empty(&self) -> bool { self.by_path.is_empty() }

    pub(super) fn at(&self, path: &[crate::SemanticClosureSite]) -> Option<&'p ProjectedProducerDefinition<'p>> {
        self.by_path.get(path).copied()
    }

    pub(super) fn verify<'ctx>(&self, emitted: Option<&super::closure_cells::PreparedLexicalEmission<'ctx, 'p>>) -> Result<(), String> {
        let mut seen = HashSet::new();
        for child in emitted.into_iter().flat_map(|rows| &rows.bodies) {
            if let Some(plan) = child.projected_producer {
                if !seen.insert(std::ptr::from_ref(plan)) {
                    return Err("one prepared lexical producer reserved two LLVM bodies".into());
                }
            }
        }
        if self.by_path.values().all(|&plan| seen.contains(&std::ptr::from_ref(plan))) {
            Ok(())
        } else {
            Err("projected lexical producer has no exact emitted body".into())
        }
    }
}

enum ProjectedCallEndpoint { Named(String), Descriptor }

pub(super) struct ProjectedCaller<'ctx, 'p> {
    pub(super) executed: crate::SemanticFlowPoint,
    endpoint: ProjectedCallEndpoint,
    pub(super) lanes: &'p [(usize, crate::scalar::OwnerResultSlot)],
    pub(super) staged: BTreeMap<usize, BoundOwnerResultSlot<'ctx>>,
    prepared: &'p crate::PreparedScalarProject,
    producer: &'p crate::SemanticExecutionAddress,
    producer_instance: Option<&'p crate::SemanticInstanceId>,
    authorization: &'p ProjectedCallUse<'p>,
    discard_alongside_retained: Option<&'p crate::scalar::ProjectedDiscardEdge<'p>>,
    forwarded_groups: Vec<&'p crate::scalar::ProjectedRelaySite<'p>>,
    relay_bound: bool,
    authored_releases_emitted: HashSet<crate::SemanticFlowPoint>,
    install: crate::SemanticFlowPoint,
    parked: Option<InstalledProjectedCall<'ctx>>,
}

#[derive(Clone)]
pub(super) struct ProjectedCallerCase<'p> {
    definition: &'p ProjectedProducerDefinition<'p>,
    use_site: &'p ProjectedCallUse<'p>,
    specialized_symbol: Option<std::sync::Arc<str>>,
}

impl<'p> ProjectedCallerCase<'p> {
    pub(super) fn relay_lanes(&self) -> Option<Vec<(usize, crate::scalar::OwnerResultSlot)>> {
        let ProjectedCallUse::Relay(relay) = self.use_site else { return None; };
        Some(relay.output_layout())
    }

    pub(super) fn bind_caller<'ctx>(self) -> Result<ProjectedCaller<'ctx, 'p>, String> {
        let definition = self.definition;
        let authorization = self.use_site;
        let crate::SemanticExecutionAddress::Callable(template) = definition.scope else {
            return ProjectedCaller::bind_descriptor_call(
                definition.prepared, definition.scope, definition.instance, &definition.lanes, authorization);
        };
        let (executed, install) = authorization.ordinary_event(definition.prepared, definition.scope, definition.instance)
            .ok_or("projected caller lacks its exact receiver installation")?;
        let crate::scalar::PreparedProducerPosition::Callable(module, _) = definition.definition
            else { return Err("nominal projected producer requires a callable definition".into()); };
        let source = &definition.prepared.project().modules[module].source;
        let symbol = if definition.instance.is_some() || definition.overload_arm().is_some() {
            self.specialized_symbol.ok_or("missing prepared specialized producer symbol")?.to_string()
        } else { crate::llvm::project_function_name(source, &template.function.name) };
        Ok(ProjectedCaller { executed, install, prepared: definition.prepared, producer: definition.scope,
            producer_instance: definition.instance, authorization, endpoint: ProjectedCallEndpoint::Named(symbol),
            lanes: &definition.lanes, staged: BTreeMap::new(), parked: None, discard_alongside_retained: None, forwarded_groups: Vec::new(), relay_bound: false, authored_releases_emitted: HashSet::new() })
    }
}

/// Private receipts can forward together without evaluating authored
/// callbacks between groups. Combine only groups of the same execution
/// and exact return edge; any conflicting destination is still open.
pub(super) fn compose_relay_layout(
    cases: &[ProjectedCallerCase<'_>],
) -> Result<Option<Vec<(usize, crate::scalar::OwnerResultSlot)>>, String> {
    let mut boundary = None;
    let mut outputs = BTreeMap::new();
    for case in cases {
        let Some(lanes) = case.relay_lanes() else { continue; };
        let producer = case.definition;
        let (execution, exit) = case.use_site.ordinary_event(producer.prepared, producer.scope, producer.instance)
            .ok_or("no prepared return for the forwarded backing")?;
        let anchor = (producer.scope, producer.instance, execution, exit, case.use_site.caller_instance());
        if boundary.replace(anchor).is_some_and(|previous| previous != anchor) {
            return Err("forwarded groups must name the same prepared execution and return edge".into());
        }
        for (position, shape) in lanes {
            if outputs.insert(position, shape).is_some() {
                return Err("forwarded ownership groups overlap at an output".into());
            }
        }
    }
    Ok(boundary.map(|_| outputs.into_iter().collect()))
}

pub(super) struct ProjectedBodyRoutes<'ctx, 'p> {
    calls: HashMap<crate::SemanticFlowPoint, ProjectedCaller<'ctx, 'p>>,
    installs: HashMap<crate::SemanticFlowPoint, crate::SemanticFlowPoint>,
    scope_exits: HashMap<crate::SemanticFlowPoint, crate::SemanticFlowPoint>,
    authored_releases: HashMap<crate::SemanticFlowPoint, crate::SemanticFlowPoint>,
    relay: Option<crate::SemanticFlowPoint>,
}

impl<'ctx, 'p> ProjectedBodyRoutes<'ctx, 'p> {
    pub(super) fn empty() -> Self {
        Self { calls: HashMap::new(), installs: HashMap::new(), scope_exits: HashMap::new(), authored_releases: HashMap::new(), relay: None }
    }

    pub(super) fn bind(cases: impl IntoIterator<Item = ProjectedCallerCase<'p>>) -> Result<Self, String> {
        let mut routes = Self::empty();
        for case in cases {
            let caller = case.bind_caller()?;
            let site = caller.executed;
            if let Some(existing) = routes.calls.get_mut(&site) {
                existing.combine_install(caller)?;
            } else {
                routes.calls.insert(site, caller);
            }
        }
        for (&site, caller) in &routes.calls {
            if caller.relays() && routes.relay.replace(site).is_some() {
                return Err("multiple ownership publications need a joint return ABI".into());
            }
            if let Some(leave) = caller.authorization.scope_retirement(caller.prepared, caller.producer, caller.producer_instance) {
                if routes.scope_exits.insert(leave, site).is_some() {
                    return Err("multiple owners on one endpoint need a joint scope-release order".into());
                }
            }
            if let ProjectedCallUse::Retain(authorization) = caller.authorization {
                if let Some((_, _, edges)) = authorization.explicit_binding(
                    caller.prepared, caller.producer, authorization.caller_instance(), caller.producer_instance)
                {
                    for edge in edges {
                        if routes.authored_releases.insert(edge.from, site).is_some() {
                            return Err("multiple backing receipts require a joint authored release".into());
                        }
                    }
                }
            }
            if let Some(installation) = caller.receiving_installation() {
                if routes.installs.insert(installation, site).is_some() {
                    return Err("two owner routes name the same installation".into());
                }
            }
        }
        Ok(routes)
    }

    pub(super) fn call(&self, site: crate::SemanticFlowPoint) -> Option<&ProjectedCaller<'ctx, 'p>> {
        self.calls.get(&site)
    }

    pub(super) fn call_mut(&mut self, site: crate::SemanticFlowPoint) -> Option<&mut ProjectedCaller<'ctx, 'p>> {
        self.calls.get_mut(&site)
    }

    pub(super) fn startup(&self) -> Option<&ProjectedCaller<'ctx, 'p>> {
        // The initializer table belongs to one exact module; this first
        // case only authenticates its scope. The actual execution then
        // selects its own indexed receipt, not this first case.
        self.calls.values().next()
    }

    pub(super) fn installed_at(&self, install: crate::SemanticFlowPoint) -> Option<crate::SemanticFlowPoint> {
        self.installs.get(&install).copied()
    }

    pub(super) fn leaving_at(&self, leave: crate::SemanticFlowPoint) -> Option<crate::SemanticFlowPoint> {
        self.scope_exits.get(&leave).copied()
    }

    pub(super) fn authored_release_at(&self, execute: crate::SemanticFlowPoint) -> Option<crate::SemanticFlowPoint> {
        self.authored_releases.get(&execute).copied()
    }

    pub(super) fn remove(&mut self, site: crate::SemanticFlowPoint) -> Option<ProjectedCaller<'ctx, 'p>> {
        self.calls.remove(&site)
    }

    pub(super) fn replace(&mut self, caller: ProjectedCaller<'ctx, 'p>) {
        let previous = self.calls.insert(caller.executed, caller);
        debug_assert!(previous.is_none());
    }

    pub(super) fn relay(&self) -> Option<&ProjectedCaller<'ctx, 'p>> {
        self.relay.and_then(|site| self.call(site))
    }

    pub(super) fn verify_consumed(&self) -> Result<(), String> {
        self.calls.values().try_for_each(ProjectedCaller::verify_consumed)
    }
}

impl<'ctx, 'p> ProjectedCaller<'ctx, 'p> {
    pub(super) fn bind_descriptor_call(
        prepared: &'p crate::PreparedScalarProject, producer: &'p crate::SemanticExecutionAddress,
        producer_instance: Option<&'p crate::SemanticInstanceId>,
        lanes: &'p [(usize, crate::scalar::OwnerResultSlot)], authorization: &'p ProjectedCallUse<'p>,
    ) -> Result<Self, String> {
        if !matches!(producer, crate::SemanticExecutionAddress::Closure { .. }) {
            return Err("projected descriptor path needs its resolved lexical provider".into());
        }
        let (executed, install) = authorization.ordinary_event(prepared, producer, producer_instance)
            .ok_or("projected descriptor call lacks an exact matching use")?;
        Ok(Self { executed, install, prepared, producer, producer_instance,
            authorization, endpoint: ProjectedCallEndpoint::Descriptor,
            lanes, staged: BTreeMap::new(), parked: None, discard_alongside_retained: None, forwarded_groups: Vec::new(), relay_bound: false, authored_releases_emitted: HashSet::new() })
    }

    fn combine_install(&mut self, other: Self) -> Result<(), String> {
        if self.install != other.install || self.executed != other.executed
            || !std::ptr::eq(self.prepared, other.prepared)
            || !std::ptr::eq(self.producer, other.producer)
            || self.producer_instance != other.producer_instance
            || self.authorization.caller_instance() != other.authorization.caller_instance()
            || !std::ptr::eq(self.lanes, other.lanes)
            || self.authorization.owner_lane() == other.authorization.owner_lane()
            || self.discard_alongside_retained.is_some()
        {
            return Err("multiple ownership groups do not name one exact invocation and installation".into());
        }
        if let (ProjectedCallUse::Relay(first), ProjectedCallUse::Relay(next)) = (self.authorization, other.authorization) {
            let destinations: BTreeSet<_> = std::iter::once(first).chain(self.forwarded_groups.iter().copied())
                .flat_map(|row| row.output_layout().into_iter().map(|(output, _)| output)).collect();
            if self.forwarded_groups.iter().any(|row| row.owner_lane() == next.owner_lane())
                || first.local_install() != next.local_install()
                || next.output_layout().into_iter().any(|(output, _)| destinations.contains(&output))
            {
                return Err("forwarded ownership group has a duplicate backing or destination".into());
            }
            self.forwarded_groups.push(next);
            return Ok(());
        }
        let (retain, discard) = match (self.authorization, other.authorization) {
            (retain @ ProjectedCallUse::Retain(_), ProjectedCallUse::Discard(discard))
            | (ProjectedCallUse::Discard(discard), retain @ ProjectedCallUse::Retain(_)) => (retain, discard),
            _ => return Err("multiple retirements at one endpoint require an ordered schedule".into()),
        };
        self.authorization = retain;
        self.discard_alongside_retained = Some(discard);
        Ok(())
    }

    pub(super) fn stage_slots(
        &self, context: &'ctx Context, state: &EmitState<'ctx, '_>,
        arguments: &mut Vec<BasicMetadataValueEnum<'ctx>>,
    ) -> Result<BTreeMap<usize, BoundOwnerResultSlot<'ctx>>, String> {
        use crate::scalar::{OwnerResultPresence as Presence, OwnerResultSlot as Shape};
        let mut slots = BTreeMap::new();
        ordered_transport_slots(self.lanes.iter().copied(), &mut slots, |lane, shape| {
            let presence = if matches!(shape, Shape::Projected | Shape::ProjectedArray) {
                if lane == self.authorization.owner_lane() {
                    self.authorization.initial_presence()
                } else if let Some(discard) = self.discard_alongside_retained.filter(|row| row.owner_lane() == lane) {
                    discard.initial_presence()
                } else {
                    self.forwarded_groups.iter().find(|row| row.owner_lane() == lane)
                        .ok_or("projected sidecar has no exact owner-presence fact")?.initial_presence()
                }
            } else { Presence::SelectedByReceipt };
            let whole_name;
            let name = if shape == Shape::Whole {
                whole_name = format!("checked_return_owner_{lane}");
                whole_name.as_str()
            } else { "" };
            let clears_receipt_at_entry = matches!(self.authorization, ProjectedCallUse::Retain(row)
                if row.owner_lane() == lane && row.clears_receipt_at_entry());
            BoundOwnerResultSlot::stage_with_presence(context, state, shape, arguments, name, presence, clears_receipt_at_entry)
        })?;
        Ok(slots)
    }

    pub(super) fn matches_named(&self, name: &str) -> bool {
        matches!(&self.endpoint, ProjectedCallEndpoint::Named(symbol) if symbol == name)
    }

    pub(super) fn descriptor_lanes(
        &self, site: crate::SemanticFlowPoint,
    ) -> Option<(crate::SemanticFlowPoint, &'p [(usize, crate::scalar::OwnerResultSlot)])> {
        (matches!(&self.endpoint, ProjectedCallEndpoint::Descriptor) && site == self.executed)
            .then_some((self.executed, self.lanes))
    }

    pub(super) fn verify_consumed(&self) -> Result<(), String> {
        if self.staged.is_empty() && self.parked.is_none() {
            Ok(())
        } else {
            Err("prepared caller reached its endpoint with an undischarged projected receipt".into())
        }
    }

    pub(super) fn relays_output(&self, output: usize) -> bool {
        matches!(self.authorization, ProjectedCallUse::Relay(relay) if relay.publishes(output))
            || self.forwarded_groups.iter().any(|row| row.publishes(output))
    }

    fn receiving_installation(&self) -> Option<crate::SemanticFlowPoint> {
        match self.authorization {
            ProjectedCallUse::Relay(row) => row.local_install(),
            _ => Some(self.install),
        }
    }
    pub(super) fn relays(&self) -> bool { matches!(self.authorization, ProjectedCallUse::Relay(_)) }

    pub(super) fn startup_call_site(
        &self, nodes: &InitializerCallNodes<'_>, expression: &ScalarExpression,
    ) -> Option<crate::SemanticFlowPoint> {
        nodes.matches_semantic_startup(self.authorization.caller()).then(|| nodes.semantic_call_execution(expression)).flatten()
    }

    pub(super) fn finish_startup_binding(
        &mut self, context: &'ctx Context, builder: &Builder<'ctx>,
        nodes: &InitializerCallNodes<'_>, binding: &crate::ScalarBinding,
    ) -> Result<(), String> {
        if !nodes.matches_semantic_startup(self.authorization.caller()) { return Ok(()); }
        let Some(installed) = nodes.semantic_binding_install(binding) else { return Ok(()); };
        self.finish_binding(context, builder, installed, binding.receivers.len())
    }

    pub(super) fn owns_binding_receiver(
        &self, installed: crate::SemanticFlowPoint, receiver: usize,
    ) -> bool {
        match self.authorization {
            ProjectedCallUse::Retain(authorization) => installed == self.install &&
                authorization.bind_receiver(self.prepared, authorization.caller(), self.authorization.caller_instance(), self.executed,
                    installed, receiver).is_some(),
            ProjectedCallUse::Relay(first) => std::iter::once(first).chain(self.forwarded_groups.iter().copied())
                .any(|row| row.binds_local_receiver(installed, receiver)),
            ProjectedCallUse::Discard(_) => false,
        }
    }

    pub(super) fn finish_binding(
        &mut self, context: &'ctx Context, builder: &Builder<'ctx>,
        installed: crate::SemanticFlowPoint, receiver_count: usize,
    ) -> Result<(), String> {
        if let ProjectedCallUse::Relay(relay) = self.authorization {
            if relay.local_install() == Some(installed) {
                if self.staged.is_empty() || self.relay_bound {
                    return Err("a binding relay lost its unique incoming owner receipt".into());
                }
                self.relay_bound = true;
            }
            return Ok(());
        }
        if installed != self.install { return Ok(()); }
        match self.authorization {
            ProjectedCallUse::Discard(authorization) => {
                let (_, release) = authorization.exact_binding(self.prepared, self.producer, self.authorization.caller_instance(), self.producer_instance)
                    .ok_or("missing exact discard edge")?;
                retire_projected_call_at(context, builder, &mut self.staged, self.prepared,
                    authorization.caller(), self.authorization.caller_instance(), self.executed, release, authorization)?;
            }
            ProjectedCallUse::Retain(authorization) => {
                if self.parked.is_some() { return Err("projected binding still carries a previous owner".into()); }
                self.parked = Some(move_projected_call_into_binding(&mut self.staged,
                    self.prepared, authorization.caller(), self.authorization.caller_instance(), self.executed, installed, receiver_count, authorization)?);
            }
            ProjectedCallUse::Relay(_) => return Err("returned owner is not a local receiver".into()),
        }
        // Installing the retained receipt transfers only compiler-private
        // state. The single discarded group then takes the one release edge
        // here; the retained group's release is a different lexical edge.
        if let Some(discard) = self.discard_alongside_retained {
            let (_, release) = discard.exact_binding(self.prepared, self.producer, self.authorization.caller_instance(), self.producer_instance)
                .ok_or("missing exact discard endpoint alongside retained backing")?;
            retire_projected_call_at(context, builder, &mut self.staged, self.prepared,
                discard.caller(), self.authorization.caller_instance(), self.executed, release, discard)?;
        }
        if !self.staged.is_empty() {
            return Err("projected caller has unmatched physical transport".into());
        }
        Ok(())
    }

    pub(super) fn finish_authored_release(
        &mut self, context: &'ctx Context, builder: &Builder<'ctx>, execute: crate::SemanticFlowPoint,
    ) -> Result<(), String> {
        let ProjectedCallUse::Retain(authorization) = self.authorization else {
            return Err("authored release requires its installed receiver".into());
        };
        let (executed, install, edges) = authorization.explicit_binding(
            self.prepared, self.producer, authorization.caller_instance(), self.producer_instance)
            .ok_or("authored release lacks its original prepared edge")?;
        if executed != self.executed || install != self.install || !edges.iter().any(|edge| edge.from == execute) {
            return Err("authored release differs from the exact receiving schedule".into());
        }
        use crate::scalar::OwnerResultPresence;
        let scope_uses_receipt = authorization.exact_binding(
            self.prepared, self.producer, authorization.caller_instance(), self.producer_instance).is_some();
        let owned = self.parked.as_ref().ok_or("authored release is missing the parked backing")?;
        if self.authored_releases_emitted.contains(&execute) || owned.owner_lane != authorization.owner_lane()
            || owned.presence != OwnerResultPresence::OnEveryNormalReturn
        {
            return Err("authored release requires the exact live original backing".into());
        }
        owned.slot.retire_at_proven_authored_event(context, builder, scope_uses_receipt)?;
        self.authored_releases_emitted.insert(execute);
        if !scope_uses_receipt && self.authored_releases_emitted.len() == edges.len() {
            self.parked.take();
        }
        Ok(())
    }

    pub(super) fn finish_retained_scope(
        &mut self, context: &'ctx Context, builder: &Builder<'ctx>, leave: crate::SemanticFlowPoint,
    ) -> Result<(), String> {
        let ProjectedCallUse::Retain(authorization) = self.authorization else {
            return Err("lexical scope does not own a retained projected result".into());
        };
        let (_, _, expected) = authorization.exact_binding(self.prepared, self.producer, self.authorization.caller_instance(), self.producer_instance)
            .ok_or("missing exact cleanup edge")?;
        if leave != expected { return Ok(()); }
        let authored_count = authorization.explicit_binding(
            self.prepared, self.producer, authorization.caller_instance(), self.producer_instance)
            .map_or(0, |(_, _, authored)| authored.len());
        if authored_count != self.authored_releases_emitted.len() {
            return Err("conditional cleanup lost the exact authored retirement".into());
        }
        let parked = self.parked.take().ok_or("chosen projected scope exit has no original backing")?;
        parked.retire_at_normal_scope_exit(context, builder, self.prepared, authorization.caller(),
            self.authorization.caller_instance(), self.executed, leave, authorization)
    }

    pub(super) fn finish_scope(
        &mut self, context: &'ctx Context, state: &mut EmitState<'ctx, '_>,
        nodes: &CallableBodyCallNodes<'_>, block: &ScalarBlock,
    ) -> Result<(), String> {
        let Some(leave) = nodes.semantic_scope_exit(block) else { return Ok(()); };
        match self.authorization {
            ProjectedCallUse::Discard(_) => Ok(()),
            ProjectedCallUse::Retain(_) => self.finish_retained_scope(context, state.builder, leave),
            ProjectedCallUse::Relay(relay) => {
                if leave != self.install { return Ok(()); }
                if relay.local_install().is_some() && !self.relay_bound {
                    return Err("a relay return precedes the exact authored receiving binding".into());
                }
                for group in std::iter::once(relay).chain(self.forwarded_groups.iter().copied()) {
                    relay_projected_call_at_return(context, state, &mut self.staged, self.prepared,
                        group.caller(), self.authorization.caller_instance(), self.executed, nodes, block, group)?;
                }
                if !self.staged.is_empty() {
                    return Err("forwarded projected call has unmatched ownership transport".into());
                }
                Ok(())
            }
        }
    }
}

/// Producer bindings are sparse: there is one entry per transported
/// original backing, not per checked reference or projection.
pub(super) struct ProjectedProducer<'ctx, 'module> {
    prepared: &'module crate::PreparedScalarProject,
    scope: &'module crate::SemanticExecutionAddress,
    instance: Option<&'module crate::SemanticInstanceId>,
    sites: HashMap<(crate::SemanticFlowPoint, usize), crate::scalar::ProjectedOwnerSite<'module>>,
    selected: BTreeSet<usize>,
    installed: BTreeMap<usize, BoundProjectedMaterialization<'ctx>>,
    field_sites: HashMap<crate::SemanticFlowPoint, Vec<(usize, crate::scalar::ProjectedFieldElementSite<'module>)>>,
    field_exits: HashMap<crate::SemanticFlowPoint, (crate::SemanticFlowEdge, Vec<usize>)>,
    pending_fields: BTreeSet<usize>,
    installed_fields: BTreeMap<usize, InstalledFieldElement<'ctx, 'module>>,
    detached_field_containers: HashMap<PointerValue<'ctx>, Vec<Vec<crate::scalar::ScalarStructFieldId>>>,
}

impl<'ctx, 'module> ProjectedProducer<'ctx, 'module> {
    pub(super) fn new(
        prepared: &'module crate::PreparedScalarProject, scope: &'module crate::SemanticExecutionAddress,
        instance: Option<&'module crate::SemanticInstanceId>,
        requested: impl IntoIterator<Item = crate::scalar::ProjectedOwnerSite<'module>>,
        requested_fields: impl IntoIterator<Item = crate::scalar::ProjectedFieldElementSite<'module>>,
    ) -> Result<Self, String> {
        let mut sites = HashMap::new();
        let mut selected = BTreeSet::new();
        for site in requested {
            let anchor = site.producer_install(prepared, scope, instance)
                .ok_or("projected producer does not belong to this exact Prepare body")?;
            if !selected.insert(site.output) || sites.insert(anchor, site).is_some() {
                return Err("one original materialization can publish only one receipt".into());
            }
        }
        let mut field_sites = HashMap::<_, Vec<(usize, crate::scalar::ProjectedFieldElementSite<'module>)>>::new();
        let mut field_exits = HashMap::<_, (crate::SemanticFlowEdge, Vec<usize>)>::new();
        let mut pending_fields = BTreeSet::new();
        for field in requested_fields {
            let (install, position) = field.installation(prepared, scope, instance)
                .ok_or("projected field does not belong to this exact prepared body")?;
            let fields = field_sites.entry(install).or_default();
            if !selected.insert(field.output()) || fields.iter().any(|(_, prior)| field.same_installed_descriptor(prior))
            {
                return Err("one installed field descriptor may publish only one independent receipt".into());
            }
            fields.push((position, field));
            let edge = field.publication_edge().ok_or("field publication has no single canonical outgoing edge")?;
            let (expected, slots) = field_exits.entry(edge.to).or_insert_with(|| (edge, Vec::new()));
            if *expected != edge { return Err("joint field publication needs the same exact outgoing edge".into()); }
            slots.push(field.output());
            pending_fields.insert(field.output());
        }
        Ok(Self { prepared, scope, instance, sites, selected, field_sites, field_exits, pending_fields,
            installed: BTreeMap::new(), installed_fields: BTreeMap::new(), detached_field_containers: HashMap::new() })
    }

    pub(super) fn take_detached_container(&mut self, container: PointerValue<'ctx>)
        -> Option<Vec<Vec<crate::scalar::ScalarStructFieldId>>>
    {
        self.detached_field_containers.remove(&container)
    }

    fn field_installations(
        &self, nodes: &CallableBodyCallNodes<'_>, binding: &crate::ScalarBinding,
    ) -> &[(usize, crate::scalar::ProjectedFieldElementSite<'module>)] {
        nodes.semantic_binding_install(binding).and_then(|site| self.field_sites.get(&site))
            .map_or(&[], Vec::as_slice)
    }

    fn take_fields_at_exit(&mut self, exit: crate::SemanticFlowPoint)
        -> Result<Vec<(usize, crate::SemanticFlowEdge, InstalledFieldElement<'ctx, 'module>)>, String>
    {
        let Some((edge, slots)) = self.field_exits.get(&exit) else { return Ok(Vec::new()); };
        slots.iter().map(|&output| {
            let installed = self.installed_fields.remove(&output)
                .ok_or("projected field was not captured in the selected installed holder")?;
            Ok((output, *edge, installed))
        }).collect()
    }

    pub(super) fn verify_field_publications(&self) -> Result<(), String> {
        if !self.pending_fields.is_empty() || !self.installed_fields.is_empty() {
            return Err("a selected field backing did not reach its exact emitted publication".into());
        }
        Ok(())
    }

    pub(super) fn request(
        &self, nodes: &CallableBodyCallNodes<'_>, binding: &crate::ScalarBinding, receiver: usize,
    ) -> Option<crate::scalar::ProjectedOwnerSite<'module>> {
        self.sites.get(&(nodes.semantic_binding_install(binding)?, receiver)).copied()
    }

    pub(super) fn install(
        &mut self, nodes: &CallableBodyCallNodes<'_>, binding: &crate::ScalarBinding, receiver: usize,
        selected: crate::scalar::ProjectedOwnerSite<'module>, materialized: ownership::MaterializedNamedBinding<'ctx>,
    ) -> Result<(), String> {
        let installed = BoundProjectedMaterialization::capture(nodes, binding, self.prepared,
            self.scope, self.instance, receiver, selected, materialized)?;
        // A duplicate static emission is not proof that one backing
        // dominates the result. It needs edge-specific transfer data.
        if self.installed.insert(installed.output, installed).is_some() {
            return Err("projected result needs an edge-specific materialization".into());
        }
        Ok(())
    }

    pub(super) fn publishes(&self, output: usize) -> bool {
        self.selected.contains(&output)
    }

    pub(super) fn take(&mut self, output: usize) -> Result<Option<BoundProjectedMaterialization<'ctx>>, String> {
        if !self.selected.contains(&output) { return Ok(None); }
        self.installed.remove(&output).map(Some)
            .ok_or("selected original backing does not reach this emitted result".into())
    }
}

pub(super) fn capture_installed_field_binding<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>, binding: &crate::ScalarBinding,
) -> Result<(), String> {
    let Some((producer, nodes)) = state.projected_producer.as_ref().zip(state.body_call_nodes) else { return Ok(()); };
    let mut sites = Vec::new();
    for &(position, site) in producer.field_installations(nodes, binding) {
        let selected = binding.receivers.get(position).ok_or("missing field container receiver")?;
        let (storage, ty) = state.storage.get(&selected.name).ok_or("field container has no installed LLVM storage")?;
        if ty != &selected.ty { return Err("field container storage does not match its exact prepared receiver".into()); }
        let installed = InstalledFieldElement::capture(context, state, nodes, binding, position, *storage,
            producer.prepared, producer.scope, producer.instance, site)?;
        sites.push((site.output(), installed));
    }
    let producer = state.projected_producer.as_mut().ok_or("missing projected field producer")?;
    for (output, installed) in sites {
        if producer.installed_fields.insert(output, installed).is_some() {
            return Err("multiple installed field activations need an edge-specific transport".into());
        }
    }
    Ok(())
}

pub(super) fn publish_installed_field_at_exit<'ctx, 'module>(
    context: &'ctx Context, state: &mut EmitState<'ctx, 'module>, block: &ScalarBlock,
) -> Result<(), String> {
    let Some((producer, nodes)) = state.projected_producer.as_mut().zip(state.body_call_nodes) else { return Ok(()); };
    let Some(exit) = nodes.semantic_scope_exit(block) else { return Ok(()); };
    // The rows are frozen, disjoint descriptors. These receipt moves
    // do not invoke authored callbacks, so there is no teardown order
    // imposed by the output iteration.
    for (output, edge, installed) in producer.take_fields_at_exit(exit)? {
        let mut installed = installed;
        let container = installed.container;
        let path = std::mem::take(&mut installed.path);
        publish_projected_field_array(context, state, installed, edge, output)?;
        let producer = state.projected_producer.as_mut().ok_or("missing published field producer")?;
        if !producer.pending_fields.remove(&output) {
            return Err("a published field backing left its producer twice".into());
        }
        producer.detached_field_containers.entry(container).or_default().push(path);
        state.fresh_return_outputs.remove(&output);
    }
    Ok(())
}

/// Lower one selected, already-live handoff edge. The materializer owns
/// both the physical base and its saved callback. Publication writes the
/// two transport pieces before clearing the original local retirement bit.
pub(super) fn publish_projected_owner<'ctx, 'module>(
    context: &'ctx Context,
    state: &mut EmitState<'ctx, 'module>,
    original: BoundProjectedMaterialization<'ctx>,
) -> Result<(), String> {
    let BoundProjectedMaterialization {
        output, allocated: materialized, allocation_type, captured_allocator, presence,
    } = original;
    let Some(BoundOwnerResultSlot::Projected { owner: receipt, backing: projected, .. }) =
        state.return_owner_slots.get(&output)
        else { return Err("projected backing has no complete selected owner slot".into()); };
    let (receipt, projected) = (*receipt, ProjectedBackingSlot(projected.0, projected.1));
    let write_payload = |state: &mut EmitState<'ctx, 'module>| -> Result<(), String> {
        let typed_retirement = projected_backing_retirement(context, state, &allocation_type, captured_allocator)?;
        projected.write_live_backing(context, state.builder, materialized.storage.pointer, typed_retirement)?;
        OwnerReceipt::write_release(context, state.builder, receipt, materialized.storage.release)?;
        state.builder.build_store(materialized.live, context.bool_type().const_zero()).map_err(builder_error)?;
        Ok(())
    };
    if presence == crate::scalar::OwnerResultPresence::OnEveryNormalReturn {
        state.return_owner_flags.insert(output, context.bool_type().const_int(1, false));
        return write_payload(state);
    }
    let live = state.builder.build_load(context.bool_type(), materialized.live, "published_backing_live")
        .map_err(builder_error)?.into_int_value();
    state.return_owner_flags.insert(output, live);
    let block = state.builder.get_insert_block().ok_or("projected publication outside a block")?;
    let function = block.get_parent().ok_or("projected publication outside a callable")?;
    let transfer = context.append_basic_block(function, "publish_original_backing");
    let done = context.append_basic_block(function, "published_original_backing");
    state.builder.build_conditional_branch(live, transfer, done).map_err(builder_error)?;
    state.builder.position_at_end(transfer);
    write_payload(state)?;
    state.builder.build_unconditional_branch(done).map_err(builder_error)?;
    state.builder.position_at_end(done);
    Ok(())
}

// Standard array memory that is still observed through a returned plain
// carrier travels with the ordinary checked owner, not with the raw pointer.
// Both allocations remain separate and neither changes its source layout.
pub(super) fn dependent_standard_release<'ctx>(
    context: &'ctx Context,
    state: &EmitState<'ctx, '_>,
    backing: PointerValue<'ctx>,
) -> Result<runtime_array::AllocatorRelease<'ctx>, String> {
    let pointer = context.ptr_type(AddressSpace::default());
    let release = state.module.get_function(CORE_FREE_SYMBOL).ok_or("missing dependent backing release")?;
    let name = "__wosy_retire_dependent_standard_storage";
    let code = if let Some(code) = state.module.get_function(name) {
        code
    } else {
        let code = state.module.add_function(
            name, context.void_type().fn_type(&[pointer.into(), pointer.into()], false), Some(Linkage::Private),
        );
        let b = context.create_builder();
        b.position_at_end(context.append_basic_block(code, "entry"));
        let owner = code.get_nth_param(0).ok_or("missing dependent owner")?;
        let backing = code.get_nth_param(1).ok_or("missing dependent backing pointer")?;
        b.build_call(release, &[backing.into()], "").map_err(builder_error)?;
        b.build_call(release, &[owner.into()], "").map_err(builder_error)?;
        b.build_return(None).map_err(builder_error)?;
        code
    };
    let empty_name = "__wosy_retire_no_allocator_view";
    let drop_view = if let Some(function) = state.module.get_function(empty_name) {
        function
    } else {
        let function = state.module.add_function(
            empty_name, context.void_type().fn_type(&[pointer.into()], false), Some(Linkage::Private),
        );
        let b = context.create_builder();
        b.position_at_end(context.append_basic_block(function, "entry"));
        b.build_return(None).map_err(builder_error)?;
        function
    };
    Ok(runtime_array::AllocatorRelease {
        code: code.as_global_value().as_pointer_value(),
        environment: backing,
        drop_view: drop_view.as_global_value().as_pointer_value(),
    })
}

#[cfg(test)]
mod projected_backing_tests {
    use super::*;

    #[test]
    fn binds_interleaved_whole_and_projected_outputs_in_authored_order() {
        use crate::scalar::OwnerResultSlot as Shape;
        let context = Context::create();
        let module = context.create_module("interleaved_owner_outputs");
        let mut parameters = vec![context.bool_type().into()];
        let lanes = [(0, Shape::Projected), (1, Shape::ExistingResult),
            (2, Shape::SharedAlias { owner_output: 0 }), (3, Shape::Whole)];
        for (_, shape) in lanes {
            BoundOwnerResultSlot::append_parameter_types(&context, shape, &mut parameters);
        }
        let body = module.add_function("emit", context.void_type().fn_type(&parameters, false), None);
        assert_eq!(parameters.len(), 3);
        let builder = context.create_builder();
        builder.position_at_end(context.append_basic_block(body, "entry"));
        let mut slots = BTreeMap::new();
        bind_owner_outputs(&context, &builder, body, 1, lanes, &mut slots).unwrap();
        assert_eq!(slots.keys().copied().collect::<Vec<_>>(), vec![0, 3]);
        let BoundOwnerResultSlot::Projected { owner, backing, .. } = &slots[&0] else { panic!("projected backing"); };
        assert_eq!(*owner, body.get_nth_param(1).unwrap().into_pointer_value());
        assert_eq!(backing.pointer(), body.get_nth_param(2).unwrap().into_pointer_value());
        assert_eq!(slots[&3].whole().unwrap(), body.get_nth_param(3).unwrap().into_pointer_value());
    }

    #[test]
    fn producer_receives_only_the_hidden_parameters_its_shape_selected() {
        use crate::scalar::OwnerResultSlot as Shape;
        let context = Context::create();
        let module = context.create_module("ownership_abi_shape");
        let mut parameters = Vec::new();
        for shape in [Shape::ExistingResult, Shape::Whole, Shape::Projected] {
            BoundOwnerResultSlot::append_parameter_types(&context, shape, &mut parameters);
        }
        assert_eq!(parameters.len(), 2);
        let callable = module.add_function("selected", context.void_type().fn_type(&parameters, false), None);
        let builder = context.create_builder();
        builder.position_at_end(context.append_basic_block(callable, "entry"));
        let mut position = 0;
        assert!(BoundOwnerResultSlot::receive(&context, &builder, callable, &mut position, Shape::ExistingResult).unwrap().is_none());
        assert_eq!(position, 0);
        let Some(BoundOwnerResultSlot::Whole(whole)) =
            BoundOwnerResultSlot::receive(&context, &builder, callable, &mut position, Shape::Whole).unwrap()
            else { panic!("one whole-owner pointer"); };
        assert_eq!(whole, callable.get_nth_param(0).unwrap().into_pointer_value());
        let Some(BoundOwnerResultSlot::Projected { owner, backing, .. }) =
            BoundOwnerResultSlot::receive(&context, &builder, callable, &mut position, Shape::Projected).unwrap()
            else { panic!("two independent projected-owner pointers"); };
        assert_eq!(owner, callable.get_nth_param(1).unwrap().into_pointer_value());
        assert_eq!(backing.pointer(), callable.get_nth_param(2).unwrap().into_pointer_value());
        assert_eq!(position, 3);
        assert!(BoundOwnerResultSlot::receive(&context, &builder, callable, &mut position, Shape::Whole).is_err());
    }

    #[test]
    fn only_array_backing_carries_extent_in_retirement_signature() {
        use crate::scalar::OwnerResultSlot as Shape;
        let context = Context::create();
        let module = context.create_module("array_backing_extent");
        let builder = context.create_builder();
        let pointer = context.ptr_type(AddressSpace::default());
        let function = module.add_function("move_array", context.void_type().fn_type(&[pointer.into(); 2], false), None);
        builder.position_at_end(context.append_basic_block(function, "entry"));
        let mut cursor = 0;
        let from = BoundOwnerResultSlot::receive(&context, &builder, function, &mut cursor, Shape::ProjectedArray).unwrap().unwrap();
        let incompatible = BoundOwnerResultSlot::receive(&context, &builder, function, &mut cursor, Shape::Projected).unwrap().unwrap();
        let BoundOwnerResultSlot::Projected { backing, .. } = &from else { panic!("array backing"); };
        let typed_drop = module.add_function("typed_array_drop", backing.retirement_type(&context), None);
        let regular_drop = module.add_function("typed_regular_drop",
            context.void_type().fn_type(&[pointer.into(); 4], false), None);
        let extent = context.i64_type().const_int(3, false);
        let data = pointer.const_null(); // IR shape only; this fixture does not execute.
        assert!(backing.write_live_array(&context, &builder, data, extent, regular_drop).is_err());
        backing.write_live_array(&context, &builder, data, extent, typed_drop).unwrap();
        let release = runtime_array::AllocatorRelease { code: data, environment: data, drop_view: data };
        backing.retire_live(&context, &builder, release).unwrap();
        assert!(from.transfer_projected_to_empty(&incompatible, &context, &builder).is_err());
        builder.build_return(None).unwrap();
        module.verify().unwrap();
        assert!(module.print_to_string().to_string().contains("i64 %returned_array_extent"));
    }

    #[test]
    fn moving_receipts_disarms_the_old_slot_only_on_actual_ownership() {
        let context = Context::create();
        let module = context.create_module("ownership_move");
        let builder = context.create_builder();
        let pointer = context.ptr_type(AddressSpace::default());
        let function = module.add_function("transfer", context.void_type().fn_type(&[pointer.into(); 2], false), None);
        builder.position_at_end(context.append_basic_block(function, "entry"));
        let mut cursor = 0;
        let shape = crate::scalar::OwnerResultSlot::Projected;
        let source = BoundOwnerResultSlot::receive(&context, &builder, function, &mut cursor, shape).unwrap().unwrap();
        let receiver = BoundOwnerResultSlot::receive(&context, &builder, function, &mut cursor, shape).unwrap().unwrap();
        source.transfer_projected_to_empty(&receiver, &context, &builder).unwrap();
        builder.build_return(None).unwrap();
        module.verify().unwrap();
        let ir = module.print_to_string().to_string();
        let mut flow = ir.split("projected_transfer.live:");
        let before = flow.next().unwrap();
        let actual = flow.next().unwrap().split("projected_transfer.done:").next().unwrap();
        assert!(!before.contains("store i1"));
        assert!(actual.contains("store i1 true") && actual.contains("store i1 false"));
        assert!(!ir.contains("call void"));
    }

    #[test]
    fn discarded_output_loads_original_backing_only_after_the_owner_bit() {
        let context = Context::create();
        let module = context.create_module("ownership_discard");
        let builder = context.create_builder();
        let pointer = context.ptr_type(AddressSpace::default());
        let function = module.add_function("discard", context.void_type().fn_type(&[pointer.into(); 1], false), None);
        builder.position_at_end(context.append_basic_block(function, "entry"));
        let mut cursor = 0;
        let slot = BoundOwnerResultSlot::receive(&context, &builder, function, &mut cursor, crate::scalar::OwnerResultSlot::Projected)
            .unwrap().expect("projected output slot");
        slot.retire_unused_projected(&context, &builder, crate::scalar::OwnerResultPresence::SelectedByReceipt).unwrap();
        builder.build_return(None).unwrap();
        module.verify().unwrap();
        let ir = module.print_to_string().to_string();
        let guard = ir.find("br i1 %returned_is_owned").unwrap();
        let load = ir.find("%returned_original_allocation = load").unwrap();
        assert!(guard < load);
        assert!(guard < ir.find("%selected_free_code = load").unwrap());
        assert!(!ir.contains("icmp"));
    }

    #[test]
    fn immediate_discard_does_not_retest_an_always_published_owner() {
        let context = Context::create();
        let module = context.create_module("unconditional_owner_discard");
        let builder = context.create_builder();
        let pointer = context.ptr_type(AddressSpace::default());
        let function = module.add_function("discard", context.void_type().fn_type(&[pointer.into(); 1], false), None);
        builder.position_at_end(context.append_basic_block(function, "entry"));
        let mut cursor = 0;
        let slot = BoundOwnerResultSlot::receive(&context, &builder, function, &mut cursor, crate::scalar::OwnerResultSlot::Projected)
            .unwrap().expect("projected output slot");
        slot.retire_unused_projected(&context, &builder, crate::scalar::OwnerResultPresence::OnEveryNormalReturn).unwrap();
        builder.build_return(None).unwrap();
        module.verify().unwrap();
        let ir = module.print_to_string().to_string();
        assert!(ir.contains("call void %returned_backing_drop"));
        assert!(!ir.contains("br i1") && !ir.contains("returned_is_owned"));
    }

    #[test]
    fn receipt_forwards_the_allocation_not_the_public_reference() {
        let context = Context::create();
        let module = context.create_module("projected_backing_receipt");
        let builder = context.create_builder();
        let pointer = context.ptr_type(AddressSpace::default());
        let drop = module.add_function("typed_retire", context.void_type().fn_type(&[pointer.into(); 4], false), None);
        let caller = module.add_function("forward_owner", context.void_type().fn_type(&[pointer.into(); 7], false), None);
        let get = |i, name| {
            let arg = caller.get_nth_param(i).unwrap().into_pointer_value();
            arg.set_name(name);
            arg
        };
        let from = ProjectedBackingSlot::from_output_parameter(get(0, "first_receipt"));
        let to = ProjectedBackingSlot::from_output_parameter(get(1, "second_receipt"));
        let allocation = get(2, "actual_allocation");
        let release = runtime_array::AllocatorRelease {
            code: get(3, "callback"),
            environment: get(4, "captured_instance"),
            drop_view: get(5, "release_instance"),
        };
        let checked_result = get(6, "checked_result");
        builder.position_at_end(context.append_basic_block(caller, "entry"));
        from.write_live_backing(&context, &builder, allocation, drop).unwrap();
        from.forward_live(&context, &builder, &to).unwrap();
        assert_eq!(to.pointer(), caller.get_nth_param(1).unwrap().into_pointer_value());
        to.retire_live(&context, &builder, release).unwrap();
        builder.build_return(None).unwrap();
        module.verify().unwrap();
        let ir = module.print_to_string().to_string();
        assert!(ir.contains("store ptr %actual_allocation"));
        assert!(ir.lines().any(|line| line.contains("call void %returned_backing_drop(")
            && line.contains("ptr %returned_allocation_base, ptr %callback, ptr %captured_instance, ptr %release_instance")));
        assert_eq!(ir.matches(&checked_result.get_name().to_string_lossy().into_owned()).count(), 1);
        assert!(!ir.contains("icmp"));
    }
}
