use super::*;
use crate::scalar::{ScalarPackedBits, ScalarStructFieldId};

pub(super) struct PackedField<'a> {
    pub(super) backing: &'a ScalarType,
    pub(super) logical: &'a ScalarType,
    bits: ScalarPackedBits,
}

impl<'a> PackedField<'a> {
    pub(super) fn of<'b>(state: &EmitState<'_, 'a>, id: &'b ScalarStructFieldId) -> Option<Self> {
        let record = state.structs.iter().copied().find(|structure| structure.id == id.structure)?;
        let field = record.fields.get(id.index).filter(|candidate| candidate.id == *id)?;
        Some(Self {
            backing: record.bit_backing.as_ref()?,
            logical: &field.ty,
            bits: field.packed_bits?,
        })
    }

    pub(super) fn of_place(state: &EmitState<'_, 'a>, place: &crate::ScalarPlace) -> Option<Self> {
        let crate::ScalarPlace::Field { field: ScalarFieldReference::Resolved(field), .. } = place else {
            return None;
        };
        Self::of(state, field)
    }

    fn signed(&self) -> bool {
        matches!(self.logical, ScalarType::I8 | ScalarType::I16 | ScalarType::I32 | ScalarType::I64 | ScalarType::I128)
    }

    pub(super) fn load<'ctx>(
        &self,
        context: &'ctx Context,
        state: &EmitState<'ctx, '_>,
        address: PointerValue<'ctx>,
    ) -> Result<EmitValue<'ctx>, String> {
        let storage = memory::integer_type(context, self.backing)?;
        let width = storage.get_bit_width();
        let slot = self.bits;
        let value = state.builder.build_load(storage, address, "packed_backing")
            .map_err(builder_error)?.into_int_value();
        let amount = |shift| storage.const_int(u64::from(shift), false);
        let selected = if self.signed() {
            let high_gap = width - slot.offset - slot.width;
            let moved = state.builder.build_left_shift(value, amount(high_gap), "packed_signed_top")
                .map_err(builder_error)?;
            state.builder.build_right_shift(moved, amount(width - slot.width), true, "packed_sign_extend")
                .map_err(builder_error)?
        } else {
            let shifted = state.builder.build_right_shift(value, amount(slot.offset), false, "packed_shift")
                .map_err(builder_error)?;
            let mask = integer_constant(context, self.backing, &num_bigint::BigInt::from(low_mask(slot.width)))?;
            state.builder.build_and(shifted, mask, "packed_mask").map_err(builder_error)?
        };
        let logical = if *self.logical == ScalarType::Bool { context.bool_type() }
            else { memory::integer_type(context, self.logical)? };
        let value = state.builder.build_int_cast_sign_flag(selected, logical, self.signed(), "packed_read")
            .map_err(builder_error)?;
        Ok(EmitValue::Basic(value.into()))
    }

    pub(super) fn store<'ctx>(
        &self,
        context: &'ctx Context,
        state: &EmitState<'ctx, '_>,
        address: PointerValue<'ctx>,
        value: EmitValue<'ctx>,
    ) -> Result<(), String> {
        let storage = memory::integer_type(context, self.backing)?;
        let slot = self.bits;
        let packed_mask = low_mask(slot.width);
        let constant = |value: u128| integer_constant(context, self.backing, &num_bigint::BigInt::from(value));
        let value = take_basic(value)?.into_int_value();
        let value = state.builder.build_int_cast_sign_flag(value, storage, false, "packed_value")
            .map_err(builder_error)?;
        let masked = state.builder.build_and(value, constant(packed_mask)?, "packed_value_mask")
            .map_err(builder_error)?;
        let shifted = state.builder.build_left_shift(masked, storage.const_int(u64::from(slot.offset), false), "packed_value_shift")
            .map_err(builder_error)?;
        let backing = state.builder.build_load(storage, address, "packed_old_backing")
            .map_err(builder_error)?.into_int_value();
        let keep_mask = low_mask(storage.get_bit_width()) & !(packed_mask << slot.offset);
        let kept = state.builder.build_and(backing, constant(keep_mask)?, "packed_preserve_neighbors")
            .map_err(builder_error)?;
        let next = state.builder.build_or(kept, shifted, "packed_merge").map_err(builder_error)?;
        state.builder.build_store(address, next).map_err(builder_error)?;
        Ok(())
    }
}

fn low_mask(width: u32) -> u128 {
    u128::MAX >> (128 - width)
}
