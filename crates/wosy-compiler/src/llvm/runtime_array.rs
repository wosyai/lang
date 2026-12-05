//! Internal, target-layout-aware representation of an erased array value.
//! This descriptor moves independently of the allocation its data pointer owns.
use super::*;

pub(super) fn descriptor_type(context: &Context) -> StructType<'_> {
    context.struct_type(
        &[context.ptr_type(AddressSpace::default()).into(), context.i64_type().into()],
        false,
    )
}

pub(super) fn descriptor<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    data: PointerValue<'ctx>,
    extent: inkwell::values::IntValue<'ctx>,
) -> Result<StructValue<'ctx>, String> {
    let value = builder
        .build_insert_value(descriptor_type(context).const_zero(), data, 0, "array_data")
        .map_err(builder_error)?
        .into_struct_value();
    builder.build_insert_value(value, extent, 1, "array_extent")
        .map_err(builder_error)
        .map(|value| value.into_struct_value())
}

pub(super) fn data<'ctx>(
    builder: &Builder<'ctx>,
    descriptor: BasicValueEnum<'ctx>,
) -> Result<PointerValue<'ctx>, String> {
    data_named(builder, descriptor, "array_data")
}

pub(super) fn data_named<'ctx>(
    builder: &Builder<'ctx>,
    descriptor: BasicValueEnum<'ctx>,
    name: &str,
) -> Result<PointerValue<'ctx>, String> {
    let BasicValueEnum::StructValue(descriptor) = descriptor else {
        return Err("runtime array value has no descriptor".to_owned());
    };
    builder.build_extract_value(descriptor, 0, name)
        .map_err(builder_error)
        .map(BasicValueEnum::into_pointer_value)
}

pub(super) fn extent<'ctx>(
    builder: &Builder<'ctx>,
    descriptor: BasicValueEnum<'ctx>,
) -> Result<inkwell::values::IntValue<'ctx>, String> {
    let BasicValueEnum::StructValue(descriptor) = descriptor else {
        return Err("runtime array value has no descriptor".to_owned());
    };
    builder.build_extract_value(descriptor, 1, "array_extent")
        .map_err(builder_error)
        .map(BasicValueEnum::into_int_value)
}
