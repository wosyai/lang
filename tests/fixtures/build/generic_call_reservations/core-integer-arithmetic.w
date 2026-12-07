%%start
u8 max_byte = 255;
u8 wrapped_sum = core.add_wrapping<u8>(max_byte, 1);
u8 wrapped_difference = core.sub_wrapping<u8>(0, 1);
i8(i8, i8) signed_product = fn(left, right) {
    core.mul_wrapping<i8>(left, right)
};
i32(i32, i32) signed_quotient = fn(left, right) {
    core.div_trunc<i32>(left, right)
};
i32 remainder = core.rem<i32>(-7, 3);
u32 unsigned_quotient = core.div_trunc<u32>(4_294_967_295, 3);
if (wrapped_sum != 0 || wrapped_difference != 255 || signed_product(-128, -1) != -128
    || signed_quotient(-7, 3) != -2 || remainder != -1 || unsigned_quotient != 1_431_655_765) {
    core.system_panic();
};
%%end
