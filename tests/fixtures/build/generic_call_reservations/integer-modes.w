%%start
i8(i8, i8) signed_add = fn(left, right) { left +| right };
i8(i8, i8) signed_sub = fn(left, right) { left -| right };
i8(i8, i8) signed_mul = fn(left, right) { left *| right };
u8(u8, u8) unsigned_mul = fn(left, right) { left *| right };

i8 wrap_sum = 126 +@ 3;
u8 wrap_diff = 0 -@ 1;
i8 wrap_product = -100 *@ 3;
i8 wrap_quotient = -128 /@ -1;
i8 wrap_remainder = -128 %@ -1;
u8 cap_sum = 250 +| 19;
u8 cap_diff = 1 -| 2;
i8 cap_quotient = -128 /| -1;
i8 cap_remainder = -128 %| -1;
u8 unsigned_q = 251 /| 3;
u8 unsigned_r = 251 %@ 3;
u128 wide = 340282366920938463463374607431768211455 +| 1;
i128 narrow = -170141183460469231731687303715884105728 -| 1;

u8 sequence = 0;
u8(u8, u8) operand = fn(next, value) {
    sequence = sequence * 10 + next;
    value
};
u8 compound = operand(1, 2) +@ operand(2, 3) *@ operand(3, 4);

if (wrap_sum != -127 || wrap_diff != 255 || wrap_product != -44
    || wrap_quotient != -128 || wrap_remainder != 0
    || cap_sum != 255 || cap_diff != 0 || cap_quotient != 127 || cap_remainder != 0
    || unsigned_q != 83 || unsigned_r != 2
    || wide != 340282366920938463463374607431768211455
    || narrow != -170141183460469231731687303715884105728
    || signed_add(120, 50) != 127 || signed_add(-120, -50) != -128
    || signed_sub(120, -50) != 127 || signed_sub(-120, 50) != -128
    || signed_mul(-120, 2) != -128 || signed_mul(-128, -1) != 127
    || signed_mul(-4, 7) != -28 || signed_mul(0, 7) != 0
    || unsigned_mul(20, 20) != 255 || unsigned_mul(200, 0) != 0
    || sequence != 123 || compound != 14) {
    core.system_panic();
};
%%end
