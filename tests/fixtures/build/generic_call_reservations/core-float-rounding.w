%%start
f32(f32) floor32 = fn(input) { core.float_floor(input) };
f64(f64) ceil64 = fn(input) { core.float_ceil(input) };
f64(f64) nearest64 = fn(input) { core.float_round_nearest(input) };
f32 floor_literal = core.float_floor(-1.25);
f64 ceil_literal = core.float_ceil(1.25);
f32 nearest_literal = core.float_round_nearest(0.5);
f32 minus_zero = core.float_ceil(-0.75);
u32 minus_zero_bits = core.bitcast<u32>(minus_zero);
if (floor32(-2.25) != -3.0 || ceil64(-2.25) != -2.0
    || nearest64(1.5) != 2.0 || nearest64(2.5) != 2.0
    || nearest64(-2.5) != -2.0 || nearest64(-3.5) != -4.0
    || nearest64(2.5000000000000004) != 3.0
    || nearest64(4503599627370497.0) != 4503599627370497.0
    || floor_literal != -2.0 || ceil_literal != 2.0 || nearest_literal != 0.0
    || minus_zero_bits != 2147483648) {
    core.system_panic();
};
%%end
