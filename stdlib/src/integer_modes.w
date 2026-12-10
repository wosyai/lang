%%start
u8(u8, u8, u8) checked_shl_unsigned = fn(left, right, width) {
    core.require(right < width, {
        .stdout = "";
        .stderr = "integer shift count is outside the machine width";
        .code = 1;
        .files = [];
    });
    left << right
};

i8(i8, i8, i8) checked_shl_signed = fn(left, right, width) {
    core.require(right >= 0 && right < width, {
        .stdout = "";
        .stderr = "integer shift count is outside the machine width";
        .code = 1;
        .files = [];
    });
    left << right
};

u8(u8, u8, u8) checked_shr_unsigned = fn(left, right, width) {
    core.require(right < width, {
        .stdout = "";
        .stderr = "integer shift count is outside the machine width";
        .code = 1;
        .files = [];
    });
    left >> right
};

i8(i8, i8, i8) checked_shr_signed = fn(left, right, width) {
    core.require(right >= 0 && right < width, {
        .stdout = "";
        .stderr = "integer shift count is outside the machine width";
        .code = 1;
        .files = [];
    });
    left >> right
};

u8(u8, u8) checked_add_unsigned = fn(left, right) {
    u8 result = core.add_wrapping<u8>(left, right);
    core.require(result >= left, {
        .stdout = "";
        .stderr = "integer addition overflows";
        .code = 1;
        .files = [];
    });
    result
};

u8(u8, u8) checked_sub_unsigned = fn(left, right) {
    core.require(left >= right, {
        .stdout = "";
        .stderr = "integer subtraction underflows";
        .code = 1;
        .files = [];
    });
    core.sub_wrapping<u8>(left, right)
};

i8(i8, i8) checked_add_signed = fn(left, right) {
    i8 result = core.add_wrapping<i8>(left, right);
    core.require((right >= 0 && result >= left) || (right < 0 && result <= left), {
        .stdout = "";
        .stderr = "integer addition overflows";
        .code = 1;
        .files = [];
    });
    result
};

i8(i8, i8) checked_sub_signed = fn(left, right) {
    i8 result = core.sub_wrapping<i8>(left, right);
    core.require((right >= 0 && result <= left) || (right < 0 && result >= left), {
        .stdout = "";
        .stderr = "integer subtraction overflows";
        .code = 1;
        .files = [];
    });
    result
};

u8(u8, u8, u8) checked_mul_unsigned = fn(left, right, maximum) {
    core.require(right == 0 || left <= core.div_trunc<u8>(maximum, right), {
        .stdout = "";
        .stderr = "integer multiplication overflows";
        .code = 1;
        .files = [];
    });
    core.mul_wrapping<u8>(left, right)
};

i8(i8, i8, i8, i8) checked_mul_signed = fn(left, right, minimum, maximum) {
    core.require(if (left == 0 || right == 0) { true }
        else {
            if (left > 0) {
                if (right > 0) { left <= core.div_trunc<i8>(maximum, right) }
                else { right >= core.div_trunc<i8>(minimum, left) }
            } else {
                if (right > 0) { left >= core.div_trunc<i8>(minimum, right) }
                else { left >= core.div_trunc<i8>(maximum, right) }
            }
        }, {
        .stdout = "";
        .stderr = "integer multiplication overflows";
        .code = 1;
        .files = [];
    });
    core.mul_wrapping<i8>(left, right)
};

u8(u8, u8) checked_div_unsigned = fn(left, right) {
    core.require(right != 0, {
        .stdout = "";
        .stderr = "integer division by zero";
        .code = 1;
        .files = [];
    });
    core.div_trunc<u8>(left, right)
};

i8(i8, i8, i8) checked_div_signed = fn(left, right, minimum) {
    core.require(right != 0, {
        .stdout = "";
        .stderr = "integer division by zero";
        .code = 1;
        .files = [];
    });
    core.require(left != minimum || right != -1, {
        .stdout = "";
        .stderr = "integer division overflows";
        .code = 1;
        .files = [];
    });
    core.div_trunc<i8>(left, right)
};

u8(u8, u8) checked_rem_unsigned = fn(left, right) {
    core.require(right != 0, {
        .stdout = "";
        .stderr = "integer remainder divisor is zero";
        .code = 1;
        .files = [];
    });
    core.rem<u8>(left, right)
};

i8(i8, i8, i8) checked_rem_signed = fn(left, right, minimum) {
    core.require(right != 0, {
        .stdout = "";
        .stderr = "integer remainder divisor is zero";
        .code = 1;
        .files = [];
    });
    if (left == minimum && right == -1) { 0 }
    else { core.rem<i8>(left, right) }
};

u8(u8, u8) wrap_add = fn(left, right) {
    core.add_wrapping<u8>(left, right)
};

u8(u8, u8) wrap_sub = fn(left, right) {
    core.sub_wrapping<u8>(left, right)
};

u8(u8, u8) wrap_mul = fn(left, right) {
    core.mul_wrapping<u8>(left, right)
};

u8(u8, u8) divide_unsigned = fn(left, right) {
    core.div_trunc<u8>(left, right)
};

u8(u8, u8) remainder_unsigned = fn(left, right) {
    core.rem<u8>(left, right)
};

i8(i8, i8, i8) wrap_div_signed = fn(left, right, minimum) {
    if (left == minimum && right == -1) { minimum }
    else { core.div_trunc<i8>(left, right) }
};

i8(i8, i8, i8, i8) sat_div_signed = fn(left, right, minimum, maximum) {
    if (left == minimum && right == -1) { maximum }
    else { core.div_trunc<i8>(left, right) }
};

i8(i8, i8, i8) remainder_signed = fn(left, right, minimum) {
    if (left == minimum && right == -1) { 0 }
    else { core.rem<i8>(left, right) }
};

u8(u8, u8, u8) sat_add_unsigned = fn(left, right, maximum) {
    u8 exact_bits = core.add_wrapping<u8>(left, right);
    if (exact_bits < left) { maximum }
    else { exact_bits }
};

u8(u8, u8) sat_sub_unsigned = fn(left, right) {
    if (left < right) { 0 }
    else { core.sub_wrapping<u8>(left, right) }
};

u8(u8, u8, u8) sat_mul_unsigned = fn(left, right, maximum) {
    if (right != 0 && left > core.div_trunc<u8>(maximum, right)) { maximum }
    else { core.mul_wrapping<u8>(left, right) }
};

i8(i8, i8, i8, i8) sat_add_signed = fn(left, right, minimum, maximum) {
    i8 exact_bits = core.add_wrapping<i8>(left, right);
    if (right > 0 && exact_bits < left) { maximum }
    else { if (right < 0 && exact_bits > left) { minimum } else { exact_bits } }
};

i8(i8, i8, i8, i8) sat_sub_signed = fn(left, right, minimum, maximum) {
    i8 exact_bits = core.sub_wrapping<i8>(left, right);
    if (right < 0 && exact_bits < left) { maximum }
    else { if (right > 0 && exact_bits > left) { minimum } else { exact_bits } }
};

i8(i8, i8, i8, i8) sat_mul_signed = fn(left, right, minimum, maximum) {
    if (left > 0 && right > 0 && left > core.div_trunc<i8>(maximum, right)) { maximum }
    else {
        if (left > 0 && right < 0 && right < core.div_trunc<i8>(minimum, left)) { minimum }
        else {
            if (left < 0 && right > 0 && left < core.div_trunc<i8>(minimum, right)) { minimum }
            else {
                if (left < 0 && right < 0 && left < core.div_trunc<i8>(maximum, right)) { maximum }
                else { core.mul_wrapping<i8>(left, right) }
            }
        }
    }
};
%%end
