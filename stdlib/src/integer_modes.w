%%start
generic T;
T(T, T) wrap_add = fn(left, right) {
    core.add_wrapping<T>(left, right)
};

generic T;
T(T, T) wrap_sub = fn(left, right) {
    core.sub_wrapping<T>(left, right)
};

generic T;
T(T, T) wrap_mul = fn(left, right) {
    core.mul_wrapping<T>(left, right)
};

generic T;
T(T, T) divide_unsigned = fn(left, right) {
    core.div_trunc<T>(left, right)
};

generic T;
T(T, T) remainder_unsigned = fn(left, right) {
    core.rem<T>(left, right)
};

generic T;
T(T, T, T) wrap_div_signed = fn(left, right, minimum) {
    if (left == minimum && right == -1) { minimum }
    else { core.div_trunc<T>(left, right) }
};

generic T;
T(T, T, T, T) sat_div_signed = fn(left, right, minimum, maximum) {
    if (left == minimum && right == -1) { maximum }
    else { core.div_trunc<T>(left, right) }
};

generic T;
T(T, T, T) remainder_signed = fn(left, right, minimum) {
    if (left == minimum && right == -1) { 0 }
    else { core.rem<T>(left, right) }
};

generic T;
T(T, T, T) sat_add_unsigned = fn(left, right, maximum) {
    T exact_bits = core.add_wrapping<T>(left, right);
    if (exact_bits < left) { maximum }
    else { exact_bits }
};

generic T;
T(T, T) sat_sub_unsigned = fn(left, right) {
    if (left < right) { 0 }
    else { core.sub_wrapping<T>(left, right) }
};

generic T;
T(T, T, T) sat_mul_unsigned = fn(left, right, maximum) {
    if (right != 0 && left > core.div_trunc<T>(maximum, right)) { maximum }
    else { core.mul_wrapping<T>(left, right) }
};

generic T;
T(T, T, T, T) sat_add_signed = fn(left, right, minimum, maximum) {
    T exact_bits = core.add_wrapping<T>(left, right);
    if (right > 0 && exact_bits < left) { maximum }
    else { if (right < 0 && exact_bits > left) { minimum } else { exact_bits } }
};

generic T;
T(T, T, T, T) sat_sub_signed = fn(left, right, minimum, maximum) {
    T exact_bits = core.sub_wrapping<T>(left, right);
    if (right < 0 && exact_bits < left) { maximum }
    else { if (right > 0 && exact_bits > left) { minimum } else { exact_bits } }
};

generic T;
T(T, T, T, T) sat_mul_signed = fn(left, right, minimum, maximum) {
    if (left > 0 && right > 0 && left > core.div_trunc<T>(maximum, right)) { maximum }
    else {
        if (left > 0 && right < 0 && right < core.div_trunc<T>(minimum, left)) { minimum }
        else {
            if (left < 0 && right > 0 && left < core.div_trunc<T>(minimum, right)) { minimum }
            else {
                if (left < 0 && right < 0 && left < core.div_trunc<T>(maximum, right)) { maximum }
                else { core.mul_wrapping<T>(left, right) }
            }
        }
    }
};
%%end
