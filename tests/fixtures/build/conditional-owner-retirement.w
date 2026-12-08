%%start
unit(*u8, *u8, bool) retire_once = fn(left, right, choose) {
    if (choose) {
        core.free(left);
    } else {
        core.free(right);
    };
};
unit(u64, bool) prepare_value = fn(count, choose) {
    u8[count] values;
    values[0] = 7;
    *u8 view = &values[0];
    retire_once(view, view, choose);
};
unit(*u8, *u8, bool, bool) retire_tree = fn(left, right, first, second) {
    if (first) {
        if (second) { core.free(left); } else { core.free(right); };
    } else {
        if (second) { core.free(right); } else { core.free(left); };
    };
};
unit(u64, bool, bool) prepare_tree = fn(count, first, second) {
    u8[count] values;
    values[0] = 7;
    *u8 view = &values[0];
    retire_tree(view, view, first, second);
};
prepare_value(2, true);
prepare_value(2, false);
prepare_tree(2, true, true);
prepare_tree(2, true, false);
prepare_tree(2, false, true);
prepare_tree(2, false, false);
unit(*u8, *u8) retire_by_read = fn(left, right) {
    if (*left == 7) { core.free(right); } else { core.free(left); };
};
unit(u64, u8) prepare_read = fn(count, value) {
    u8[count] values;
    values[0] = value;
    *u8 view = &values[0];
    retire_by_read(view, view);
};
prepare_read(2, 7);
prepare_read(2, 11);
unit(*u8, *u8, bool) retire_with_samples = fn(left, right, first) {
    u8 sample = *left;
    if (first) {
        u8 branch_sample = *right;
        if (sample == branch_sample) { core.free(right); } else { core.free(left); };
    } else {
        if (sample == 7) { core.free(left); } else { core.free(right); };
    };
};
unit(u64, u8, bool) prepare_samples = fn(count, value, first) {
    u8[count] values;
    values[0] = value;
    *u8 view = &values[0];
    retire_with_samples(view, view, first);
};
prepare_samples(2, 7, true);
prepare_samples(2, 7, false);
prepare_samples(2, 11, false);
%%end
