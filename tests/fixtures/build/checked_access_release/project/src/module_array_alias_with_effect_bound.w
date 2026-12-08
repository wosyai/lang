%%start
u64 initial = 3;
u8[initial] left;
u8[initial] right;
u8[initial] saved;
u8[](u64) make_left = fn(count) {
    unsafe {
        *?u8 next = core.alloc(count, 1);
        if (next == null) { core.system_panic(); };
        core.free(&left);
        core.rebind(&left, next, count);
    };
    if (core.array_len(&left) != count) { core.system_panic(); };
    left[count - 1] = 17;
    u8[count + 1] result;
    result
};
u8[](u64) make_right = fn(count) {
    unsafe {
        *?u8 next = core.alloc(count, 1);
        if (next == null) { core.system_panic(); };
        core.free(&right);
        core.rebind(&right, next, count);
    };
    if (core.array_len(&right) != count) { core.system_panic(); };
    right[count - 1] = 31;
    u8[count + 2] result;
    result
};
u8[](u64) selected = make_left;
bool() choose = fn { false };
if (choose()) { saved = right; } else { saved = left; selected = make_right; };
u8[] bytes = selected(5);
if (core.array_len(&bytes) != 7) { core.system_panic(); };
bytes[7] = 19;
if (bytes[6] != 19) { core.system_panic(); };
if (core.array_len(&saved) != initial) { core.system_panic(); };
%%end
