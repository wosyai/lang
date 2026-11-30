%%start
u64 initial = 3;
u8[initial] left;
u8[initial] right;
unit(bool, u64) replace = fn(choose, count) {
    unsafe {
        *?u8 next = core.alloc(count, 1);
        if (next == null) { core.system_panic(); };
        if (choose) {
            core.free(&left);
            core.rebind(&left, next, count);
        } else {
            core.free(&right);
            core.rebind(&right, next, count);
        };
    };
};
u8[initial] other;
other = right;
unit(bool, u64) selected = replace;
selected(false, 4);
if (core.array_len(&left) != 4 || core.array_len(&other) != 3) { core.system_panic(); };
%%end
