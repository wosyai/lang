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
replace(false, 6);
if (core.array_len(&left) != 3 || core.array_len(&right) != 6) { core.system_panic(); };
replace(true, 4);
if (core.array_len(&left) != 4 || core.array_len(&right) != 6) { core.system_panic(); };
left[3] = 11;
right[5] = 9;
if (left[3] != 11 || right[5] != 9) { core.system_panic(); };
%%end
