%%start
struct Heap {
    *?u8(u64, u64) alloc;
    unit(*?u8) free;
}
u32 allocated_left = 0;
u32 released_left = 0;
u32 allocated_right = 0;
u32 released_right = 0;
Heap left = {
    .alloc = fn(size, align) {
        allocated_left += 1;
        unsafe { core.alloc(size, align, core.global_region()) }
    },
    .free = fn(address) {
        released_left += 1;
        unsafe { core.free(address, core.global_region()); }
    }
};
Heap right = {
    .alloc = fn(size, align) {
        allocated_right += 1;
        unsafe { core.alloc(size, align, core.global_region()) }
    },
    .free = fn(address) {
        released_right += 1;
        unsafe { core.free(address, core.global_region()); }
    }
};
unit(bool) exercise = fn(flag) {
    $left u8[] from_literal = [2, 5];
    $left u8[] from_factory = [fn(_) { 9 }; 2];
    u8[2] fixed = [7, 11];
    $left u8[] from_fixed = fixed;
    $left u8[] from_if = if (flag) { [13, 15] } else { [17, 19] };
    $right u8[] moved = from_literal;
    u8 expected = if (flag) { 15 } else { 19 };
    if (moved[1] != 5 || from_factory[1] != 9 || from_fixed[1] != 11 ||
        from_if[1] != expected || allocated_right != 0 || released_right != 0) {
        core.system_panic();
    };
};
exercise(true);
exercise(false);
if (allocated_left != 8 || released_left != 8 || allocated_right != 0 || released_right != 0) { core.system_panic(); };
%%end
