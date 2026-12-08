%%start
struct Heap {
    *?u8(u64, u64) alloc;
    unit(*?u8) free;
}
u32 alloc_left = 0;
u32 freed_left = 0;
u32 alloc_right = 0;
u32 freed_right = 0;
Heap origin = {
    .alloc = fn(size, alignment) {
        if (size != 3 || alignment != 1) { core.system_panic(); };
        alloc_left += 1;
        unsafe { core.alloc(size, alignment, core.global_region()) }
    },
    .free = fn(address) {
        freed_left += 1;
        unsafe { core.free(address, core.global_region()); }
    }
};
Heap other = {
    .alloc = fn(size, alignment) {
        alloc_right += 1;
        unsafe { core.alloc(size, alignment, core.global_region()) }
    },
    .free = fn(address) {
        freed_right += 1;
        unsafe { core.free(address, core.global_region()); }
    }
};
unit() exercise = fn {
    $origin u8[3] first;
    first[2] = 9;
    if (first[2] != 9 || core.array_len(&first) != 3) { core.system_panic(); };
    $other u8[2] second;
    second[0] = 26;
    if (second[0] != 26 || alloc_left != 1 || alloc_right != 1 || freed_left != 0 || freed_right != 0) {
        core.system_panic();
    };
};
exercise();
if (freed_left != 1 || freed_right != 1) { core.system_panic(); };
%%end
