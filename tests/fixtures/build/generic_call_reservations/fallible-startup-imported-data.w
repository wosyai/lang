%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
Heap works = {
    .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } },
    .free = fn(address) { unsafe { core.free(address, core.global_region()); } },
};
$works u8[] bytes =? [7, 11];
%%end
