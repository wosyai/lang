%%start
struct Heap {
    *?u8(u64, u64) alloc;
    unit(*?u8) free;
}
u32 releases = 0;
Heap heap = {
    .alloc = fn(size, alignment) { unsafe { core.alloc(size, alignment, core.global_region()) } },
    .free = fn(address) {
        releases += 1;
        unsafe { core.free(address, core.global_region()); }
    }
};
unit() exercise = fn {
    $heap u8[2] bytes;
    bytes[0] = 17;
    if (bytes[0] != 17) { core.system_panic(); };
    core.free(&bytes);
};
exercise();
if (releases != 1) { core.system_panic(); };
%%end
