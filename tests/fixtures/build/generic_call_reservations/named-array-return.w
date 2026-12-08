%%start
struct Heap {
    *?u8(u64, u64) alloc;
    unit(*?u8) free;
}
u32 alloc_seen = 0;
u32 free_seen = 0;
Heap heap = {
    .alloc = fn(size, alignment) {
        alloc_seen += 1;
        unsafe { core.alloc(size, alignment, core.global_region()) }
    },
    .free = fn(address) {
        free_seen += 1;
        unsafe { core.free(address, core.global_region()); }
    }
};
u8[]() make = fn {
    $heap u8[3] local_bytes;
    local_bytes[1] = 43;
    local_bytes
};
unit() read = fn {
    u8[] returned = make();
    if (returned[1] != 43 || core.array_len(&returned) != 3 || free_seen != 0) {
        core.system_panic();
    };
};
read();
if (alloc_seen != 1 || free_seen != 1) { core.system_panic(); };
%%end
