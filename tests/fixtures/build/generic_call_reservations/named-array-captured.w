%%start
struct Heap {
    *?u8(u64, u64) alloc;
    unit(*?u8) free;
}
u32 released = 0;
u32(u32) echo = fn(value) { value + 2 };
u8[](u32) make = fn(seed) {
    u32 captured = echo(seed);
    Heap heap = {
        .alloc = fn(size, alignment) { unsafe { core.alloc(size, alignment, core.global_region()) } },
        .free = fn(address) {
            captured += 1;
            released = released * 100 + captured;
            unsafe { core.free(address, core.global_region()); }
        }
    };
    $heap u8[2] result;
    result[1] = 5;
    result
};
u8[](u32) relay = fn(seed) {
    u8[] forwarded = make(seed);
    forwarded
};
unit(u32, u32) observe = fn(seed, prior_releases) {
    u8[] values = relay(seed);
    if (values[1] != 5 || released != prior_releases) { core.system_panic(); };
};
observe(12, 0);
if (released != 15) { core.system_panic(); };
observe(32, 15);
if (released != 1535) { core.system_panic(); };
%%end
