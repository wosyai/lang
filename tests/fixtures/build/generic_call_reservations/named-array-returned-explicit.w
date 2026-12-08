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
unit() observe = fn {
    u8[] first = make(12);
    u8[] second = make(32);
    if (first[1] != 5 || second[1] != 5 || released != 0) { core.system_panic(); };
    core.free(&first);
    if (released != 15) { core.system_panic(); };
};
observe();
if (released != 1535) { core.system_panic(); };
%%end
