%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
u64 allocations = 0;
u64 releases = 0;
unit(u64) exercise = fn(count) {
    Heap heap = {
        .alloc = fn(size, alignment) {
            allocations += 1;
            unsafe { core.alloc(size, alignment, core.global_region()) }
        },
        .free = fn(pointer) {
            releases += 1;
            unsafe { core.free(pointer, core.global_region()); };
        },
    };
    $heap u8[count] earlier;
    $heap u8[count] later;
    earlier[0] = 7;
    later[0] = 19;
    earlier = later;
    if (earlier[0] != 19 || allocations != 2 || releases != 1) { core.system_panic(); };
};
exercise(3);
if (releases != 2) { core.system_panic(); };
%%end
