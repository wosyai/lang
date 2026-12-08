%%start
struct Arena { *?u8(u64, u64) alloc; unit() free_all; }
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Holder { u8[] contents; }
*?u8 arena_backing = null;
u64 heap_requests = 0;
u64 heap_releases = 0;
u64 arena_releases = 0;
unit() exercise = fn {
    Arena arena = {
        .alloc = fn(size, align) {
            unsafe {
                arena_backing = core.alloc(size, align, core.global_region());
                arena_backing
            }
        },
        .free_all = fn {
            if (heap_releases != 1) { core.system_panic(); };
            arena_releases += 1;
            unsafe { core.free(arena_backing, core.global_region()); };
            arena_backing = null;
        },
    };
    Heap heap = {
        .alloc = fn(size, align) {
            heap_requests += 1;
            unsafe { core.alloc(size, align, core.global_region()) }
        },
        .free = fn(pointer) {
            heap_releases += 1;
            unsafe { core.free(pointer, core.global_region()); };
        },
    };
    $arena Holder packet = { $heap .contents = [7, 11] };
    Arena relocated = arena;
    if (packet.contents[1] != 11 || heap_requests != 1 || heap_releases != 0) {
        core.system_panic();
    };
    core.free_all(relocated);
};
exercise();
if (heap_releases != 1 || arena_releases != 1 || arena_backing != null) { core.system_panic(); };
%%end
