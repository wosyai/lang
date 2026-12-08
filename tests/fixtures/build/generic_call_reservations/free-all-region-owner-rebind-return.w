%%start
struct Arena {
    *?u8(u64, u64) alloc;
    unit() free_all;
}
*?u8 region_backing = null;
u64 requests = 0;
u64 releases = 0;
(Arena, u8[])() build = fn {
    Arena arena = {
        .alloc = fn(size, align) {
            unsafe {
                if (requests != 0) {
                    core.system_panic();
                };
                requests += 1;
                region_backing = core.alloc(size, align, core.global_region());
                region_backing
            }
        },
        .free_all = fn {
            releases += 1;
            unsafe { core.free(region_backing, core.global_region()); };
            region_backing = null;
        },
    };
    $arena u8[] bytes = [7, 11];
    arena, bytes
};
(Arena, u8[])() relay = fn {
   Arena owned, u8[] data = build();
   Arena renamed = owned;
   renamed, data
};
Arena retired, u8[] bytes = relay();
if (bytes[1] != 11 || releases != 0) { core.system_panic(); };
core.free_all(retired);
if (requests != 1 || releases != 1 || region_backing != null) { core.system_panic(); };
%%end
