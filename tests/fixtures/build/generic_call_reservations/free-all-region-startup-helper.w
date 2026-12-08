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
Arena retired, u8[] bytes = build();
if (bytes[1] != 11 || releases != 0) { core.system_panic(); };
unit() retire_selected = fn {
    if (bytes[1] != 11) { core.system_panic(); };
    core.free_all(retired);
};
unit() retire_through_module_helper = fn { retire_selected(); };
retire_through_module_helper();
if (requests != 1 || releases != 1 || region_backing != null) { core.system_panic(); };
%%end
