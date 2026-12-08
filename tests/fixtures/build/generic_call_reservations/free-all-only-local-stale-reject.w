%%start
struct Arena {
    *?u8(u64, u64) alloc;
    unit() free_all;
}
*?u8 region_backing = null;
u64 requests = 0;
u64 releases = 0;
unit(bool) exercise = fn(left) {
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
        },
    };
    $arena u8[] bytes = [7, 11];
    if (left) {
        if (bytes[0] != 7) { core.system_panic(); };
        core.free_all(arena); if (bytes[0] != 7) { core.system_panic(); };
    } else {
        if (bytes[1] != 11) { core.system_panic(); };
        core.free_all(arena); if (bytes[0] != 7) { core.system_panic(); };
    };
};
exercise(true);
if (requests != 1 || releases != 1) { core.system_panic(); };
%%end
