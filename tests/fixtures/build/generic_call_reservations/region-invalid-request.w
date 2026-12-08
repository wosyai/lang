%%start
ok = unsafe {
    region = core.global_region();
    *?u8 bad_size = core.alloc(4294967296, 8, region);
    *?u8 bad_align = core.alloc(1, 4294967296, region);
    *?u8 uneven = core.alloc(1, 3, region);
    *?u8 missing = core.alloc(1, 0, region);
    bool valid = bad_size == null && bad_align == null && uneven == null && missing == null;
    core.free(bad_size, region);
    core.free(bad_align, region);
    core.free(uneven, region);
    core.free(missing, region);
    valid
};
if (!ok) { core.system_panic(); };
%%end
