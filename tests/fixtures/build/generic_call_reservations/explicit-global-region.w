%%start
core.Region(core.Region) keep_region = fn(domain) { domain };
*?u8(core.Region, u64, u64) allocate_in = fn(domain, size, alignment) {
    unsafe { core.alloc(size, alignment, domain) }
};
core.Region region = keep_region(core.global_region());
u64 value_size = core.size_of<i32>();
u64 value_alignment = core.align_of<i32>();
i32 result = unsafe {
    *?u8 bytes = allocate_in(region, value_size, value_alignment);
    *?i32 address = core.pointer_cast<*?i32>(bytes);
    core.store<i32>(address, 73);
    i32 value = core.load<i32>(address);
    core.free(bytes, region);
    core.free(null, region);
    value
};
if (result != 73) { core.system_panic(); };
%%end
