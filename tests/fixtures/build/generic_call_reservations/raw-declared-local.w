%%start
u8() exercise = fn {
    *?u8 storage;
    unsafe {
        storage = core.alloc(1, 1, core.global_region());
        *?storage = 27;
        u8 result = *?storage;
        core.free(storage, core.global_region());
        result
    }
};
if (exercise() != 27) { core.system_panic(); };
%%end
