%%start
u8(bool) exercise = fn(flag) {
    *?u8 storage;
    *?u8 alias;
    unsafe {
        if (flag) {
            storage = core.alloc(1, 1, core.global_region());
        } else {
            storage = core.alloc(2, 1, core.global_region());
        };
        alias = storage;
        alias[0] = 41;
        u8 value = *?storage;
        core.free(storage, core.global_region());
        value
    }
};
if (exercise(true) != 41 || exercise(false) != 41) { core.system_panic(); };
%%end
