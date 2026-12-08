%%start
*?u8 storage;
*?u8 alias;
unsafe {
    storage = core.alloc(1, 1, core.global_region());
    alias = storage;
    *?alias = 27;
    if (*?storage != 27) { core.system_panic(); };
    core.free(storage, core.global_region());
};
%%end
