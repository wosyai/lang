%%start
bool() exercise = fn {
    *?u8 storage;
    unsafe {
        *?u8 previous = (storage = core.alloc(1, 1, core.global_region()));
        core.free(storage, core.global_region());
        previous == null
    }
};
exercise();
%%end
