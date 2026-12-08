%%start
u8(bool) exercise = fn(flag) {
    *?u8 storage;
    if (flag) {
        unsafe { storage = core.alloc(1, 1, core.global_region()); };
    };
    unsafe { *?storage }
};
exercise(false);
%%end
