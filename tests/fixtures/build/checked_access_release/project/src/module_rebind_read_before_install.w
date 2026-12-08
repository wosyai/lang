%%start
u64 count = 3;
u8[count] bytes;
unsafe {
    *?u8 replacement = core.alloc(5, 1);
    if (replacement == null) { core.system_panic(); };
    core.free(&bytes);
    u64 unavailable = core.array_len(&bytes);
    core.rebind(&bytes, replacement, unavailable);
};
if (core.array_len(&bytes) != 5) { core.system_panic(); };
%%end
