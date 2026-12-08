%%start
u64 count = 3;
u8[count] bytes;
unsafe {
    *?u8 replacement = core.alloc(5, 1);
    if (replacement == null) { core.system_panic(); };
    core.free(&bytes);
    u64 new_count = count + 2;
    core.rebind(&bytes, replacement, new_count);
};
if (core.array_len(&bytes) != 5) { core.system_panic(); };
bytes[4] = 19;
if (bytes[4] != 19) { core.system_panic(); };
%%end
