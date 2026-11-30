%%start
u64 count = 3;
u8[count] bytes;
unsafe {
    *?u8 original = core.pointer_cast<*?u8>(&?bytes);
    *?u8 replacement = core.alloc(5, 1);
    if (replacement == null) { core.system_panic(); };
    core.free(original);
    core.invalidate(&bytes);
    core.rebind(&bytes, replacement, 5);
};
if (core.array_len(&bytes) != 5) { core.system_panic(); };
bytes[4] = 41;
if (bytes[4] != 41) { core.system_panic(); };
%%end
