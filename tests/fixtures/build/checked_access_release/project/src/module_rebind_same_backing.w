%%start
u64 original_count = 5;
u8[original_count] bytes;
bytes[2] = 11;
bytes[4] = 17;
unsafe {
    core.rebind(&bytes, core.pointer_cast<*?u8>(&?bytes), 3);
};
if (core.array_len(&bytes) != 3 || bytes[2] != 11) { core.system_panic(); };
unsafe {
    core.rebind(&bytes, core.pointer_cast<*?u8>(&?bytes), original_count);
};
if (core.array_len(&bytes) != 5 || bytes[4] != 17) { core.system_panic(); };
%%end
