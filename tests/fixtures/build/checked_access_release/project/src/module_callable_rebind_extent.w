%%start
u64 capacity = 5;
u8[capacity] bytes;
bytes[2] = 31;
unit(u64) resize = fn(count) {
    unsafe { core.rebind(&bytes, core.pointer_cast<*?u8>(&?bytes), count); };
};
resize(3);
if (core.array_len(&bytes) != 3 || bytes[2] != 31) { core.system_panic(); };
%%end
