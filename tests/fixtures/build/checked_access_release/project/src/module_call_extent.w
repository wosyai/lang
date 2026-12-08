%%start
u64 calls = 0;
u64() requested = fn {
    calls = calls + 1;
    calls + 2
};
u8[](u64) create = fn(count) {
    u8[count] values;
    values
};
u8[] bytes = create(requested());
if (core.array_len(&bytes) != 3 || calls != 1) { core.system_panic(); };
bytes[2] = 17;
if (bytes[2] != 17) { core.system_panic(); };
%%end
