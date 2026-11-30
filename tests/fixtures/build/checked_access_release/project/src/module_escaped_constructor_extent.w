%%start
u8[](u64) create = fn(count) {
    u8[count + 2] values;
    values
};
u8[](u64) saved = create;
u8[] bytes = saved(3);
if (core.array_len(&bytes) != 5) { core.system_panic(); };
bytes[4] = 31;
if (bytes[4] != 31) { core.system_panic(); };
%%end
