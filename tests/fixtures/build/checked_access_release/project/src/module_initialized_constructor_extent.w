%%start
u8[](u64) make = fn(count) {
    u64 length = count + 2;
    u8[length] values;
    values[0] = 7;
    values[length - 1] = 23;
    if (values[0] != 7) { core.system_panic(); };
    values
};
u8[] bytes = make(3);
if (core.array_len(&bytes) != 5 || bytes[4] != 23) { core.system_panic(); };
%%end
