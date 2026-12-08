%%start
u8[](u64) create = fn(count) {
    u8[count + 2] values;
    values
};
u8[](u64) relay = fn(count) { create(count + 1) };
u8[](u64) wrap = fn(count) { relay(count + 1) };
u8[] bytes = wrap(3);
if (core.array_len(&bytes) != 7) { core.system_panic(); };
bytes[6] = 27;
if (bytes[6] != 27) { core.system_panic(); };
%%end
