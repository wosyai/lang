%%start
u64 evaluations = 0;
u64(u64) adjust = fn(requested) {
    evaluations = evaluations + 1;
    requested + 2
};
u8[](u64) create = fn(requested) {
    u8[adjust(requested)] values;
    values
};
u8[] bytes = create(3);
u8[] unobserved = create(2);
if (core.array_len(&bytes) != 5 || evaluations != 2) { core.system_panic(); };
bytes[4] = 31;
if (bytes[4] != 31) { core.system_panic(); };
%%end
