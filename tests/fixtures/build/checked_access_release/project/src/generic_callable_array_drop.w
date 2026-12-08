%%start
generic T;
u64(T,u64) measure = fn(value,count) {
    value;
    u64[count] owned;
    owned[0] = 29;
    core.array_len(&owned)
};
if (measure<u8>(7,3) != 3 || measure<u64>(9,5) != 5) { core.system_panic(); };
%%end
