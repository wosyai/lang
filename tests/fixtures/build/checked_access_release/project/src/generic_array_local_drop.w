%%start
generic T;
u64(T,u64) measure = fn(value,count) {
    T[count] owned;
    owned[0] = value;
    core.array_len(&owned)
};
if (measure<u8>(7,3) != 3 || measure<u64>(9,5) != 5) { core.system_panic(); };
%%end
