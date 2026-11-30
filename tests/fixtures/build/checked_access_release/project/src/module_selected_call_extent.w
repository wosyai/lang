%%start
u8[](u64) short = fn(count) {
    u8[count + 1] values;
    values
};
u8[](u64) long = fn(count) {
    u8[count + 4] values;
    values
};
u8[](bool, u64) select = fn(chosen, count) {
    if (chosen) { short(count) } else { long(count) }
};
u8[] first = select(true, 2);
u8[] second = select(false, 2);
if (core.array_len(&first) != 3 || core.array_len(&second) != 6) { core.system_panic(); };
first[2] = 11;
second[5] = 23;
if (first[2] != 11 || second[5] != 23) { core.system_panic(); };
%%end
