%%start
u8[](u64) short = fn(count) {
    u8[count + 1] values;
    values
};
u8[](u64) long = fn(count) {
    u8[count + 4] values;
    values
};
u8[](bool, u64) select = fn(choice, requested) {
    u64 size = requested + 2;
    if (choice) { short(size) } else { long(size) }
};
u8[] first = select(true, 2);
u8[] second = select(false, 2);
if (core.array_len(&first) != 5 || core.array_len(&second) != 8) { core.system_panic(); };
first[4] = 19;
second[8] = 26;
if (first[4] != 19 || second[7] != 26) { core.system_panic(); };
%%end
