%%start
u8[](u64) short = fn(count) {
    u8[count + 1] values;
    values
};
u8[](u64) long = fn(count) {
    u8[count + 4] values;
    values
};
u8[](u64) saved = short;
bool chosen = false;
if (chosen) { saved = long; };
u8[] first = saved(2);
chosen = true;
if (chosen) { saved = long; };
u8[] second = saved(2);
if (core.array_len(&first) != 3 || core.array_len(&second) != 6) { core.system_panic(); };
first[2] = 13;
second[5] = 17;
if (first[2] != 13 || second[5] != 17) { core.system_panic(); };
%%end
