%%start
u64 short_count = 3;
u64 long_count = 5;
u8[short_count] target;
u8[short_count] short;
u8[long_count] long;
short[2] = 7;
long[4] = 11;
bool chosen = true;
if (chosen) {
    target = long;
} else {
    target = short;
};
if (core.array_len(&target) != 5 || target[4] != 11) { core.system_panic(); };
u8[long_count] another;
u8[short_count] replacement;
replacement[2] = 13;
chosen = false;
if (chosen) { another = replacement; };
if (core.array_len(&another) != 5) { core.system_panic(); };
u8[short_count] short_next;
u8[long_count] long_next;
short_next[2] = 17;
if (chosen) {
    target = long_next;
} else {
    target = short_next;
};
if (core.array_len(&target) != 3 || target[2] != 17) { core.system_panic(); };
%%end
