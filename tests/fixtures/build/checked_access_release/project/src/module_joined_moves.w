%%start
u64 short_count = 3;
u64 long_count = 5;
u8[short_count] left;
u8[short_count] right;
u8[long_count] alternate;
right[2] = 11;
alternate[4] = 13;
bool chosen = true;
if (chosen) {
    if (core.array_len(&right) == 3) {
        right, alternate = alternate, right;
        left = right;
    } else {
        left = right;
    };
} else {
    left = right;
};
if (core.array_len(&left) != 5 || left[4] != 13) { core.system_panic(); };
if (core.array_len(&alternate) != 3 || alternate[2] != 11) { core.system_panic(); };
u8[short_count] next;
u8[long_count] source;
source[4] = 19;
chosen = false;
if (chosen) {
    next = source;
} else {
    next = source;
};
if (core.array_len(&next) != 5 || next[4] != 19) { core.system_panic(); };
%%end
