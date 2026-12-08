%%start
u64 short_count = 3;
u64 long_count = 5;
u8[short_count] left;
u8[long_count] right;
left[2] = 11;
right[4] = 13;
bool chosen = false;
if (chosen) { left, right = right, left; };
if (core.array_len(&left) != 3 || core.array_len(&right) != 5) { core.system_panic(); };
chosen = true;
if (chosen) {
    if (core.array_len(&left) == 3) { left, right = right, left; };
};
if (core.array_len(&left) != 5 || core.array_len(&right) != 3) { core.system_panic(); };
if (left[4] != 13 || right[2] != 11) { core.system_panic(); };
%%end
