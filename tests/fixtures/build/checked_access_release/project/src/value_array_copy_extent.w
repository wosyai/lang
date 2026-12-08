%%start
u64(u64) observe = fn(index) {
    u64[3] original = [7, 8, 9];
    u64[3] copied = original;
    copied[index] = 29;
    core.array_len(&copied) + original[index] + copied[index]
};
if (observe(2) != 41) { core.system_panic(); };
%%end
