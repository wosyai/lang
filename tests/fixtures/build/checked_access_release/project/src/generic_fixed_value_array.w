%%start
generic T;
T(T) echo = fn(value) { value };
u64(u64) use_array = fn(index) {
    u64[3] original = [7,8,9];
    u64[3] copy = echo<u64[3]>(original);
    copy[index] = 29;
    core.array_len(&copy) + original[index] + copy[index]
};
if (use_array(2) != 41) { core.system_panic(); };
%%end
