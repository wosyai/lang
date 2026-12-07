%%start
u64 calls = 0;
u64(u64) build = fn(index) {
    calls += 1;
    index + 8
};
u64[2] values = [build; if (!false && true) { 2 } else { 3 }];
if (calls != 2 || core.array_len(&values) != 2 || values[1] != 9) {
    core.system_panic();
};
%%end
