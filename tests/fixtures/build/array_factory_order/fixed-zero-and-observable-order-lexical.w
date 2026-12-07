%%start
unit() verify = fn {
    u64 calls = 0;
    u64(u64) build = fn(_) {
        calls += 1;
        calls
    };
    u64[0] empty = [build; 0];
    if (calls != 0 || core.array_len(&empty) != 0) { core.system_panic(); };
    u64[4] values = [build; 4];
    if (calls != 4 || values[0] != 1 || values[1] != 2 || values[2] != 3 || values[3] != 4) {
        core.system_panic();
    };
};
verify();
%%end
