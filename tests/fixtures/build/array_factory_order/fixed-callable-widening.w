%%start
unit() verify = fn {
    u64 calls = 0;
    u64()(u64) factory = fn(index) {
        calls += 1;
        fn() { index }
    };
    u64()[] widened = [factory; (1 << 2) - 1];
    if (calls != 3 || core.array_len(&widened) != 3) { core.system_panic(); };
    u64() selected = widened[2];
    if (widened[0]() != 0 || widened[1]() != 1 || selected() != 2) { core.system_panic(); };
};
verify();
%%end
