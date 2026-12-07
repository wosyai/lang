%%start
unit() verify = fn {
    u64 phase = 0;
    u64 calls = 0;
    u64()(u64)() make_factory = fn {
        if (phase != 0) { core.system_panic(); };
        phase = 1;
        u64()(u64) factory = fn(index) {
            if (phase != 2 || index != calls) { core.system_panic(); };
            calls += 1;
            fn() { index }
        };
        factory
    };
    u64() count = fn {
        if (phase != 1) { core.system_panic(); };
        phase = 2;
        5
    };
    u64()[] results = [make_factory(); count()];
    if (phase != 2 || calls != 5 || core.array_len(&results) != 5) { core.system_panic(); };
    if (results[4]() != 4 || results[0]() != 0 || results[3]() != 3) { core.system_panic(); };
};
verify();
%%end
