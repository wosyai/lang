%%start
(u64()[])(u64) generate = fn(length) {
    u64 calls = 0;
    u64()[] values = [fn(index) {
        if (index != calls) { core.system_panic(); };
        calls += 1;
        fn() { index }
    }; length];
    if (calls != length) { core.system_panic(); };
    values
};
u64()[] empty = generate(0);
u64()[] first = generate(3);
u64()[] second = generate(2);
if (core.array_len(&empty) != 0 || core.array_len(&first) != 3 || core.array_len(&second) != 2) {
    core.system_panic();
};
if (first[2]() != 2 || second[1]() != 1 || first[0]() != 0) {
    core.system_panic();
};
%%end
