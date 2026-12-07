%%start
i32(i32)(i32) make_adder = fn(offset) {
    i32(i32) add = fn(input) { input + offset };
    add
};

i32() one_factory_test = fn {
    i32(i32) first = make_adder(4);
    i32(i32) second = make_adder(9);
    i32(i32) alias = first;
    if (first(5) != 9 || second(5) != 14 || alias(7) != 11) {
        core.system_panic();
    };
    first(-1) + second(1)
};

if (one_factory_test() != 13 || one_factory_test() != 13) {
    core.system_panic();
};
%%end
