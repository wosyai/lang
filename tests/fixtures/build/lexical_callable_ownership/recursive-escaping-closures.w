%%start
i32(i32)(i32) make_countdown = fn(base) {
    i32(i32) countdown = fn(remaining) {
        if (remaining == 0) { base } else { countdown(remaining - 1) }
    };
    countdown
};

i32() use_twice = fn {
    i32(i32) a = make_countdown(9);
    i32(i32) b = make_countdown(42);
    i32(i32) a_copy = a;
    if (a(2) != 9 || b(5) != 42 || a_copy(7) != 9) {
        core.system_panic();
    };
    a(3) + b(4)
};

if (use_twice() != 51 || use_twice() != 51) {
    core.system_panic();
};
%%end
