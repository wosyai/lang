%%start
i32(i32)(i32) make_adjuster = fn(offset) {
    if (offset > 0) {
        i32(i32) add = fn(input) { input + offset };
        add
    } else {
        i32(i32) subtract = fn(input) { input - offset };
        subtract
    }
};

i32() check_branches = fn {
    i32(i32) positive = make_adjuster(4);
    i32(i32) negative = make_adjuster(-8);
    if (positive(5) != 9 || negative(4) != 12) { core.system_panic(); };
    positive(0) + negative(0)
};

if (check_branches() != 12 || check_branches() != 12) { core.system_panic(); };
%%end
