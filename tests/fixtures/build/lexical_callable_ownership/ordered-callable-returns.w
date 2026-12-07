%%start
i32(i32)(i32) make_adder = fn(offset) {
    i32(i32) add = fn(input) { input + offset };
    add
};
i32(i32) double = fn(value) { value * 2 };
((i32(i32)), (i32(i32)))() split_previous = fn {
    i32(i32) selected = make_adder(20);
    selected, (selected = double)
};
before, previous = split_previous();
if (before(10) != 30 || previous(3) != 23) { core.system_panic(); };
%%end
