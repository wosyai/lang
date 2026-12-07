%%start
i32(i32)(i32) make_adder = fn(offset) {
    i32(i32) add = fn(input) { input + offset };
    add
};

i32(i32) double = fn(value) { value * 2 };
i32((i32(i32))) consume_previous = fn(previous) { previous(10) };
i32() selected_owner_lifetime = fn {
    i32(i32) selected = make_adder(20);
    i32 first = selected(consume_previous((selected = double)));
    if (selected(10) != 20) { core.system_panic(); };
    first
};

if (selected_owner_lifetime() != 50) { core.system_panic(); };
i32() swap_and_read_previous = fn {
    i32(i32) a = make_adder(4);
    i32(i32) b = make_adder(9);
    old_a, old_b = (a, b = b, a);
    if (a(1) != 10 || b(1) != 5 || old_a(1) != 5 || old_b(1) != 10) {
        core.system_panic();
    };
    a(0) + b(0)
};
if (swap_and_read_previous() != 13) { core.system_panic(); };
%%end
