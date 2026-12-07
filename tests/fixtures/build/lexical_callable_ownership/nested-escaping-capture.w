%%start
i32(i32)(i32)(i32) make_first = fn(seed) {
    i32(i32)(i32) middle = fn(offset) {
        i32(i32) inner = fn(value) { seed + offset + value };
        inner
    };
    middle
};
i32(i32)(i32) outer_a = make_first(40);
i32(i32)(i32) outer_b = make_first(50);
i32(i32) reader_a = outer_a(3);
i32(i32) reader_b = outer_a(4);
i32(i32) reader_c = outer_b(5);
if (reader_a(1) != 44 || reader_b(2) != 46 || reader_c(3) != 58) {
    core.system_panic();
};
%%end
