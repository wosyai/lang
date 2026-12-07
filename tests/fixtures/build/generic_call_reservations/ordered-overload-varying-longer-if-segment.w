%%start
select_row = overload {
    (u8, u32)(u8) => fn(incoming) { incoming, 123_456 };
    (u8, f64, u8)(u8) => fn(incoming) { incoming, 1.5, 42 };
};
u8 number = 19;
u8 first = 0;
f64 ratio = 0.0;
u8 code = 0;
u8 marker = 0;
first, ratio, code, marker = if (number == 19) {
    select_row(number), 7
} else {
    21, 3.0, 9, 8
};
if (first != 19 || ratio != 1.5 || code != 42 || marker != 7) { core.system_panic(); };
%%end
