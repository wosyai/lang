%%start
select_row = overload {
    (u8, u32)(u8) => fn(incoming) { incoming, 123_456 };
    (u8, f64)(u8) => fn(incoming) { incoming, 1.5 };
};
u8 number = 19;
u8 first = 0;
u32 count = 0;
first, count = if (number == 19) { select_row(number) } else { 21, 128 };
if (first != 19 || count != 123_456) { core.system_panic(); };
%%end
