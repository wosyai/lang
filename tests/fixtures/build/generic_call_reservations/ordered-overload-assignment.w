%%start
select_row = overload {
    (u8, u32)(u8) => fn(incoming) { incoming, 123_456 };
    (u8, f64)(u8) => fn(incoming) { incoming, 1.5 };
};
u8 number = 19;
u8 first = 1;
u32 count = 2;
first, count = select_row(number);
if (first != 19 || count != 123_456) { core.system_panic(); };
%%end
