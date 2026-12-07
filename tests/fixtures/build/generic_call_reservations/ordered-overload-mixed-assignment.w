%%start
select_row = overload {
    (u8, u32)(u8) => fn(incoming) { incoming, 123_456 };
    (u8, f64)(u8) => fn(incoming) { incoming, 1.5 };
};
u8 number = 19;
u8 first = 1;
u32 count = 2;
bool flag = false;
first, count, flag = select_row(number), true;
if (first != 19 || count != 123_456 || !flag) { core.system_panic(); };
%%end
