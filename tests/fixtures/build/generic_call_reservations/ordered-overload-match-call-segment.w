%%start
enum Choice { use_row; use_fallback; }
select_row = overload {
    (u8, u32)(u8) => fn(incoming) { incoming, 123_456 };
    (u8, f64)(u8) => fn(incoming) { incoming, 1.5 };
};
u8 number = 19;
u8 first = 0;
u32 count = 0;
u8 marker = 0;
Choice selector = Choice::use_row;
first, count, marker = match (selector) {
    use_row { select_row(number), 7 }
    use_fallback { 21, 128, 8 }
};
if (first != 19 || count != 123_456 || marker != 7) { core.system_panic(); };
%%end
