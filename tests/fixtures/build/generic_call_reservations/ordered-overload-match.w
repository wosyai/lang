%%start
enum Choice { use_row; use_fallback; }
select_row = overload {
    (u8, u32)(u8) => fn(incoming) { incoming, 123_456 };
    (u8, f64)(u8) => fn(incoming) { incoming, 1.5 };
};
Choice selector = Choice::use_row;
u8 number = 19;
u8 first, u32 count = match (selector) {
    use_row { select_row(number) }
    use_fallback { 21, 128 }
};
if (first != 19 || count != 123_456) { core.system_panic(); };
%%end
