%%start
select_row = overload {
    (u8, u32)(u8) => fn(incoming) { incoming, 123_456 };
    (u8, f64)(u8) => fn(incoming) { incoming, 1.5 };
};
(u8, f64)(u8) choose_fraction = fn(seed) { select_row(seed) };
u8 number = 19;
u8 first, u32 count = select_row(number);
u8 second, f64 fraction = choose_fraction(number);
if (first != 19 || second != 19 || count != 123_456 || fraction != 1.5) {
    core.system_panic();
};
%%end
