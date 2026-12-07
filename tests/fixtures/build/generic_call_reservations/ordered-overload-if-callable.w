%%start
select_row = overload {
    (u8, u32)(u8) => fn(incoming) { incoming, 123_456 };
    (u8, f64)(u8) => fn(incoming) { incoming, 1.5 };
};
(u8, u32)(u8) choose = fn(number) {
    u8 first, u32 count = if (number == 19) { select_row(number) } else { 21, 128 };
    first, count
};
u8 selected, u32 amount = choose(19);
u8 alternate, u32 default_count = choose(20);
if (selected != 19 || amount != 123_456 || alternate != 21 || default_count != 128) {
    core.system_panic();
};
%%end
