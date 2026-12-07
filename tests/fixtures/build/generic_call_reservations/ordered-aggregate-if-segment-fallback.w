%%start
struct Cargo { u32 id; }
(u8, Cargo)(u8) select_row = fn(incoming) {
    Cargo selected = { .id = 123_456, };
    incoming, selected
};
u8 number = 20;
u8 first = 0;
Cargo item = { .id = 0 };
u8 marker = 0;
first, item, marker = if (number == 19) {
    select_row(number), 7
} else {
    21, { .id = 128 }, 8
};
if (first != 21 || item.id != 128 || marker != 8) { core.system_panic(); };
%%end
