%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] rows; }
Slot[] slots = [];
unit(u64) install = fn(size) {
    Slot[size] source;
    Buffer next = { .rows = source; };
    slots = next.rows;
};
unit() wipe = fn { slots = []; };
install(3);
if (core.array_len(&slots) != 3) { core.system_panic(); };
install(5);
if (core.array_len(&slots) != 5) { core.system_panic(); };
wipe();
if (core.array_len(&slots) != 0) { core.system_panic(); };
%%end
