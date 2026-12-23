%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] rows; }
Slot[] slots = [];
unit(u64) install = fn(size) {
    Slot[size] source;
    Buffer next = { .rows = source; };
    slots = next.rows;
};
unit(u64, i32, i32) put = fn(i, key, tag) {
    slots[i] = { .key = key; .tag = tag; };
};
install(3);
put(0, 3, 4);
put(1, 5, 6);
put(2, 7, 8);
put(1, 9, 1);
if (slots[0].key != 3 || slots[0].tag != 4 || slots[1].key != 9 || slots[1].tag != 1 || slots[2].key != 7 || slots[2].tag != 8) { core.system_panic(); };
install(5);
put(4, 11, 12);
if (slots[4].key != 11 || slots[4].tag != 12) { core.system_panic(); };
%%end
