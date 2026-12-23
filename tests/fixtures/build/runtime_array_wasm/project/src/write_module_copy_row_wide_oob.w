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
put(4294967296, 9, 1);
%%end
