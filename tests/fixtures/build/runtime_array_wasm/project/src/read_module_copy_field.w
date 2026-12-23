%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] rows; }
Slot[] slots = [];
unit(u64) install = fn(size) {
    Slot[size] source;
    Buffer next = { .rows = source; };
    slots = next.rows;
};
i32(u64) read_tag = fn(i) { slots[i].tag };
i32(u64) snapshot_tag = fn(i) { Slot copy = slots[i]; copy.tag };
install(2);
i32 initial = slots[0].key;
i32 from_callable = read_tag(1);
i32 from_copy = snapshot_tag(1);
%%end
