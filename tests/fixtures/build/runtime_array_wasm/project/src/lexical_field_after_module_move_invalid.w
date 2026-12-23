%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] rows; }
Slot[] slots = [];
unit(u64) install = fn(size) {
    Slot[size] source;
    Buffer next = { .rows = source; };
    slots = next.rows;
    Slot after = next.rows[0];
    if (after.key != 0) { core.system_panic(); };
};
install(3);
%%end
