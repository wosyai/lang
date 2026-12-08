%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
u32 writes = 0;
Heap empty = { .alloc = fn(_, _) { null }, .free = fn(_) { core.system_panic(); } };
u8(u64) value = fn(index) { writes += 1; if (index == 0) { 11 } else { 23 } };
unit() exercise = fn {
    $empty u8[2] failed =? [value; 2];
    if (&failed != null || writes != 0) { core.system_panic(); };
    u8[2] materialized =? [value; 2];
    if (&materialized == null) { core.system_panic(); } else {
        if (materialized[1] != 23 || writes != 2) { core.system_panic(); };
    };
};
exercise();
%%end
