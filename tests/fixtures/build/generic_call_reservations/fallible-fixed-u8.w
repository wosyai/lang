%%start
struct Heap {
    *?u8(u64, u64) alloc;
    unit(*?u8) free;
}
u32 writes = 0;
u32 released = 0;
Heap fails = { .alloc = fn(_, _) { null }, .free = fn(_) { core.system_panic(); } };
Heap works = {
    .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } },
    .free = fn(address) {
        released += 1;
        unsafe { core.free(address, core.global_region()); }
    },
};
u8(u8) produce = fn(value) { writes += 1; value };
unit() exercise = fn {
    $fails u8[2] failed =? [produce(2), produce(3)];
    if (&failed != null || writes != 0) { core.system_panic(); };
    $works u8[2] selected =? [produce(13), produce(17)];
    if (&selected == null) { core.system_panic(); } else {
        if (selected[0] != 13 || selected[1] != 17 || writes != 2) { core.system_panic(); };
        core.free(&selected);
    };
    u8[2] default_storage =? [produce(19), produce(23)];
    if (&default_storage == null) { core.system_panic(); } else {
        if (default_storage[1] != 23 || writes != 4 || released != 1) { core.system_panic(); };
    };
};
exercise();
if (released != 1) { core.system_panic(); };
%%end
