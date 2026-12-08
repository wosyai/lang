%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Cell { u8[] payload; }
struct Holder { Cell cell; }
Heap fails = { .alloc = fn(_, _) { null }, .free = fn(_) { core.system_panic(); } };
Heap works = {
    .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } },
    .free = fn(address) { unsafe { core.free(address, core.global_region()); } },
};
unit() exercise = fn {
    Cell original = { .payload = [7, 19] };
    $fails Holder absent =? { .cell = original };
    if (&absent == null) {
        if (original.payload[1] != 19) { core.system_panic(); };
    } else {
        if (absent.cell.payload[1] != 19) { core.system_panic(); };
    };
    Cell second = { .payload = [13, 23] };
    $works Holder present =? { .cell = second };
    if (&present == null) {
        if (second.payload[1] != 23) { core.system_panic(); };
    } else {
        if (present.cell.payload[1] != 23) { core.system_panic(); };
    };
};
exercise();
%%end
