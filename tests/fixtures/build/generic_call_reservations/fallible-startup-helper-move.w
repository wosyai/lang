%%start
struct Heap {
    *?u8(u64, u64) alloc;
    unit(*?u8) free;
}
u32 writes = 0;
u32 releases = 0;
Heap fails = {
    .alloc = fn(_, _) { null },
    .free = fn(address) {
        releases += 1;
        unsafe { core.free(address, core.global_region()); }
    },
};
Heap works = {
    .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } },
    .free = fn(address) {
        releases += 1;
        unsafe { core.free(address, core.global_region()); }
    },
};
u8(u8) written = fn(value) { writes += 1; value };
$fails u8[] failed =? [written(3), written(4)];
if (&failed != null || writes != 0 || releases != 0) { core.system_panic(); };
$works u8[] passed =? [written(7), written(11)];
if (&passed == null) {
    core.system_panic();
} else {
    if (passed[1] != 11 || writes != 2 || releases != 0) { core.system_panic(); };
};
u8(u8[]) consume = fn(owned) { owned[0] };
unit() exercise_move = fn {
    if (&passed != null) {
        if (consume(passed) != 7) { core.system_panic(); };
        if (&passed != null) { core.system_panic(); };
    } else { core.system_panic(); };
};
exercise_move();
%%end
