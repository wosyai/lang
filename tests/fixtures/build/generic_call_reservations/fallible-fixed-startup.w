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
$fails u8[2] absent =? [written(3), written(4)];
if (&absent != null || writes != 0) { core.system_panic(); };
$works u8[2] present =? [written(7), written(11)];
u8() inspect_fixed = fn {
    if (&present != null) { present[1] } else { 0 }
};
if (&present == null || inspect_fixed() != 11 || writes != 2) { core.system_panic(); };
%%end
