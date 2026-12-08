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
struct Response { u8 status; u8 payload; }
$fails Response absent =? { .status = written(3), .payload = written(4) };
if (&absent != null || writes != 0) { core.system_panic(); };
$works Response present =? { .status = written(7), .payload = written(11) };
u8() inspect_nominal = fn {
    if (&present != null) { present.payload } else { 0 }
};
if (&present == null || inspect_nominal() != 11 || writes != 2) { core.system_panic(); };
unit() retire_afterward = fn {
    if (&present != null) { core.free(&present); };
};
u8() read_label = fn { 5 };
u8() inspect_after_alias = fn {
    if (&present != null) {
        u8() reader_alias = read_label;
        u8 label_value = reader_alias();
        if (label_value != 5) { core.system_panic(); };
        present.payload
    } else { 0 }
};
if (inspect_after_alias() != 11) { core.system_panic(); };
retire_afterward();
if (inspect_after_alias() != 0 || releases != 1) { core.system_panic(); };
%%end
