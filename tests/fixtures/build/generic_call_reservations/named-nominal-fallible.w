%%start
struct Heap {
    *?u8(u64, u64) alloc;
    unit(*?u8) free;
}
struct Response { u32 status; u8[] body; }
u64 writes = 0;
u64 released = 0;
Heap fail = {
    .alloc = fn(_, _) { null },
    .free = fn(_) { core.system_panic(); },
};
Heap works = {
    .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } },
    .free = fn(address) {
        released += 1;
        unsafe { core.free(address, core.global_region()); }
    },
};
u32() status_value = fn { writes += 1; 201 };
unit() exercise = fn {
    $fail Response missing =? { .status = status_value(), .body = [8] };
    if (&missing != null || writes != 0) { core.system_panic(); };
    $works Response present =? { .status = status_value(), .body = [9, 17] };
    if (&present == null) {
        core.system_panic();
    } else {
        if (present.status != 201 || present.body[1] != 17 || writes != 1) { core.system_panic(); };
    };
};
exercise();
if (released != 1) { core.system_panic(); };
%%end
