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
unit(bool) retire_on = fn(should_retire) {
    if (should_retire && &present != null) { core.free(&present); };
};
unit(bool) relay = fn(enabled) { retire_on(enabled); };
u8(bool) inspect_after_relay = fn(enabled) {
    relay(enabled);
    if (&present != null) { present.payload } else { 0 }
};
if (inspect_after_relay(false) != 11 || releases != 0) { core.system_panic(); };
if (inspect_after_relay(true) != 0 || releases != 1) { core.system_panic(); };
if (inspect_after_relay(true) != 0 || releases != 1) { core.system_panic(); };
%%end
