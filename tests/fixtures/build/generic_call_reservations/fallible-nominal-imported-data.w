%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Response { u8 status; u8 payload; }
u32 releases = 0;
Heap works = {
    .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } },
    .free = fn(address) {
        releases += 1;
        unsafe { core.free(address, core.global_region()); }
    },
};
$works Response response =? { .status = 7, .payload = 11 };
%%end
