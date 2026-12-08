%%start
struct Heap {
    *?u8(u64, u64) alloc;
    unit(*?u8) free;
}
struct Response {
    u32 status;
    u8[] body;
}
u64 allocations = 0;
u64 releases = 0;
Heap heap = {
    .alloc = fn(size, align) {
        allocations += 1;
        unsafe { core.alloc(size, align, core.global_region()) }
    },
    .free = fn(address) {
        releases += 1;
        unsafe { core.free(address, core.global_region()); }
    },
};
u32(*Response) observe = fn(response) {
    if ((*response).body[0] != 9) { core.system_panic(); };
    (*response).status
};
u32() exercise = fn {
    $heap Response result = { .status = 200, .body = [9, 17] };
    if (allocations != 1) { core.system_panic(); };
    observe(&result)
};
if (exercise() != 200 || allocations != 1 || releases != 1) { core.system_panic(); };
%%end
