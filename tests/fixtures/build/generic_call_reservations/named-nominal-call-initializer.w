%%start
struct Heap {
    *?u8(u64, u64) alloc;
    unit(*?u8) free;
}
struct Response { u32 status; u8[] body; }
u64 allocations = 0;
u64 construct_calls = 0;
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
Response() make_response = fn {
    construct_calls += 1;
    { .status = 207, .body = [10, 15] }
};
u32(*Response) read_response = fn(response) {
    if ((*response).body[1] != 15) { core.system_panic(); };
    (*response).status
};
unit() exercise = fn {
    $heap Response result = make_response();
    if (read_response(&result) != 207 || allocations != 1 || construct_calls != 1 || releases != 0) {
        core.system_panic();
    };
};
exercise();
if (releases != 1) { core.system_panic(); };
%%end
