%%start
struct Heap {
    *?u8(u64, u64) alloc;
    unit(*?u8) free;
}
struct Response {
    u32 status;
}
u64 allocations = 0;
u64 releases = 0;
*Response() obtain = fn {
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
    $heap Response response = { .status = 200 };
    &response
};
*Response() relay = fn { obtain() };
unit() exercise = fn {
    *Response response = relay();
    if ((*response).status != 200 || allocations != 1 || releases != 0) { core.system_panic(); };
    core.free(response);
    if (releases != 1) { core.system_panic(); };
};
exercise();
%%end
