%%start
struct Heap {
    *?u8(u64, u64) alloc;
    unit(*?u8) free;
}
struct Response {
    u32 status;
}
u64 released_first = 0;
u64 released_second = 0;
Heap first_heap = {
    .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } },
    .free = fn(address) {
        released_first += 1;
        unsafe { core.free(address, core.global_region()); }
    },
};
Heap second_heap = {
    .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } },
    .free = fn(address) {
        released_second += 1;
        unsafe { core.free(address, core.global_region()); }
    },
};
(*Response, *Response)() construct = fn {
    $first_heap Response outgoing_first = { .status = 200 };
    $second_heap Response outgoing_second = { .status = 202 };
    &outgoing_first, &outgoing_second
};
unit() exercise = fn {
    *Response a, *Response b = construct();
    if ((*a).status != 200 || (*b).status != 202 || released_first != 0 || released_second != 0) {
        core.system_panic();
    };
    core.free(b);
    if (released_first != 0 || released_second != 1) { core.system_panic(); };
};
exercise();
if (released_first != 1 || released_second != 1) { core.system_panic(); };
%%end
