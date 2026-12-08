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
*Response(bool) choose = fn(left) {
    if (left) {
        $first_heap Response selected = { .status = 200 };
        &selected
    } else {
        $second_heap Response selected = { .status = 202 };
        &selected
    }
};
unit() exercise = fn {
    *Response left = choose(true);
    *Response right = choose(false);
    if ((*left).status != 200 || (*right).status != 202 || released_first != 0 || released_second != 0) {
        core.system_panic();
    };
    core.free(right);
    if (released_first != 0 || released_second != 1) { core.system_panic(); };
};
exercise();
if (released_first != 1 || released_second != 1) { core.system_panic(); };
%%end
