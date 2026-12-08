%%start
struct Counter {
    *?u8(u64, u64) alloc;
    unit(u32) free_all;
}
Counter heap = {
    .alloc = fn(size, alignment) { null },
    .free_all = fn(amount) { amount; }
};
core.free_all(heap);
%%end
