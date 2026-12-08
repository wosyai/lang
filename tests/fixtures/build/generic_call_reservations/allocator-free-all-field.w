%%start
struct Arena {
    *?u8(u64, u64) alloc;
    unit() free_all;
}
struct Holder { Arena arena; }
u32 released = 0;
Holder object = {
    .arena = {
        .alloc = fn(size, alignment) { unsafe { core.alloc(size, alignment, core.global_region()) } },
        .free_all = fn { released += 7; }
    }
};
core.free_all(object.arena);
if (released != 7) { core.system_panic(); };
%%end
