%%start
struct Arena {
    *?u8(u64, u64) alloc;
    unit() free_all;
}
struct Invalid {
    unit() free_all;
}
u32 left_releases = 0;
u32 right_releases = 0;
Arena left_arena = {
    .alloc = fn(size, alignment) { unsafe { core.alloc(size, alignment, core.global_region()) } },
    .free_all = fn { left_releases += 1; }
};
Arena right_arena = {
    .alloc = fn(size, alignment) { unsafe { core.alloc(size, alignment, core.global_region()) } },
    .free_all = fn { right_releases += 100; }
};
unit() release_left = fn { core.free_all(left_arena); };
core.free_all(left_arena);
release_left();
core.free_all(right_arena);
if (left_releases != 2 || right_releases != 100) { core.system_panic(); };
%%end
