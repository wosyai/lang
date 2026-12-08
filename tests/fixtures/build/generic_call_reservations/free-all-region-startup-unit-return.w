%%start
struct Arena { *?u8(u64, u64) alloc; unit() free_all; }
u64 releases = 0;
Arena arena = {
    .alloc = fn(_, _) { null },
    .free_all = fn { releases += 1; },
};
unit() observe = fn { if (releases != 0) { core.system_panic(); }; };
unit() retire = fn { core.free_all(arena); };
observe();
retire();
if (releases != 1) { core.system_panic(); };
%%end
