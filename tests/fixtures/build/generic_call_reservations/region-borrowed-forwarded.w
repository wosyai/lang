%%start
struct Arena { *?u8(u64, u64) alloc; unit() free_all; }
*?u8 block = null;
u64 allocations = 0;
u64 releases = 0;
u8[](*Arena) materialize = fn(parent) {
    $parent u8[] child = [7, 11];
    child
};
u8[](*Arena) forward = fn(selected) {
    materialize(selected)
};
unit() exercise = fn {
    Arena owner = {
        .alloc = fn(size, align) {
            allocations += 1;
            unsafe {
                block = core.alloc(size, align, core.global_region());
                block
            }
        },
        .free_all = fn {
            releases += 1;
            unsafe { core.free(block, core.global_region()); };
            block = null;
        },
    };
    u8[] borrowed_result = forward(&owner);
    if (borrowed_result[1] != 11 || allocations != 1 || releases != 0) { core.system_panic(); };
    core.free_all(owner);
};
exercise();
if (releases != 1 || block != null) { core.system_panic(); };
%%end
