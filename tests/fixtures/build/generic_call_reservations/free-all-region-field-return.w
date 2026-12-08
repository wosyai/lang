%%start
struct Arena { *?u8(u64, u64) alloc; unit() free_all; }
struct Response { u32 status; u8[] body; }
struct Envelope { Response response; u32 extra; }
*?u8 region_backing = null;
u64 allocations = 0;
u64 releases = 0;
(Arena, Envelope)() make = fn {
    Arena arena = {
        .alloc = fn(size, align) {
            allocations += 1;
            unsafe {
                region_backing = core.alloc(size, align, core.global_region());
                region_backing
            }
        },
        .free_all = fn {
            releases += 1;
            unsafe { core.free(region_backing, core.global_region()); };
            region_backing = null;
        },
    };
    Response inner = { .status = 200, $arena .body = [7, 11] };
    Envelope outer = { .response = inner, .extra = 45 };
    arena, outer
};
unit() exercise = fn {
    Arena arena, Envelope outer = make();
    if (outer.response.body[1] != 11) { core.system_panic(); };
    core.free_all(arena);
    if (outer.response.status != 200 || outer.extra != 45) { core.system_panic(); };
};
exercise();
if (allocations != 1 || releases != 1 || region_backing != null) { core.system_panic(); };
%%end
