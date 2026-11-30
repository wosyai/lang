%%start
u64 initial = 3;
u8[initial] bytes;
unit(u64) replace = fn(count) {
    unsafe {
        *?u8 next = core.alloc(count, 1);
        if (next == null) { core.system_panic(); };
        core.free(&bytes);
        core.rebind(&bytes, next, count);
    };
};
unit(u64) selected = replace;
selected(5);
if (core.array_len(&bytes) != 5) { core.system_panic(); };
bytes[4] = 37;
if (bytes[4] != 37) { core.system_panic(); };
%%end
