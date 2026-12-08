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
unit(u64) relay = fn(count) { replace(count); };
u8[initial] other;
other = bytes;
relay(5);
%%end
