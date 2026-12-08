%%start
u64[](u64) _make = fn(count) { u64[count] owned; owned };
u64[](u64) _forward = fn(count) { _make(count) };
u64(u64,u64) observe = fn(count,start) {
    u64[] held =? _forward(count);
    if (&held == null) {
        99
    } else {
        u64 index = start + 1;
        held[index] = 73;
        core.array_len(&held) ^ held[index]
    }
};
%%end
