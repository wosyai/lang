%%start
struct Envelope { u64[] values; }
u64(u64) factory = fn(index) { index };
u64[](u64) _extract = fn(count) {
    u64[] owned = [factory; count];
    Envelope envelope = { .values = owned; };
    u64[] detached = envelope.values;
    detached
};
u64(u64,u64) observe = fn(count,index) {
    u64[] held = _extract(count);
    held[index] = 97;
    held[index]
};
%%end
