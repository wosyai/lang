%%start
struct Bottom { u64[] payload; }
struct Top { Bottom[] lower; }
struct Envelope { u64[] values; }
u64(u64) factory = fn(index) { index };
u64[](u64) _extract = fn(count) {
    u64[] owned = [factory; count];
    Envelope envelope = { .values = owned; };
    Top[count + 1] top;
    Bottom[count + 2] bottom;
    u64 sibling_count = count + 3;
    u64[] sibling = [factory; sibling_count];
    bottom[0].payload = sibling;
    top[0].lower = bottom;
    *(u64[]) sibling_view = &top[0].lower[0].payload;
    u64 from_sibling = (*sibling_view)[0];
    envelope.values[0] = from_sibling + 13;
    u64[] detached = envelope.values;
    detached
};
u64(u64,u64) observe = fn(count,index) {
    u64[] held = _extract(count);
    held[index]
};
%%end
