%%start
struct Envelope { u64[] values; }
u64(u64) factory = fn(index) { index + 10 };
*u64(u64,u64) _make = fn(count,index) {
    u64[] owned = [factory; count];
    Envelope envelope = { .values = owned; };
    &envelope.values[index]
};
u64(u64,u64) observe = fn(count,index) {
    *u64 result = _make(count,index);
    if (result == null) { 0 } else { *result }
};
%%end
