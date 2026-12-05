%%start
struct Packet { u64[] data; u64 marker; }
u64(u64) seed = fn(position) { position + 5 };
Packet(u64, u64) make = fn(count, marker) {
    u64[] body = [seed; count];
    body[1] = marker + 1;
    Packet result = { .data = body; .marker = marker; };
    result
};
bool(u64, u64) consume = fn(count, marker) {
    Packet result = make(count, marker);
    u64 observed = result.marker;
    u64[] body = result.data;
    core.array_len(&body) == count && body[1] == marker + 1 && observed == marker
};
bool(u64, u64) together = fn(short, long) {
    Packet left = make(short, 41);
    Packet right = make(long, 93);
    u64[] first = left.data;
    u64[] second = right.data;
    core.array_len(&first) == short && core.array_len(&second) == long
        && first[1] == 42 && second[1] == 94 && left.marker == 41 && right.marker == 93
};
if (!consume(3, 41) || !consume(7, 93) || !together(3, 7)) { core.system_panic(); };
%%end
