%%start
struct Packet { u64[] data; u64 marker; }
u64(u64) seed = fn(position) { position + 5 };
Packet(u64, u64) make = fn(count, marker) {
    u64[] body = [seed; count];
    body[1] = marker + 1;
    Packet result = { .data = body; .marker = marker; };
    result
};
unit(u64, u64) consume = fn(count, marker) {
    Packet result = make(count, marker);
    u64 observed = result.marker;
    u64[] body = result.data;
    if (!(core.array_len(&body) == count && body[1] == marker + 1 && observed == marker)) { core.system_panic(); };
};
consume(3, 41);
consume(7, 93);
%%end
