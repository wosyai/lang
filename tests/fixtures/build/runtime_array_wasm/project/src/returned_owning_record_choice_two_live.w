%%start
struct Packet { u64[] data; u64 marker; }
u64(u64) seed = fn(position) { position + 5 };
Packet(u64, u64) make = fn(count, marker) {
    u64[] body = [seed; count];
    body[1] = marker + 1;
    Packet result = { .data = body; .marker = marker; };
    result
};
Packet(bool, u64, u64) choose = fn(first, count, marker) { Packet left = make(count, marker); Packet right = make(count + 1, marker); if (first) { left } else { right } };
bool(u64, u64) consume = fn(count, marker) {
    Packet result = choose(count == 3, count, marker);
    u64 observed = result.marker;
    u64[] body = result.data;
    u64 expected = if (count == 3) { count } else { count + 1 };
    core.array_len(&body) == expected && body[1] == marker + 1 && observed == marker
};
if (!consume(3, 41) || !consume(7, 93)) { core.system_panic(); };
%%end
