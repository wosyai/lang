%%start
struct Packet { u64[] data; u64 marker; }
u64(u64) seed = fn(position) { position + 5 };
Packet(u64, u64) make = fn(count, marker) {
    u64[] body = [seed; count];
    body[1] = marker + 1;
    Packet result = { .data = body; .marker = marker; };
    result
};
Packet(Packet) hold = fn(packet) { Packet already = packet; Packet duplicate = packet; if (already.marker > 0) { duplicate } else { already } };
Packet(u64, u64) relay = fn(count, marker) { Packet incoming = make(count, marker); hold(incoming) };
bool(u64, u64) consume = fn(count, marker) {
    Packet result = relay(count, marker);
    u64 observed = result.marker;
    u64[] body = result.data;
    core.array_len(&body) == count && body[1] == marker + 1 && observed == marker
};
if (!consume(3, 41) || !consume(7, 93)) { core.system_panic(); };
%%end
