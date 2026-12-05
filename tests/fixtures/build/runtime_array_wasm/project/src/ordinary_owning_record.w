%%start
struct Packet { u64[] data; u64 marker; }
u64(u64) seed = fn(position) { position + 5 };
bool(u64, u64) consume = fn(count, marker) {
    u64[] local = [seed; count];
    local[1] = marker + 1;
    Packet result = { .data = local; .marker = marker; };
    u64 observed = result.marker;
    u64[] body = result.data;
    core.array_len(&body) == count && body[1] == marker + 1 && observed == marker
};
if (!consume(3, 41) || !consume(7, 93)) { core.system_panic(); };
%%end
