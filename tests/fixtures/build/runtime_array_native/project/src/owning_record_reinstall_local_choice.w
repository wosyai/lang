%%start
struct Packet { u64[] data; u64 marker; }
u64(u64) seed = fn(position) { position + 5 };
bool(bool,u64,u64) consume = fn(first,count,marker) {
    u64[] bytes = [seed; count];
    bytes[1] = marker + 1;
    Packet held = { .data = bytes; .marker = marker; };
    Packet result = if (first) { held } else { held };
    u64 observed = result.marker;
    u64[] body = result.data;
    core.array_len(&body) == count && body[1] == marker + 1 && observed == marker
};
if (!consume(true,3,41) || !consume(false,7,93)) { core.system_panic(); };
%%end
