%%start
struct Packet { u64[] data; u64 marker; }
u64(u64) seed = fn(position) { position + 5 };
Packet(u64,u64) make = fn(count,marker) {
    u64[] bytes = [seed; count];
    bytes[1] = marker + 1;
    Packet result = { .data = bytes; .marker = marker; };
    result
};
bool(bool,u64,u64) consume = fn(first,count,marker) {
    u64 selected_count = if (first) { count } else { count + 1 };
    u64 selected_marker = if (first) { marker + 1 } else { marker + 2 };
    Packet result = if (first) {
        Packet arm = make(count,marker + 1);
        arm
    } else {
        Packet other = make(count + 1,marker + 2);
        other
    };
    u64 observed = result.marker;
    u64[] body = result.data;
    core.array_len(&body) == selected_count && body[1] == selected_marker + 1 && observed == selected_marker
};
if (!consume(true,3,41) || !consume(false,7,93)) { core.system_panic(); };
%%end
