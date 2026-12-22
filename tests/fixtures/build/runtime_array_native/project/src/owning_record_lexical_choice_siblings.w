%%start
struct Packet { u64[] data; u64 marker; }
u64(u64) seed = fn(position) { position + 5 };
Packet(u64,u64) make = fn(count,marker) {
    u64[] bytes = [seed; count];
    bytes[1] = marker;
    Packet result = { .data = bytes; .marker = marker; };
    result
};
bool(bool,u64,u64) consume = fn(first,count,marker) {
    u64 initial = if (count > 1) {
        Packet left = make(count,marker);
        Packet right = make(count + 1,marker + 1);
        Packet selected = if (first) { left } else { right };
        u64[] body = selected.data;
        body[1] + core.array_len(&body)
    } else { 0 };
    u64 next = if (count > 1) {
        Packet left = make(count + 2,marker + 5);
        Packet right = make(count + 3,marker + 7);
        Packet selected = if (first) { right } else { left };
        u64[] body = selected.data;
        body[1] + core.array_len(&body)
    } else { 0 };
    u64 expected_initial = if (count > 1) { if (first) { count + marker } else { count + marker + 2 } } else { 0 };
    u64 expected_next = if (count > 1) { if (first) { count + marker + 10 } else { count + marker + 7 } } else { 0 };
    initial == expected_initial && next == expected_next
};
if (!consume(true,3,41) || !consume(false,7,93) || !consume(false,1,63)) { core.system_panic(); };
%%end
