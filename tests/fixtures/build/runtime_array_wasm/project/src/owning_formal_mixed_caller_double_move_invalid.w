%%start
struct Packet { u64[] data; u64 marker; }
u64(u64) seed = fn(position) { position + 5 };
Packet(u64, u64) make = fn(count, marker) {
    u64[] body = [seed; count];
    body[1] = marker + 1;
    Packet result = { .data = body; .marker = marker; };
    result
};
Packet(Packet) hold = fn(packet) { packet };
Packet(u64, u64) tail = fn(count, marker) {
    Packet incoming = make(count, marker);
    hold(incoming)
};
Packet(u64, u64) bind = fn(count, marker) {
    Packet incoming = make(count, marker);
    Packet prior = incoming;
    if (prior.marker != marker) { core.system_panic(); };
    Packet outgoing = hold(incoming);
    outgoing
};
bool(u64, u64) verify = fn(left_size, right_size) {
    Packet left = tail(left_size, 41);
    Packet right = bind(right_size, 93);
    u64[] a = left.data;
    u64[] b = right.data;
    core.array_len(&a) == left_size && core.array_len(&b) == right_size
        && a[1] == 42 && b[1] == 94 && left.marker == 41 && right.marker == 93
};
if (!verify(3, 7) || !verify(9, 2)) { core.system_panic(); };
%%end
