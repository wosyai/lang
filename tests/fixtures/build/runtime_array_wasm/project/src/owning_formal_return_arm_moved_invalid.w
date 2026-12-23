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
Packet(bool,u64,u64) branch_call = fn(first,n,m) {
 if (first) { Packet incoming = make(n,m); Packet prior = hold(incoming); if (prior.marker != m) { core.system_panic(); }; hold(incoming) } else { Packet incoming = make(n+1,m+4); hold(incoming) }
};

bool(bool,u64,u64) verify = fn(first,n,m) {
 Packet result = branch_call(first,n,m);
 u64[] a = result.data;
 u64 count = if (first) { n } else { n+1 };
 u64 mark = if (first) { m } else { m+4 };
 core.array_len(&a) == count && a[1] == mark+1 && result.marker == mark
};
if (!verify(true,3,41) || !verify(false,7,93)) { core.system_panic(); };
%%end
