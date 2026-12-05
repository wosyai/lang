%%start
struct Packet { u64[] left; u64 stamp; u64[] right; }
u64(u64) seed = fn(position) { position + 5 };
Packet(u64,u64) make = fn(n,v) {
    u64[] a = [seed; n];
    u64[] b = [seed; v];
    Packet result = { .left = a; .stamp = v; .right = b; };
    result
};
bool(u64,u64) verify = fn(n,v) {
    Packet p = make(n,v);
    u64 s = p.stamp;
    u64[] a = p.left;
    u64[] b = p.right;
    core.array_len(&a) == n && core.array_len(&b) == v && a[1] == 6 && b[1] == 6 && s == v
};
if (!verify(3,7)) { core.system_panic(); };
%%end
