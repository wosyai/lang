%%start
struct Packet { u64[] left; u64 stamp; u32[] right; }
u64(u64) seed_left = fn(position) { position + 5 };
u32(u64) seed_right = fn(position) { if (position == 1) { 37 } else { 5 } };
Packet(u64,u64) make = fn(n,v) {
    u64[] a = [seed_left; n];
    u32[] b = [seed_right; v];
    Packet result = { .left = a; .stamp = v; .right = b; };
    result
};
Packet(u64,u64) relay = fn(n,v) { Packet incoming = make(n,v); incoming };
Packet(Packet) pass_owned = fn(incoming) { incoming };
Packet(u64,u64) pass = fn(n,v) { Packet incoming = relay(n,v); pass_owned(incoming) };
bool(u64,u64) verify = fn(n,v) {
    Packet p = pass(n,v);
    u64 s = p.stamp;
    u64[] a = p.left;
    u32[] b = p.right;
    core.array_len(&a) == n && core.array_len(&b) == v && a[1] == 6 && b[1] == 37 && s == v
};
if (!verify(3,7) || !verify(9,2)) { core.system_panic(); };
%%end
