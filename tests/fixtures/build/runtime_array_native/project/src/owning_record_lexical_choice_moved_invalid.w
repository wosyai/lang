%%start
struct Packet { u64[] data; u64 marker; }
u64(u64) seed = fn(position) { position + 5 };
Packet(u64,u64) make = fn(count,marker) {
    u64[] bytes = [seed; count];
    bytes[1] = marker + 1;
    Packet result = { .data = bytes; .marker = marker; };
    result
};
bool(bool,bool,u64,u64) consume = fn(in_scope,first,count,marker) {
    u64 observed = if (in_scope) {
        Packet arm = make(count,marker + 1);
        Packet result = if (first) { arm } else { Packet other = make(count + 1,marker + 2); other };
        u64[] body = result.data;
        u64 value = body[1] + core.array_len(&body) + arm.marker;
        value
    } else { 0 };
    u64 present = if (first) { count + marker + 2 } else { count + marker + 4 };
    u64 expected = if (in_scope) { present } else { 0 };
    observed == expected
};
if (!consume(true,true,3,41) || !consume(true,false,7,93) || !consume(false,false,9,63)) { core.system_panic(); };
%%end
