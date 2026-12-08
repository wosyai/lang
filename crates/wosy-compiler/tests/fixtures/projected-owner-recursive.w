%%start
struct Envelope { u64[] storage; u64 stamp; }
u64(u64) factory = fn(index) { index };
unit(*!(u64[]),u64,u64) _write = fn(view,index,value) { (*view)[index] = value; };
unit(*!(u64[]),u64,u64) _walk = fn(view,index,remaining) {
    if (remaining != 0) {
        _write(&!(*view),index,remaining);
        u64 next_index = index + 1;
        u64 next = remaining - 1;
        _walk(&!(*view),next_index,next);
    };
};
unit(u64,u64,u64) inspect = fn(count,index,remaining) {
    u64[] backing = [factory; count];
    Envelope original = { .storage = backing; .stamp = 7; };
    Envelope local = original;
    _walk(&!local.storage,index,remaining);
    u64 observed = local.storage[index];
    local.storage[0] = observed;
};
%%end
