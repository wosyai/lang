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
unit(u64,u64,u64) single = fn(count,index,steps) {
    u64[] backing = [factory; count];
    Envelope original = { .storage = backing; .stamp = 7; };
    _walk(&!original.storage,index,steps);
};
unit(u64,u64,u64,u64,u64) twice = fn(count,first,first_steps,second,second_steps) {
    u64[] backing = [factory; count];
    Envelope original = { .storage = backing; .stamp = 7; };
    // BEFORE_FIRST_LOAN
    _walk(&!original.storage,first,first_steps);
    // BETWEEN_LOANS
    Envelope moved = original;
    _walk(&!moved.storage,second,second_steps);
};
%%end
