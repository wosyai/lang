%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] front; Slot[] spare; }
Slot[] slots = [];
unit(u64,u64) install = fn(n,m) {
    Slot[n] first;
    Slot[m] second;
    Buffer owner = { .front = first; .spare = second; };
    slots = owner.front;
    if (core.array_len(&slots) != n) { core.system_panic(); };
    slots = owner.spare;
    if (core.array_len(&slots) != m) { core.system_panic(); };
};
install(3,5);
unit() wipe = fn { slots = []; };
wipe();
if (core.array_len(&slots) != 0) { core.system_panic(); };
%%end
