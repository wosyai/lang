%%start
struct copy Slot { i32 key; i32 tag; }
Slot[3] slots;
unit() wipe = fn { slots = []; };
if (core.array_len(&slots) != 3) { core.system_panic(); };
wipe();
if (core.array_len(&slots) != 0) { core.system_panic(); };
wipe();
if (core.array_len(&slots) != 0) { core.system_panic(); };
%%end
