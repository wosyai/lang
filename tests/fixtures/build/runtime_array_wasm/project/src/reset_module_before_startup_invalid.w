%%start
struct copy Slot { i32 key; i32 tag; }
unit() wipe = fn { slots = []; };
wipe();
Slot[] slots = [];
%%end
