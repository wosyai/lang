%%start
struct copy Slot { i32 key; i32 tag; }
Slot[1] slots = [{ .key = 0; .tag = 0; }];
unit() wipe = fn { slots = []; };
wipe();
%%end
