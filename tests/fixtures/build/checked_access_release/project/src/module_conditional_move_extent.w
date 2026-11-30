%%start
u64 count = 3;
u8[count] left;
u8[count] right;
bool() choose = fn { true };
if (choose()) { left = right; };
if (core.array_len(&right) != 3) { core.system_panic(); };
%%end
