%%start
u64 count = 3;
u8[count] first;
u8[count] second;
u8[count] third;
first = second;
third = second;
if (core.array_len(&first) != 3) { core.system_panic(); };
%%end
