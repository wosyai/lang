%%start
u64 count = 3;
u8[count] bytes;
count = 9;
if (core.array_len(&bytes) != 3) { core.system_panic(); };
bytes[3] = 7;
%%end
