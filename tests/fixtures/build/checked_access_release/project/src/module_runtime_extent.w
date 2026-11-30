%%start
u64 count = 3;
u8[count] bytes;
count = 9;
bytes[0] = 7;
u64() length = fn { core.array_len(&bytes) };
if (length() != 3) { core.system_panic(); };
if (core.array_len(&bytes) != 3) { core.system_panic(); };
if (bytes[0] != 7) { core.system_panic(); };
%%end
