%%start
u64 count = 3;
u8[count] bytes;
unsafe { core.free(&bytes); };
if (core.array_len(&bytes) != 3) { core.system_panic(); };
%%end
