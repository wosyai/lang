%%start
u64 original_count = 3;
u64 replacement_count = 5;
u8[original_count] bytes;
u8[replacement_count] replacement;
bytes = replacement;
if (core.array_len(&bytes) != 5) { core.system_panic(); };
%%end
