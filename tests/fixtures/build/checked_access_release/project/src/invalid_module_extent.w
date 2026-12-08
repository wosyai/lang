%%start
u64 value = 3;
u64() length = fn { core.array_len(&value) };
length();
%%end
