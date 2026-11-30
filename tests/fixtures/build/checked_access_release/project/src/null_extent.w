%%start
u64(*(u8[3])) fixed_length = fn(view) { core.array_len(&(*view)) };
fixed_length(null);
%%end
