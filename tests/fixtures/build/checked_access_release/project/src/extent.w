%%start
u64(*(u8[3])) fixed_length = fn(view) { core.array_len(&(*view)) };
u64(*(u8[])) _runtime_length = fn(view) { core.array_len(&(*view)) };
u64(u64) runtime_length = fn(count) {
    u8[count] cells;
    _runtime_length(&cells)
};
u8[3] values = [7,8,9];
u64() global_length = fn { core.array_len(&values) };
if (core.array_len(&values) != 3 || global_length() != 3 || fixed_length(&values) != 3 || runtime_length(5) != 5) {
    core.system_panic();
};
%%end
