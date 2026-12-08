%%start
u64 initial_count = 3;
u64 next_count = 5;
u8[initial_count] bytes;
u8[next_count] replacement;
bool() choose = fn { true };
if (choose()) {
    bytes = replacement;
} else {
    bytes = replacement;
};
if (core.array_len(&replacement) != 5) { core.system_panic(); };
%%end
