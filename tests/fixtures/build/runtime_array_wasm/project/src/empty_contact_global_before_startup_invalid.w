%%start
struct copy Contact { i32 key; i32 mask; }
u64() count_before = fn() { core.array_len(&contacts) };
u64 before = count_before();
Contact[] contacts = [];
%%end
