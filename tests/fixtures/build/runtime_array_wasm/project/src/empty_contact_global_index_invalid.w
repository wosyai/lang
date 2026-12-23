%%start
struct copy Contact { i32 key; i32 mask; }
Contact[] contacts = [];
if (core.array_len(&contacts) != 0) { core.system_panic(); };
Contact picked = contacts[0];
%%end
