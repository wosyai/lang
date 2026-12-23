%%start
struct copy Contact { i32 key; i32 mask; }
struct Buffer { Contact[] entries; }
Contact[] contacts = [];
unit(u64) install = fn(count) {
    Contact[count] source;
    Buffer owner = { .entries = source; };
    contacts = owner.entries;
};
unit(u64,i32,i32) put = fn(at,key,mask) {
    contacts[at] = { .key = key; .mask = mask; };
};
i32(i32) key_at = fn(at) { contacts[core.int_extend<u64>(at)].key };
install(2);
put(0,17,1);
put(1,31,2);
if (key_at(0) != 17 || key_at(1) != 31) { core.system_panic(); };
%%end
