%%start
enum Data { none; pair(u8,u128); }
struct Holder { u8 mark; Data content; }
Holder record = { .mark = 5; .content = Data::pair(7,21); };
u128 amount = match (&record.content) {
    none { 0 }
    pair(code,count) { core.int_extend<u128>(*code) + *count }
};
if (amount != 28 || record.mark != 5) { core.system_panic(); };
%%end
