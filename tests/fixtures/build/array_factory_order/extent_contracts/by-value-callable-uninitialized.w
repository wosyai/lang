%%start
struct Holder { u64() action; }
struct Wrapper { Holder[2] inner; }
enum Entry { empty; filled(Wrapper); }
Entry[3] table;
%%end
