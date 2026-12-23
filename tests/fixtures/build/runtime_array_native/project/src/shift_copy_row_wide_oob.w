%%start
struct copy Slot { i32 value; }
struct Buffer { Slot[] rows; }
Slot[] slots=[];
unit(u64) install=fn(n){Slot[n] fresh; Buffer b={.rows=fresh;}; slots=b.rows;};
unit(u64) shift=fn(lo){slots[lo+4294967296]=slots[lo];};
install(2); shift(0);
%%end
