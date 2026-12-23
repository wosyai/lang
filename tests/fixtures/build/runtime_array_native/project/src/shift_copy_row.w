%%start
struct copy Slot { i32 value; }
struct Buffer { Slot[] rows; }
Slot[] slots=[];
unit(u64) install=fn(n){Slot[n] fresh; Buffer b={.rows=fresh;}; slots=b.rows;};
unit(u64,i32) put=fn(i,v){slots[i]={.value=v;};};
unit(u64) shift=fn(lo){slots[lo+1]=slots[lo];};
install(4);
put(0,7); put(1,11); put(2,13); put(3,17);
shift(1);
if(slots[0].value!=7||slots[1].value!=11||slots[2].value!=11||slots[3].value!=17){core.system_panic();};
%%end
