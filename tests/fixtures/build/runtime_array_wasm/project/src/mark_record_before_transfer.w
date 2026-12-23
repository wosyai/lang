%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] entries; i32 marker; }
Slot[] slots=[];
unit(*!Buffer,i32) mark=fn(target,value){ (*target).marker=value; };
unit(u64) install=fn(n){
    Slot[n] rows;
    Buffer b={.entries=rows;.marker=0;};
    mark(&!b,7);
    if(b.marker!=7){core.system_panic();};
    slots=b.entries;
};
unit(u64,i32) put=fn(i,value){ slots[i]={.key=value;.tag=10;}; };
i32(u64) observe=fn(i){ slots[i].key };
install(2);
put(1,7);
if(observe(1)!=7){core.system_panic();};
install(4);
put(3,11);
if(observe(3)!=11){core.system_panic();};
%%end
