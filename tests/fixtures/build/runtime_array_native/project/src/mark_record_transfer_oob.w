%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] entries; i32 marker; }
Slot[] slots=[];
unit(*!Buffer,i32) mark=fn(target,value){ (*target).marker=value; };
unit(u64) install=fn(n){
    Slot[n] rows;
    Buffer b={.entries=rows;.marker=0;};
    mark(&!b,7);
    slots=b.entries;
};
unit(u64,i32) put=fn(i,value){ slots[i]={.key=value;.tag=10;}; };
install(2);
put(2,9);
%%end
