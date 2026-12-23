%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] entries; i32 marker; }
unit(*!Buffer,i32) mark=fn(target,value){ (*target).marker=value; };
unit(u64) install=fn(n){
    Slot[n] rows;
    Buffer b={.entries=rows;.marker=0;};
    *i32 held=&b.marker;
    mark(&!b,7);
    i32 observed=*held;
    if(observed==8){ core.system_panic(); };
};
install(2);
%%end
