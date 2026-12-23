%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] entries; }
bool(*!Buffer) present=fn(parent){
    *Buffer child=&(*parent);
    child!=null
};
unit(u64) install=fn(count){
    Slot[count] storage;
    Buffer owner={.entries=storage;};
    *Buffer held=&owner;
    bool observed=present(&!owner);
    if(held==null){core.system_panic();};
};
install(2);
%%end
