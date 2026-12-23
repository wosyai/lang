%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] entries; }
bool(*!Buffer) present=fn(parent){
    *Buffer child=&(*parent);
    child!=null
};
unit(u64) observe=fn(count){
    Slot[count] storage;
    Buffer owner={.entries=storage;};
    if(!present(&!owner)){core.system_panic();};
};
observe(2);
%%end
