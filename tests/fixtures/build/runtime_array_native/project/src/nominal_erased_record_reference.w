%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] entries; }
bool(*!Buffer) present=fn(parent){
    *Buffer child=&(*parent);
    child!=null
};
Slot[] slots=[];
unit(u64) install=fn(count){
    Slot[count] storage;
    Buffer owner={.entries=storage;};
    if(!present(&!owner)){core.system_panic();};
    slots=owner.entries;
};
install(2);
%%end
