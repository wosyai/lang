%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] front; Slot[] spare; }
Slot[] slots=[];
Slot[] backup=[];
unit(u64,u64) install=fn(n,m){
    Slot[n] source;
    Slot[m] sibling;
    Buffer owner={ .front=source; .spare=sibling; };
    slots=owner.front;
    backup=owner.spare;
};
install(3,5);
if(core.array_len(&slots)!=3){core.system_panic();};
if(core.array_len(&backup)!=5){core.system_panic();};
unit() wipe=fn { slots=[]; backup=[]; };
wipe();
if(core.array_len(&backup)!=0){core.system_panic();};
if(core.array_len(&slots)!=0){core.system_panic();};
%%end
