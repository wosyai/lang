%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] entries; }
bool(*!Buffer) present=fn(parent){
    *Buffer child=&(*parent);
    child!=null
};
*!Buffer absent=null;
bool observed=present(absent);
%%end
