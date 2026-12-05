%%start
struct copy Cell { u8 tag; u64 value; }
struct Row { u64 marker; Cell[] child; }
unit(*!(Cell[]),u64,u64) _store = fn(view,index,value) { (*view)[index].value = value; };
generic T;
*u64(*(Cell[]),u64) child = fn(view,index) { *u64 local = &(*view)[index].value; local };
u64(u64,u64,u64,u64) run = fn(count,extent,index,sentinel) {
    Row[count] rows;
    Cell[extent] backing;
    rows[0].child = backing;
    _store(&!rows[0].child,index,sentinel);
    *(Cell[]) parent = &rows[0].child;
    *u64 selected = child<bool>(&(*parent),index);
    u64 observed = *selected;
    unsafe { core.free(&rows[0].child); };
    observed
};
if (run(4,7,6,97) != 97) { core.system_panic(); };
%%end
