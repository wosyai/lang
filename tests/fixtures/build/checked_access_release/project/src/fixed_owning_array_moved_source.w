%%start
struct Row { u64 marker; u64[] child; }
u64(u64,u64) use_array = fn(count,index) {
    u64[count] child;
    child[0] = 29;
    Row[1] rows = [{ .marker = 29; .child = child; }];
    Row[1] moved = rows;

    moved[index].marker + rows[index].marker
};
if (use_array(3,0) != 29) { core.system_panic(); };
%%end
