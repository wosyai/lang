%%start
struct Row { u64 marker; u64[] child; }
u64(u64,u64) use_array = fn(count,index) {
    u64[count] child;
    child[0] = 29;
    u64[count + 1] other;
    other[0] = 31;
    Row[2] rows = [{ .marker = 11; .child = child; }, { .marker = 29; .child = other; }];
    Row[2] moved = rows;

    core.array_len(&moved) + moved[index].marker
};
if (use_array(3,1) != 31) { core.system_panic(); };
%%end
