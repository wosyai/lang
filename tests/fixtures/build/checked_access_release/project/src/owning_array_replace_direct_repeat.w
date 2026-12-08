%%start
struct Row { u64 marker; u64[] child; }
u64(bool,u64,u64,u64,u64) work = fn(change,count,old_len,new_len,index) {
    Row[count] rows;
    u64[old_len] original;
    rows[0].child = original;
    u64 next_count = if (change) { count + 2 } else { count + 1 };
    Row[next_count] next;
    u64[new_len] other;
    other[new_len - 1] = 73;
    next[0].child = other;
    rows = next;
    Row[next_count + 1] later;
    u64[new_len + 1] third;
    third[new_len - 1] = 73;
    later[0].child = third;
    rows = later;
    Row[] successor = rows;
    Row[] endpoint = successor;
    *(u64[]) view = &endpoint[0].child;

    u64 actual_count = core.array_len(&endpoint);
    u64 position = index + actual_count;
    (*view)[position]
};
if (work(true,3,5,7,0) != 73) { core.system_panic(); };
if (work(false,3,5,7,1) != 73) { core.system_panic(); };
%%end
