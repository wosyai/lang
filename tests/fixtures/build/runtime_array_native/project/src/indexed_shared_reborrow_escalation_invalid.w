%%start
struct Row { u64 marker; u64[] child; }
unit(*!(u64[]),u64,u64) _put = fn(view,index,value) { (*view)[index] = value; };
u64(*(u64[]),u64) _see = fn(view,index) { (*view)[index] };
u64(u64,u64,u64,u64,u64,u64) run = fn(count,left_size,right_size,i,j,value) {
    Row[count] rows;
    u64[left_size] left;
    rows[0].child = left;
    u64[right_size] right;
    rows[1].child = right;
    u64 next = value + 1;
    _put(&!rows[0].child, i, value);
    _put(&!rows[1].child, j, next);
    *(u64[]) a = &rows[0].child;
    *(u64[]) b = &rows[1].child;
    _put(&!(*a), i, next);
    u64 seen_a = _see(&(*a), i);
    u64 seen_b = _see(&(*b), j);
    seen_a + seen_b + (*a)[i] + (*b)[j]
};
if (run(3,5,7,4,6,202) != 810) { core.system_panic(); };
%%end
