%%start
struct Row { u64 marker; u64[] child; }
unit(*!(u64[]),u64,u64) _put = fn(view,index,value) { (*view)[index] = value; };
u64(u64,u64,u64,u64,u64,u64) run = fn(count,left_size,right_size,i,j,value) {
    Row[count] rows;
    u64[left_size] left;
    rows[0].child = left;
    u64[right_size] right;
    rows[1].child = right;
    u64 next = value + 1;
    *!(u64[]) a = &!rows[0].child;
    *!(u64[]) b = &!rows[1].child;
    _put(&!(*a), i, value);
    _put(&!(*b), j, next);
    (*a)[i] + (*b)[j]
};
if (run(3,5,7,4,6,202) != 405) { core.system_panic(); };
%%end
