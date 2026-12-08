%%start
struct Leaf { u64[] payload; }
struct Branch { Leaf[] tips; }
u64(u64) factory = fn(index) { index + 10 };
*u64(u64,u64) _make = fn(count,index) {
    Branch[count + 1] root;
    Leaf[count + 2] leaves;
    u64[] selected = [factory; count];
    u64 sibling_count = count + 3;
    u64[] sibling = [factory; sibling_count];
    leaves[0].payload = selected;
    leaves[1].payload = sibling;
    root[0].tips = leaves;
    &root[0].tips[0].payload[index]
};
u64(u64,u64) observe = fn(count,index) {
    *u64 result = _make(count,index);
    if (result == null) { 0 } else { *result }
};
%%end
