%%start
struct Leaf { u64[] payload; }
struct Branch { Leaf[] tips; }
u64(u64) factory = fn(index) { index + 10 };
Branch[](u64) _build = fn(count) {
    Branch[count + 1] root;
    Leaf[count + 2] leaves;
    u64[] selected = [factory; count];
    u64 sibling_count = count + 3;
    u64[] sibling = [factory; sibling_count];
    leaves[0].payload = selected;
    leaves[1].payload = sibling;
    root[0].tips = leaves;
    root
};
u64(u64,u64) observe = fn(count,index) {
    Branch[] incoming = _build(count);
    *(u64[]) first = &incoming[0].tips[0].payload;
    *(u64[]) second = &incoming[0].tips[1].payload;
    (*first)[index] + (*second)[0]
};
%%end
