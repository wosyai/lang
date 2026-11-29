%%start
struct Leaf { u64[] payload; }
struct Branch { Leaf[] tips; }
u64(u64) first_factory = fn(index) { index + 10 };
u64(u64) second_factory = fn(index) { index + 20 };
u64(u64,u64) observe = fn(count,selector) {
    Branch[](u64)[2] slots = [fn(count) {
        Branch[count + 1] root;
        Leaf[count + 2] leaves;
        u64[] selected = [first_factory; count];
        u64 sibling_count = count + 3;
        u64[] sibling = [first_factory; sibling_count];
        leaves[0].payload = selected;
        leaves[1].payload = sibling;
        root[0].tips = leaves;
        root
    }, fn(count) {
        Branch[count + 1] root;
        Leaf[count + 2] leaves;
        u64[] selected = [second_factory; count + 1];
        u64 sibling_count = count + 3;
        u64[] sibling = [first_factory; sibling_count];
        leaves[0].payload = selected;
        leaves[1].payload = sibling;
        root[0].tips = leaves;
        root
    }];
    Branch[](u64) selected = slots[selector];
    Branch[] incoming = selected(count);
    *(u64[]) first = &incoming[0].tips[0].payload;
    *(u64[]) second = &incoming[0].tips[1].payload;
    (*first)[0] + (*second)[0]
};
%%end
