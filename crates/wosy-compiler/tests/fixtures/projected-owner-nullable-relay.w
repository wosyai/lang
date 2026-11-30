%%start
struct Leaf { u64[] payload; }
struct Branch { Leaf[] tips; }
u64(u64) first_factory = fn(index) { index + 10 };
u64(u64) second_factory = fn(index) { index + 20 };
*!u64(*!u64,u64,u64) _choose = fn(input,count,selector) {
    *!u64(u64)[2] slots = [fn(count) {
        Branch[count + 1] root;
        Leaf[count + 2] leaves;
        u64[] selected = [first_factory; count];
        u64 sibling_count = count + 3;
        u64[] sibling = [first_factory; sibling_count];
        leaves[0].payload = selected;
        leaves[1].payload = sibling;
        root[0].tips = leaves;
        &!root[0].tips[0].payload[0]
    }, fn(count) {
        Branch[count + 1] root;
        Leaf[count + 2] leaves;
        u64[] selected = [second_factory; count + 1];
        u64 sibling_count = count + 3;
        u64[] sibling = [first_factory; sibling_count];
        leaves[0].payload = selected;
        leaves[1].payload = sibling;
        root[0].tips = leaves;
        &!root[0].tips[0].payload[0]
    }];
    if (selector == 0) { if (count == 0) { null } else { slots[0](count) } } else { input }
};
*!u64(*!u64,u64) _relay = fn(input,count) { if (count == 1) { null } else { _choose(input,count,0) } };
u64(u64,u64,u64) observe = fn(left,right,selector) {
    u64[2] original = [71,83];
    *!u64 result = _relay(&!original[0],left);
    *!u64 other = _relay(&!original[1],right);
    *!u64 moved = if (selector == 0) { *!u64 local = result; local } else { other };
    u64 seen = if (moved == null) { 0 } else { *moved = 37; *moved };
    seen + 100 * original[0] + 10000 * original[1]
};
if (observe(0,0,0) != 837100) { core.system_panic(); };
if (observe(0,0,1) != 837100) { core.system_panic(); };
if (observe(1,1,0) != 837100) { core.system_panic(); };
if (observe(1,1,1) != 837100) { core.system_panic(); };
if (observe(0,2,0) != 837100) { core.system_panic(); };
if (observe(0,2,1) != 837137) { core.system_panic(); };
if (observe(2,0,0) != 837137) { core.system_panic(); };
if (observe(2,0,1) != 837100) { core.system_panic(); };
if (observe(1,2,0) != 837100) { core.system_panic(); };
if (observe(1,2,1) != 837137) { core.system_panic(); };
if (observe(2,1,0) != 837137) { core.system_panic(); };
if (observe(2,1,1) != 837100) { core.system_panic(); };
if (observe(2,3,0) != 837137) { core.system_panic(); };
if (observe(2,3,1) != 837137) { core.system_panic(); };
%%end
