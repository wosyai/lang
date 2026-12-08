%%start
struct Row { u64[] child; }
Row[](u64,u64) _make = fn(count, child_count) {
    Row[count] rows;
    u64[child_count] child;
    child[0] = 73;
    rows[0].child = child;
    rows
};
Row[](u64,u64) _alternate = fn(count, child_count) {
    Row[count + 1] rows;
    u64[child_count + 2] child;
    child[child_count + 1] = 81;
    u64[child_count + 3] extra;
    extra[0] = 97;
    rows[1].child = extra;
    rows[0].child = child;
    rows
};
Row[](u64,u64) make = _make;
unit((Row[](u64,u64)),bool) choose = fn(candidate, wide) {
    if (wide) { make = candidate; } else { make = _make; };
};
unit((Row[](u64,u64)),bool) route = fn(candidate, wide) { choose(candidate, wide); };
u64((Row[](u64,u64)),bool,u64,u64,u64) consume = fn(candidate, wide, count, child_count, index) {
    route(candidate, wide);
    Row[] rows = make(count, child_count);
    *(u64[]) child = &rows[0].child;
    (*child)[index]
};
if (consume(_alternate,false,3,5,0) != 73) { core.system_panic(); };
if (consume(_alternate,true,3,5,6) != 81) { core.system_panic(); };
%%end
