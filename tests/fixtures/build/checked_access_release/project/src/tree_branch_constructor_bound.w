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
Row[](bool,u64,u64) _select = fn(wide, count, child_count) {
    if (wide) { _alternate(count, child_count) } else { _make(count, child_count) }
};
Row[](bool,u64,u64) _plain = fn(wide, count, child_count) {
    if (wide) { _make(count, child_count) } else { _make(count, child_count) }
};
Row[](bool,u64,u64) make = _select;
u64(bool,u64,u64,u64) consume = fn(wide, count, child_count, index) {
    Row[] rows = make(wide, count, child_count);
    *(u64[]) child = &rows[0].child;
    (*child)[index]
};
if (consume(false,3,5,5) != 73) { core.system_panic(); };
if (consume(true,3,5,6) != 81) { core.system_panic(); };
make = _plain;
if (consume(true,3,5,0) != 73) { core.system_panic(); };
%%end
