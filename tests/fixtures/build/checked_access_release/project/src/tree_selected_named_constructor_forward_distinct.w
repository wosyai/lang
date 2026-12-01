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
Row[](u64,u64) _other = fn(count, child_count) {
    Row[count + 1] rows;
    u64[child_count + 2] child;
    child[child_count + 1] = 81;
    u64[child_count + 3] extra;
    extra[0] = 97;
    rows[2].child = extra;
    rows[0].child = child;
    rows
};
Row[](u64,u64) _relay = fn(count, child_count) {
    Row[] rows = _make(count, child_count);
    rows
};
Row[](u64,u64) make = _make;
Row[](u64,u64) relayed = _relay;
u64(u64,u64,u64) consume = fn(count, child_count, index) {
    Row[] rows = make(count, child_count);
    *(u64[]) child = &rows[0].child;
    (*child)[index]
};
u64(u64,u64,u64) consume_relayed = fn(count, child_count, index) {
    Row[] rows = relayed(count, child_count);
    *(u64[]) child = &rows[0].child;
    (*child)[index]
};
u64(u64,u64,u64) direct = fn(count, child_count, index) {
    Row[] rows = _relay(count, child_count);
    *(u64[]) child = &rows[0].child;
    (*child)[index]
};
if (direct(3,5,0) != 73) { core.system_panic(); };
bool selected = false;
if (selected) { make = _alternate; };
if (consume(3,5,0) != 73) { core.system_panic(); };
selected = true;
if (selected) { make = _alternate; };
if (consume(3,5,6) != 81) { core.system_panic(); };
if (consume_relayed(3,5,0) != 73) { core.system_panic(); };
relayed = _other;
if (consume_relayed(3,5,6) != 81) { core.system_panic(); };
%%end
