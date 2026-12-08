%%start
struct Child { *!u64 value; }
struct Parent { Child child; *!u64 sibling; }
Parent(*!u64,*!u64) _make = fn(left,right) {
    Parent whole = { .child = { .value = left; }; .sibling = right; };
    whole
};
*!u64(*!u64,*!u64,u64) _pick = fn(left,right,flag) {
    Parent whole = _make(left,right);
    if (flag == 0) { whole.child.value } else { whole.sibling }
};
u64(u64) observe = fn(flag) {
    u64 a = 17; u64 b = 23;
    *!u64 out = _pick(&!a,&!b,flag); *out = 31;
    100 * a + b
};
if (observe(0) != 3123) { core.system_panic(); };
if (observe(1) != 1731) { core.system_panic(); };
%%end
