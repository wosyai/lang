%%start
bool(bool) _check = fn(v) { v };
u64(u64) observe = fn(flag) {
    u64 a = 17;
    *!u64 out = if (flag == 1) { &!a } else { null };
    *!u64 joined = if (flag == 1) { out } else { out };
    *!u64 final = if (flag == 1) { joined } else { joined };
    if (_check(final != null)) {
        *u64 view = &*final;
        u64 old = *view;
        *final = old + 14;
    };
    a
};
if (observe(1) != 31) { core.system_panic(); };
if (observe(0) != 17) { core.system_panic(); };
%%end
