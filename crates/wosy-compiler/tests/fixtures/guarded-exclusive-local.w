%%start
u64(u64) observe = fn(flag) {
    u64 a = 17;
    *!u64 out = if (flag == 1) { &!a } else { null };
    if (out != null) { *out = 31; };
    a
};
if (observe(1) != 31) { core.system_panic(); };
if (observe(0) != 17) { core.system_panic(); };
%%end
