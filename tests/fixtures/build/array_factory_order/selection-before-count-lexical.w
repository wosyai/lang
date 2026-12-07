%%start
unit() verify = fn {
    u64(u64) initial = fn(index) { index + 12 };
    u64(u64) other = fn(index) { index + 18 };
    u64(u64) selected = initial;
    u64() choose_count = fn {
        selected = other;
        3
    };
    u64[] values = [selected; choose_count()];
    if (values[0] != 12 || values[2] != 14 || selected(0) != 18) { core.system_panic(); };
};
verify();
%%end
