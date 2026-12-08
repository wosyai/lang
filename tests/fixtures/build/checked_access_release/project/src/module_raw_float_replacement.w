%%start
u64 initial = 3;
f64[initial] values;
*?u8(u64) backing = fn(count) {
    unsafe { core.alloc(count * 8, 8) }
};
unit(*?u8,u64) replace = fn(next,count) {
    unsafe {
        if (next == null) { core.system_panic(); };
        core.free(&values);
        core.rebind(&values, next, count);
    };
};
u64 chosen = 5;
*?u8 raw = backing(chosen);
replace(raw,chosen);
if (core.array_len(&values) != chosen) { core.system_panic(); };
values[4] = 3.5;
if (values[4] != 3.5) { core.system_panic(); };
%%end
