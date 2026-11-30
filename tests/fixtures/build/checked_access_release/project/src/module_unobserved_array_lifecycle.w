%%start
u64 calls = 0;
u64(u64) adjusted = fn(count) {
    calls = calls + 1;
    count + 2
};
u8[](u64) make = fn(count) {
    u8[adjusted(count)] values;
    values
};
u8[](u64) saved = make;
u8[] from_call = saved(3);
u64 initial = 3;
u8[initial] from_allocation;
unsafe {
    *?u8 replacement = core.alloc(5, 1);
    if (replacement == null) { core.system_panic(); };
    core.free(&from_allocation);
    core.rebind(&from_allocation, replacement, 5);
};
if (calls != 1) { core.system_panic(); };
%%end
