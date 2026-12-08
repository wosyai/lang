%%start
i32 result = unsafe {
    i32[3] samples = [11, 38, 5];
    *?i32 origin = &?samples[0];
    i64 amount = 1;
    *?i32 middle = origin + amount;
    *?i32 again = middle - amount;
    i64 distance = middle - origin;
    i64 reversed = again - middle;
    if (distance != 1) { core.system_panic(); };
    i64 neg_one = 0 - 1;
    if (reversed != neg_one) { core.system_panic(); };
    core.load<i32>(middle)
};
if (result != 38) { core.system_panic(); };
%%end
