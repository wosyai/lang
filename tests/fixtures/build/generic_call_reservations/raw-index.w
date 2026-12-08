%%start
i32 result = unsafe {
    i32[3] entries = [11, 17, 23];
    *?i32 pointer = &?entries[0];
    pointer[1] = 42;
    i32 second = pointer[1];
    second
};
if (result != 42) { core.system_panic(); };
%%end
