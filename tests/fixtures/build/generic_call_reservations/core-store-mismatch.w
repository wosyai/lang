%%start
i32 value = 7;
unsafe {
    *?i32 address = &?value;
    u32 bits = 3;
    core.store<i32>(address, bits);
};
%%end
