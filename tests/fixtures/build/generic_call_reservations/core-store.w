%%start
i32 value = 7;
i32 read = unsafe {
    *?i32 address = &?value;
    core.store<i32>(address, 42);
    core.load<i32>(address)
};
if (value != 42 || read != 42) {
    core.system_panic();
};
%%end
