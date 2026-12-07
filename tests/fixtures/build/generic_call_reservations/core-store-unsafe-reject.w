%%start
i32 value = 7;
*?i32 address = unsafe { &?value };
core.store<i32>(address, 42);
%%end
