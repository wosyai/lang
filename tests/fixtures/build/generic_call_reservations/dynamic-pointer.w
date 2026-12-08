%%start
u64 count = 2;
i32 current = 21;
*?i32[count] slots;
i32 amount = unsafe {
    slots[0] = &?current;
    *?i32 address = slots[0];
    core.load<i32>(address)
};
if (amount != 21 || core.array_len(&slots) != count) {
    core.system_panic();
};
%%end
