%%start
u32 result = unsafe {
    u32 local = 13;
    *?u32 address = &?local;
    u32 old = (*?address = 42);
    u32 updated = *?address;
    if (old != 13) { core.system_panic(); };
    updated
};
if (result != 42) { core.system_panic(); };
%%end
