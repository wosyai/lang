%%start
transform = overload {
    u32(u32) => fn(value) { value + 1 };
    u8(u8) => fn(value) { value + 2 };
};
u32(u32) wide = fn(value) { transform(value) };
u8(u8) narrow = fn(value) { transform(value) };
if (wide(707) != 708 || narrow(13) != 15) { core.system_panic(); };
%%end
