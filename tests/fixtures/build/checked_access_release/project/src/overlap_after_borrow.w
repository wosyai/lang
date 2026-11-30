%%start
unit() example = fn {
    u8[2] bytes = [7,8];
    *u8 keep = &bytes[0];
    bytes[0] = 9;
    if (*keep != 7) { core.system_panic(); };
};
example();
%%end
