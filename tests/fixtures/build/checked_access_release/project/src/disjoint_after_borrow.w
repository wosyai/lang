%%start
unit() example = fn {
    u8[2] bytes = [7,8];
    *u8 keep = &bytes[0];
    bytes[1] = 9;
    if (*keep != 7 || bytes[1] != 9) { core.system_panic(); };
};
example();
%%end
