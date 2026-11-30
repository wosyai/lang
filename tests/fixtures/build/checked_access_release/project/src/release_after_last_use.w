%%start
unit(u64) example = fn(count) {
    u8[count] bytes;
    bytes[0] = 7;
    *u8 keep = &bytes[0];
    if (*keep != 7) { core.system_panic(); };
    unsafe { core.free(&bytes); };
};
example(2);
%%end
