%%start
unit(u64) example = fn(count) {
    u8[count] bytes;
    bytes[0] = 7;
    unsafe { core.free(&bytes); };
    if (bytes[0] != 7) { core.system_panic(); };
};
example(2);
%%end
