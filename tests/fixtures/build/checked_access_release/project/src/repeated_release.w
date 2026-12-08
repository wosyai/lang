%%start
unit(u64) example = fn(count) {
    u8[count] bytes;
    bytes[0] = 7;
    unsafe { core.free(&bytes); core.free(&bytes); };
};
example(2);
%%end
