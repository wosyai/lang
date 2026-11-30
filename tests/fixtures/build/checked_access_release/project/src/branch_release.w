%%start
u8(u64,bool) example = fn(count,release) {
    u8[count] bytes;
    bytes[0] = 7;
    if (release) {
        unsafe { core.free(&bytes); };
        0
    } else {
        bytes[0]
    }
};
if (example(2,true) != 0 || example(3,false) != 7) { core.system_panic(); };
%%end
