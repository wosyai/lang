%%start
u64 count = 3;
u8[count] bytes;
unsafe {
    *?u8 replacement = null;
    core.free(&bytes);
    core.rebind(&bytes, replacement, 5);
};
bytes[0] = 19;
%%end
