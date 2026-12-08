%%start
unit() invalid = fn {
    *?u8 buffer;
    unsafe { buffer[1] = 7; };
};
invalid();
%%end
