%%start
u32(*u32) read = fn(address) {
    unsafe { *?address }
};
%%end
