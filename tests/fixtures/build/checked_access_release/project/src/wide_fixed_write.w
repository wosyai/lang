%%start
unit(u64) write = fn(index) {
    u8[2] values = [7,8];
    values[index] = 29;
};
write(4294967296);
%%end
