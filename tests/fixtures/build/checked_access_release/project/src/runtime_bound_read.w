%%start
u8(u64,u64) read = fn(count,index) {
    u8[count] values;
    values[0] = 7;
    values[index]
};
read(1,1);
%%end
