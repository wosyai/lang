%%start
u64(i64) observe = fn(index) {
    u64[3] values = [7, 8, 9];
    values[index]
};
observe(2);
%%end
