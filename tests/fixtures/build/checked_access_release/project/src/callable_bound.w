%%start
u8(u64) dispatch = fn(index) {
    u8()[2] operations = [fn() { 7 }, fn() { 8 }];
    operations[index]()
};
dispatch(2);
%%end
