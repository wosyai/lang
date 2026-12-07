%%start
enum Data { none; item(u8,u8); }
Data(bool) produce = fn(flag) {
    if (flag) { Data::item(3,8) } else { Data.none }
};
u8(Data) read = fn(input) {
    match (input) { none { 0 } item(left,right) { left + right } }
};
Data(bool) producer = produce;
u8(Data) consumer = read;
Data payload = producer(true);
Data empty = producer(false);
if (consumer(payload) != 11 || consumer(empty) != 0) { core.system_panic(); };
%%end
