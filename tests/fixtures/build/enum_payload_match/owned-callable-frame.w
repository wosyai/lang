%%start
enum Data { empty; deferred(u64()); }
u64(Data) inspect = fn(incoming) {
    match (incoming) {
        empty { 0 }
        deferred(invoke) { invoke() }
    }
};
Data(u64) make = fn(amount) {
    u64() read = fn { amount };
    Data::deferred(read)
};
u64(Data) consumer = inspect;
Data(u64) factory = make;
Data sample = factory(7);
if (consumer(sample) != 7) { core.system_panic(); };
%%end
