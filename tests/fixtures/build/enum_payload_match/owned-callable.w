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
Data sample = make(7);
if (inspect(sample) != 7) { core.system_panic(); };
%%end
