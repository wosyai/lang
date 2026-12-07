%%start
enum Data { bytes(u8[]); other(u8[]); }
u8(Data) inspect = fn(sample) {
    u8[] selected = match (sample) { bytes(value) { value } other(value) { value } };
    selected[1]
};
u8[] first = [fn(_) { 6 }; 2];
u8[] second = [fn(_) { 8 }; 2];
if (inspect(Data::bytes(first)) != 6 || inspect(Data::other(second)) != 8) { core.system_panic(); };
%%end
