%%start
u8(u8[]) consume = fn(values) {
    u8 saved = values[1];
    core.free(&values);
    saved
};
u8[] data = [3, 7];
if (consume(data) != 7) { core.system_panic(); };
%%end
