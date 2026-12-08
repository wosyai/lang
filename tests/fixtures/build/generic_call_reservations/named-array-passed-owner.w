%%start
unit(u8[]) consume = fn(values) {
    u8[] moved = values;
    core.free(&moved);
};
u8[] test = [1,2];
consume(test);
%%end
