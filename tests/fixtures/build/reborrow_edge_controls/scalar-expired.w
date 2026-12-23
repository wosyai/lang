%%start
u8(*!u8) read_byte = fn(value) { *value };
u8(*!u8, u8) finish = fn(value, previous) { *value + previous };
u8(u8) inspect = fn(first) {
    u8 scratch = 7;
    *!u8 view = &!scratch;
    u8 status = 0;
    bool discard = first != 0;
    if (first == 11) { u8 other = 9; view = &!other; };
    if (discard) { u8 outcome = read_byte(&!(*view)); status = finish(view, outcome); };
    status
};
if (inspect(13) != 14 || inspect(11) != 14) { core.system_panic(); };
%%end
