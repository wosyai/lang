%%start
u8(bool) inspect = fn(choose) {
    u8 old = 4;
    u8 intermediate = 5;
    u8 current = 6;
    *!u8 parent = &!old;
    if (choose) { parent = &!intermediate; };
    parent = &!current;
    *u8 reader = &(*parent);
    old = 7;
    if (old != 7) { core.system_panic(); };
    *reader
};
%%end
