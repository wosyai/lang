%%start
struct Cell { u8[] payload; }
struct Holder { Cell cell; u32 status; }
u32 writes = 0;
Cell() make_cell = fn {
    writes += 1;
    { .payload = [7, 19] }
};
unit() exercise = fn {
    Cell original = make_cell();
    Holder container =? { .cell = original, .status = 207 };
    if (&container == null) { core.system_panic(); } else {
        if (container.cell.payload[1] != 19 || container.status != 207 || writes != 1) { core.system_panic(); };
    };
};
exercise();
%%end
