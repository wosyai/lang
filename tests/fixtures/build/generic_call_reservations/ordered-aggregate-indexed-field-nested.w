%%start
struct copy Matrix { u8[2][2] entries; }
u32 trace = 0;
Matrix() make_matrix = fn {
    trace = trace * 10 + 1;
    Matrix produced = { .entries = [[2, 4], [8, 9]] };
    produced
};
u64() row_index = fn {
    trace = trace * 10 + 2;
    1
};
u64() col_index = fn {
    trace = trace * 10 + 3;
    0
};
u8() read_cell = fn { (make_matrix()).entries[row_index()][col_index()] };
u8 selected = read_cell();
if (selected != 8 || trace != 123) { core.system_panic(); };
%%end
