%%start
u64()[2][2] rows = [
    fn(row) {
        [fn(column) { fn() { row * 10 + column } }; 2]
    };
    2
];
if (rows[1][0]() != 10 || rows[0][1]() != 1 || rows[1][1]() != 11) {
    core.system_panic();
};
%%end
