%%start
u32 evaluations = 0;
u64() selected = fn {
    evaluations += 1;
    0
};
unit() nested = fn {
    u8[][] grid = [[7, 11], [17, 19]];
    core.free(&grid[selected()]);
    if (evaluations != 1) { core.system_panic(); };
};
nested();
%%end
