%%start
unit() consume = fn {
    u8[2] stack = [1, 2];
    core.free(&stack);
};
consume();
%%end
