%%start
u64 count = 3;
i32[2][count] matrix;
matrix[1][0] = 19;
matrix[1][1] = 23;
i32 answer = matrix[1][0] + matrix[1][1];
if (answer != 42 || core.array_len(&matrix) != count) {
    core.system_panic();
};
%%end
