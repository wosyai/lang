%%start
data = namespace dynamic_element_fixture "src/data.w";
u64 count = 2;
data.Record[count] rows;
data.Record payload = { .answer = 42 };
rows[0] = payload;
u32 answer = rows[0].answer;
if (answer != 42 || core.array_len(&rows) != count) {
    core.system_panic();
};
%%end
