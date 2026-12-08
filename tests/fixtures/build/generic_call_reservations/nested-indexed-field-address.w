%%start
struct Row { u32 value; u32 sibling; }
u64 calls = 0;
u64() index = fn { calls += 1; 1 };
unit(*!u32) update = fn(address) { *address = 19; };
unit() exercise = fn {
    Row[2] rows = [{ .value = 7, .sibling = 11 }, { .value = 13, .sibling = 17 }];
    update(&!rows[index()].value);
    if (rows[0].value != 7 || rows[1].value != 19 || rows[1].sibling != 17 || calls != 1) {
        core.system_panic();
    };
};
exercise();
%%end
