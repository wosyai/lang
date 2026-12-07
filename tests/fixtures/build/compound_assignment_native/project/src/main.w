%%start
data = namespace compound_assignment_native "src/data.w";

bool rhs_ready = false;
bool selector_saw_rhs = false;
u64 calls = 0;

u8() amount = fn {
    rhs_ready = true;
    3
};
u64() select_item = fn {
    calls = calls + 1;
    selector_saw_rhs = rhs_ready;
    1
};

struct Holder { i16 number; }

unit() exercise = fn {
    u8[2] items = [11, 22];
    u8 old_item = (items[select_item()] += amount());
    if (old_item != 22 || calls != 1 || !selector_saw_rhs || items[0] != 11 || items[1] != 25) {
        core.system_panic();
    };

    u8 counter = 7;
    *!u8 writer = &!counter;
    *writer += 2;
    if (*writer != 9) {
        core.system_panic();
    };

    Holder holder = { .number = -9; };
    i16 old_field = (holder.number /= 2);
    if (old_field != -9 || holder.number != -4) {
        core.system_panic();
    };

    u8 large = 200;
    large /= 2;
    if (large != 100) {
        core.system_panic();
    };

    f32 decimal = 2.5;
    decimal *= 2.0;
    decimal -= 1.0;
    if (decimal != 4.0) {
        core.system_panic();
    };

    data.exported += 3;
    u8 old_global = (data.exported -= 4);
    if (old_global != 11 || data.exported != 7) {
        core.system_panic();
    };
};

exercise();
%%end
