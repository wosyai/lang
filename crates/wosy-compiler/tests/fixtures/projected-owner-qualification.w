%%start
struct Envelope { u64[] storage; u64 stamp; }
u64(u64) factory = fn(i) { i };
unit(bool,u64,u64,u64,u64,u64) inspect = fn(take, first, second, origin, index, confirm) {
    u64[] original = [factory; first];
    Envelope local = { .storage = original; .stamp = 7; };
    u64 sample = local.storage[origin];
    if (take) {
        u64[] replacement = [factory; second];
        local.storage = replacement;
    } else {};
    local.storage[index] = sample;
    u64 final_value = local.storage[index];
    local.storage[confirm] = final_value;
};
%%end
