%%start
struct Envelope { u64[] storage; u64 stamp; }
u64(u64) factory = fn(i) { i };
u64(u64) opaque = fn(n) { n };
unit(bool,bool,u64,u64,u64,u64,u64,u64,u64) inspect = fn(one, two, first, second, third, origin, prior, index, confirm) {
    u64[] original = [factory; first];
    Envelope staged = { .storage = original; .stamp = 7; };
    u64 early = staged.storage[origin];
    if (one) {
        u64[] replacement = [factory; second];
        staged.storage = replacement;
    } else {};
    Envelope middle = staged;
    middle.storage[prior] = early;
    u64 sample = middle.storage[prior];
    if (two) {
        u64[] replacement = [factory; third];
        middle.storage = replacement;
    } else {};
    Envelope last = middle;
    last.storage[index] = sample;
    u64 value = last.storage[index];
    // RETIREMENT_WITNESS
    Envelope retired = last;
    retired.storage[confirm] = value;
};
%%end
