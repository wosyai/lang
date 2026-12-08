typedef unsigned long long u64;
enum { capacity = 16 };
static _Alignas(32) u64 pool[capacity];
static const u64 untouched = 0xdecafbadULL;
static unsigned attempts, releases, count, selected;
static int absent;
static int live;

static void ensure(int ok) {
    if (!ok) __builtin_trap();
}

void *__wosy_core_alloc(u64 size, u64 alignment) {
    ensure(size == count * sizeof(u64) && alignment == _Alignof(u64) && attempts == 0);
    ++attempts;
    if (absent) return (void *)0;
    live = 1;
    return pool;
}

void __wosy_core_free(void *pointer) {
    ensure(live && pointer == pool && releases == 0);
    for (unsigned i = 0; i < capacity; ++i)
        ensure(pool[i] == (i == selected ? 73 : untouched));
    ++releases;
    live = 0;
}

void __wosy_release_proven_owner(void *address) {
    __wosy_core_free(address);
}


void __wosy_core_system_panic(void) { __builtin_trap(); }

extern u64 wosy_ordinary_fallible(u64 count, u64 start);

static void row(unsigned length, unsigned start, int fail) {
    ensure(start + 1 < length);
    count = length;
    selected = start + 1;
    absent = fail;
    attempts = releases = 0;
    for (unsigned i = 0; i < capacity; ++i) pool[i] = untouched;
    ensure(wosy_ordinary_fallible(count, start) == (absent ? 99 : (count ^ 73u)));
    ensure(attempts == 1 && releases == !absent && !live);
    if (absent) {
        for (unsigned i = 0; i < capacity; ++i) ensure(pool[i] == untouched);
    }
}

int check(void) {
    row(5, 2, 1);
    row(4, 2, 0);
    row(9, 7, 0);
    row(10, 3, 1);
    row(11, 5, 0);
    return 0;
}

#ifndef WASI
int main(void) { return check(); }
#endif
