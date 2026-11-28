typedef unsigned long long u64;

enum { capacity = 16 };
static _Alignas(64) u64 pool[2][capacity];
static const u64 untouched = 0xbad0cafeULL;
static unsigned allocations, releases, live, peak, expected_allocations;
static unsigned counts[2], origin, index, confirm;

static void ensure(int ok) {
    if (!ok) __builtin_trap();
}

void *__wosy_core_alloc(u64 size, u64 alignment) {
    ensure(allocations < expected_allocations && size == counts[allocations] * sizeof(u64));
    ensure(alignment == _Alignof(u64));
    ++live;
    if (live > peak) peak = live;
    return pool[allocations++];
}

void __wosy_core_free(void *pointer) {
    ensure(live && releases < allocations && pointer == pool[releases]);
    for (unsigned i = 0; i < capacity; ++i) {
        u64 expected = untouched;
#ifdef ORDINARY
        if (i == index) expected = 7;
#else
        if (i < counts[releases]) {
            expected = i;
            if (releases + 1 == expected_allocations && (i == index || i == confirm))
                expected = origin;
        }
#endif
        ensure(pool[releases][i] == expected);
        pool[releases][i] = untouched;
    }
    ++releases;
    --live;
}

void __wosy_core_system_panic(void) { __builtin_trap(); }

static void begin(unsigned first, unsigned second, unsigned count) {
    counts[0] = first;
    counts[1] = second;
    expected_allocations = count;
    allocations = releases = live = peak = 0;
    for (unsigned a = 0; a < 2; ++a)
        for (unsigned i = 0; i < capacity; ++i) pool[a][i] = untouched;
}

static void end(void) {
    ensure(allocations == expected_allocations && releases == allocations && !live);
    ensure(peak == expected_allocations);
}

#ifdef ORDINARY
extern u64 wosy_ordinary(u64 count, u64 index);
#else
extern void wosy_qualification(int take, u64 first, u64 second, u64 origin, u64 index, u64 confirm);

static void qualified(int take, unsigned first, unsigned second, unsigned source, unsigned probe) {
    unsigned selected = take ? second : first;
    begin(first, second, take ? 2 : 1);
    origin = source;
    index = selected - 1;
    confirm = probe;
    ensure(origin < first && confirm < selected && origin != index && origin != confirm && confirm != index);
    wosy_qualification(take, first, second, origin, index, confirm);
    end();
}
#endif

int check(void) {
#ifdef ORDINARY
    begin(3, 0, 1);
    index = 2;
    ensure(wosy_ordinary(3, index) == 7);
    end();
    begin(10, 0, 1);
    index = 4;
    ensure(wosy_ordinary(10, index) == 7);
    end();
#else
    qualified(0, 4, 7, 1, 2);
    qualified(0, 8, 3, 2, 4);
    qualified(1, 4, 9, 1, 2);
    qualified(1, 10, 4, 2, 1);
#endif
    return 0;
}

#ifndef WASI
int main(void) { return check(); }
#endif
