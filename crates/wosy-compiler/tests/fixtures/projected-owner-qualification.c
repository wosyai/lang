typedef unsigned long long u64;

enum { capacity = 16 };
static _Alignas(64) u64 pool[3][capacity];
static const u64 untouched = 0xbad0cafeULL;
static unsigned allocations, releases, live, peak, expected_allocations;
static unsigned counts[3], origin, index, confirm;
#if defined(COMPOSED) || defined(RECURSIVE) || defined(LOAN_ONLY) || defined(TWO_FIELDS) || defined(PROJECTED_RETURN) || defined(CROSS_FIELD)
static u64 expected_cells[3][capacity];
#endif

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

#if defined(TWO_FIELDS) || defined(PROJECTED_RETURN_SIBLING) || defined(CROSS_FIELD)
static unsigned release_order[3];
#endif

void __wosy_core_free(void *pointer) {
    ensure(live && releases < allocations);
#if defined(TWO_FIELDS) || defined(PROJECTED_RETURN_SIBLING) || defined(CROSS_FIELD)
    unsigned id = release_order[releases];
#else
    unsigned id = releases;
#endif
    ensure(id < allocations && pointer == pool[id]);
    for (unsigned i = 0; i < capacity; ++i) {
        u64 expected = untouched;
#if defined(COMPOSED) || defined(RECURSIVE) || defined(LOAN_ONLY) || defined(TWO_FIELDS) || defined(PROJECTED_RETURN) || defined(CROSS_FIELD)
        expected = expected_cells[id][i];
#elif defined(ORDINARY)
        if (i == index) expected = 7;
#else
        if (i < counts[releases]) {
            expected = i;
            if (releases + 1 == expected_allocations && (i == index || i == confirm))
                expected = origin;
        }
#endif
        ensure(pool[id][i] == expected);
        pool[id][i] = untouched;
    }
    ++releases;
    --live;
}

void __wosy_release_proven_owner(void *address) {
    __wosy_core_free(address);
}


void __wosy_core_system_panic(void) { __builtin_trap(); }

static void begin(unsigned first, unsigned second, unsigned count) {
    counts[0] = first;
    counts[1] = second;
    expected_allocations = count;
    allocations = releases = live = peak = 0;
    for (unsigned a = 0; a < 3; ++a)
        for (unsigned i = 0; i < capacity; ++i) pool[a][i] = untouched;
}

static void end(void) {
    ensure(allocations == expected_allocations && releases == allocations && !live);
#ifdef TWO_FIELDS
    ensure(peak == expected_allocations);
#else
    ensure(peak == (expected_allocations > 1 ? 2 : 1));
#endif
}

#ifdef PROJECTED_RETURN
extern u64 wosy_projected_return(u64 length, u64 index);

static void returned(unsigned count, unsigned index) {
    ensure(index < count);
#ifdef PROJECTED_RETURN_SIBLING
    begin(count, count + 2, 2);
    release_order[0] = 1;
    release_order[1] = 0;
    for (unsigned i = 0; i < capacity; ++i)
        expected_cells[1][i] = i < count + 2 ? i : untouched;
    expected_cells[1][0] = 17;
#else
    begin(count, 0, 1);
#endif
    for (unsigned i = 0; i < capacity; ++i)
        expected_cells[0][i] = i < count ? i : untouched;
    expected_cells[0][index] = 97;
    ensure(wosy_projected_return(count, index) == 97);
    end();
}
#elif defined(CROSS_FIELD)
extern u64 wosy_cross_field(int change, u64 left, u64 right, u64 index);

static void cross_field(int change, unsigned left, unsigned right, unsigned at) {
    ensure(at < left);
    begin(left, right, 2);
    release_order[0] = 1;
    release_order[1] = 0;
    for (unsigned a = 0; a < 2; ++a)
        for (unsigned i = 0; i < capacity; ++i)
            expected_cells[a][i] = i < counts[a] ? i : untouched;
    expected_cells[0][at] = 71;
    ensure(wosy_cross_field(change, left, right, at) == 71);
    end();
}
#elif defined(TWO_FIELDS)
extern void wosy_two_fields(int change, u64 left, u64 right, u64 fresh, u64 i, u64 j, u64 sentinel);

static void fields(int change, unsigned left, unsigned right, unsigned fresh, unsigned i, unsigned j) {
    begin(left, right, change ? 3 : 2);
    counts[2] = fresh;
    unsigned current = change ? 2 : 0;
    ensure(i < counts[current] && j < right && j != 0);
    for (unsigned a = 0; a < expected_allocations; ++a)
        for (unsigned n = 0; n < capacity; ++n)
            expected_cells[a][n] = n < counts[a] ? n : untouched;
#ifdef INDEXED_PARTIAL
    expected_cells[0][0] = 91;
#endif
    expected_cells[1][j] = 57;
    expected_cells[1][0] = 57;
    expected_cells[current][i] = 57;
    release_order[0] = 0;
    release_order[1] = change ? 2 : 1;
    release_order[2] = 1;
    wosy_two_fields(change, left, right, fresh, i, j, 57);
    end();
}
#elif defined(LOAN_ONLY)
extern void wosy_one_loan(u64 count, u64 index, u64 steps);
extern void wosy_two_loans(u64 count, u64 first, u64 first_steps, u64 second, u64 second_steps);

static void expect_loan(unsigned count, unsigned start, unsigned steps) {
    ensure(start < count && steps <= count - start);
    for (unsigned i = 0; i < steps; ++i)
        expected_cells[0][start + i] = steps - i;
}

static void loan_only(unsigned count, unsigned first, unsigned first_steps,
                      unsigned second, unsigned second_steps, int doubled) {
    begin(count, 0, 1);
    for (unsigned i = 0; i < capacity; ++i)
        expected_cells[0][i] = i < count ? i : untouched;
    expect_loan(count, first, first_steps);
    if (doubled) {
        expect_loan(count, second, second_steps);
        wosy_two_loans(count, first, first_steps, second, second_steps);
    } else {
        wosy_one_loan(count, first, first_steps);
    }
    end();
}
#elif defined(RECURSIVE)
extern void wosy_recursive(u64 count, u64 index, u64 remaining);

static void recursive(unsigned count, unsigned start, unsigned steps) {
    ensure(start < count && steps <= count - start);
    begin(count, 0, 1);
    for (unsigned i = 0; i < capacity; ++i)
        expected_cells[0][i] = i < count ? i : untouched;
    for (unsigned i = 0; i < steps; ++i)
        expected_cells[0][start + i] = steps - i;
    expected_cells[0][0] = expected_cells[0][start];
    wosy_recursive(count, start, steps);
    end();
}
#elif defined(COMPOSED)
extern void wosy_composed(int one, int two, u64 first, u64 second, u64 third,
                         u64 origin, u64 prior, u64 index, u64 confirm);

static void composed(int one, int two, unsigned first, unsigned second, unsigned third,
                     unsigned from, unsigned prior, unsigned probe) {
    unsigned middle = one ? 1 : 0;
    unsigned final = middle + (unsigned)two;
    begin(first, one ? second : third, final + 1);
    counts[2] = third;
    ensure(from < first && prior < counts[middle] && probe < counts[final] - 1);
    origin = from;
    index = counts[final] - 1;
    confirm = probe;
    ensure(origin != prior && origin != index && origin != confirm);
    for (unsigned a = 0; a <= final; ++a)
        for (unsigned i = 0; i < capacity; ++i)
            expected_cells[a][i] = i < counts[a] ? i : untouched;
    expected_cells[middle][prior] = origin;
    expected_cells[final][index] = origin;
    expected_cells[final][confirm] = origin;
    wosy_composed(one, two, first, second, third, origin, prior, index, confirm);
    end();
}
#elif defined(ORDINARY)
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
#ifdef PROJECTED_RETURN
    returned(3, 2);
    returned(12, 10);
    returned(7, 6);
#elif defined(CROSS_FIELD)
    cross_field(0, 4, 9, 3);
    cross_field(1, 9, 4, 8);
#elif defined(TWO_FIELDS)
    fields(0, 4, 9, 8, 3, 7);
    fields(0, 9, 4, 5, 8, 2);
    fields(1, 4, 6, 10, 9, 5);
    fields(1, 12, 8, 3, 2, 7);
#elif defined(LOAN_ONLY)
    loan_only(5, 1, 0, 0, 0, 0);
    loan_only(7, 6, 1, 0, 0, 0);
    loan_only(9, 6, 3, 0, 0, 0);
    loan_only(12, 1, 2, 9, 3, 1);
    loan_only(8, 5, 3, 1, 0, 1);
    loan_only(10, 2, 0, 6, 4, 1);
#elif defined(RECURSIVE)
    recursive(5, 2, 0);
    recursive(7, 6, 1);
    recursive(9, 6, 3);
#elif defined(COMPOSED)
    composed(0, 0, 6, 12, 8, 1, 3, 2);
    composed(0, 1, 9, 7, 4, 2, 5, 1);
    composed(1, 0, 5, 8, 12, 1, 2, 4);
    composed(1, 1, 7, 4, 10, 2, 1, 5);
#elif defined(ORDINARY)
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
