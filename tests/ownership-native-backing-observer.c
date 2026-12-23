/* Test-only link observer. The unmodified generated runtime chooses the
 * backing pointer and still performs the real allocation and release. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void *__real___wosy_core_alloc(uint64_t, uint64_t);
extern void *__real_malloc(size_t);
extern void __real_free(void *);

/* Three marked allocations are made by the Wosy fixture, in source order. */
static uintptr_t bases[3];
static unsigned char live[3];
static unsigned count, releasing, release_ids[3];
static int current = -1;

void *__wrap_malloc(size_t bytes) {
    void *base = __real_malloc(bytes);
    if (current >= 0) {
        if (!base || bases[current] != 0) abort();
        bases[current] = (uintptr_t)base;
    }
    return base;
}

void *__wrap___wosy_core_alloc(uint64_t size, uint64_t alignment) {
    if (size != 32768) return __real___wosy_core_alloc(size, alignment);
    if (count == 3 || current != -1) abort();
    current = (int)count;
    void *user = __real___wosy_core_alloc(size, alignment);
    if (!user || !bases[current]) abort();
    for (unsigned i = 0; i < count; ++i)
        if (live[i] && bases[i] == bases[current]) abort();
    live[count++] = 1;
    current = -1;
    return user;
}

void __wrap_free(void *base) {
    for (unsigned i = 0; i < count; ++i)
        if (live[i] && bases[i] == (uintptr_t)base) {
            if (releasing == 3) abort();
            live[i] = 0;
            release_ids[releasing++] = i;
            break;
        }
    __real_free(base);
}

/* The Wosy entry point has returned; late callbacks in the fixture have run. */
__attribute__((destructor)) static void report(void) {
    fprintf(stderr, "backings=%u;free_order=", count);
    for (unsigned i = 0; i < releasing; ++i)
        fprintf(stderr, "%s%u", i ? "," : "", release_ids[i]);
    fputs(";live=", stderr);
    for (unsigned i = 0; i < count; ++i) fputc(live[i] ? '1' : '0', stderr);
    fputc('\n', stderr);
}
