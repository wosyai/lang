typedef unsigned long long u64;
static unsigned char buffer[17];
static unsigned issued, freed;
extern unsigned char wosy_pick(u64 index);
void *__wosy_core_alloc(u64 count, u64 align) {
    if (count != 2 || align != 1 || issued++) __builtin_trap();
    for (unsigned i=0; i<sizeof buffer; ++i) buffer[i]=0xdb;
    return buffer+3; /* 14 usable bytes; logical extent is just two. */
}
void __wosy_core_free(void *ptr) {
    if (ptr != buffer+3 || issued != 1 || freed++) __builtin_trap();
}
#ifdef WASI
__attribute__((import_module("test"), import_name("bounds_panic"), noreturn)) void bounds_panic(void);
#else
#include <stdlib.h>
static void bounds_panic(void) { exit(72); }
#endif
void __wosy_core_system_panic(void) {
    if (issued != 1 || freed || buffer[3]!=11 || buffer[4]!=13 || buffer[5]!=0xdb) __builtin_trap();
    bounds_panic();
}
int probe(u64 index) {
    unsigned char value=wosy_pick(index);
    if (issued!=1 || freed!=1) __builtin_trap();
    return value;
}
#ifndef WASI
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    return probe(strtoull(argv[1], 0, 10));
}
#endif
