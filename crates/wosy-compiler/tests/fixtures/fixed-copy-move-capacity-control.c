/* The allocator may hand back a larger block; Wosy must preserve the
   authored length, contents, and ownership independently of that storage. */
typedef unsigned long long u64;
static unsigned char pool[17];
static unsigned issued, released;
#if defined(RECURSIVE)
static const unsigned sizes[] = {4, 3, 2, 1, 2, 3};
enum { extra = 4 };
#elif defined(CONDITIONAL)
static const unsigned sizes[] = {1, 4, 2, 3};
enum { extra = 2 };
#elif defined(MIXED)
static const unsigned sizes[] = {1, 2, 3};
enum { extra = 1 };
#else
static const unsigned sizes[] = {2, 3};
enum { extra = 0 };
#endif
static const unsigned char poison = 0xDB;
static void require(int yes) { if (!yes) __builtin_trap(); }
void *__wosy_core_alloc(u64 bytes, u64 alignment) {
    require(issued == released && issued < 2u + extra && bytes == sizes[issued] && alignment == 1);
    for (unsigned i = 0; i < sizeof pool; ++i) pool[i] = poison;
    ++issued;
    return pool + 3;
}
void __wosy_core_free(void *p) {
    require(issued == released + 1 && p == pool + 3);
    unsigned n = sizes[released];
    for (unsigned i = 0; i < sizeof pool; ++i) {
        unsigned char expected = poison;
        if (i >= 3 && i < 3 + n)
            expected = released < extra ? pool[i] : released > extra ? (unsigned char)(3 + 2*(i-3)) : (unsigned char)(11 + 2*(i-3));
        require(pool[i] == expected);
    }
    ++released;
}
void __wosy_core_system_panic(void) { __builtin_trap(); }
extern int wosy_authored_main(void);
int check(void) { require(wosy_authored_main() == 0 && issued == 2u + extra && released == issued); return 0; }
#ifndef WASI
int main(void) { return check(); }
#endif
