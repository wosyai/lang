/* The allocator may hand back a larger block; Wosy must preserve the
   authored length, contents, and ownership independently of that storage. */
typedef unsigned long long u64;
static unsigned char pool[17];
static unsigned issued, released;
static const unsigned char poison = 0xDB;
static void require(int yes) { if (!yes) __builtin_trap(); }
void *__wosy_core_alloc(u64 bytes, u64 alignment) {
    require(issued == released && issued < 2 && bytes == 2u + issued && alignment == 1);
    for (unsigned i = 0; i < sizeof pool; ++i) pool[i] = poison;
    ++issued;
    return pool + 3;
}
void __wosy_core_free(void *p) {
    require(issued == released + 1 && p == pool + 3);
    unsigned n = released + 2;
    for (unsigned i = 0; i < sizeof pool; ++i) {
        unsigned char expected = poison;
        if (i >= 3 && i < 3 + n)
            expected = released ? (unsigned char)(3 + 2*(i-3)) : (unsigned char)(11 + 2*(i-3));
        require(pool[i] == expected);
    }
    ++released;
}
void __wosy_core_system_panic(void) { __builtin_trap(); }
extern int wosy_authored_main(void);
int check(void) { require(wosy_authored_main() == 0 && issued == 2 && released == 2); return 0; }
#ifndef WASI
int main(void) { return check(); }
#endif
