%%start
generic T;
u64() size = fn { core.size_of<T>() };
generic T;
u64() alignment = fn { core.align_of<T>() };
struct A { u16 marker; u64 value; }
enum E { none; some(u64); }
u64 total = size<A>() + size<E>() + size<A[2]>();
u64 align = alignment<A>();
u64 pointer_size = size<*u8>();
if (total != 64 || align != 8 || (pointer_size != 4 && pointer_size != 8)) {
    core.system_panic();
};
%%end
