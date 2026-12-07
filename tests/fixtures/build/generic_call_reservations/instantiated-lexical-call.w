%%start
generic T;
T(T) identity = fn(value) { value };
generic U;
U(U)(U) factory = fn(saved) {
    U(U) choose = fn(ignored) {
        ignored;
        identity<U>(saved)
    };
    choose
};
u32(u32) wide = factory<u32>(47);
u8(u8) narrow = factory<u8>(17);
if (wide(22) != 47 || narrow(22) != 17) { core.system_panic(); };
%%end
