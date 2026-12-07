%%start
generic T;
T(T) ordinary = fn(value) { value };
lift = overload {
    generic T;
    T(T) => fn(value) { ordinary<T>(value) };
};
u32 input = 1027;
u8 tiny = 29;
u32 sample = lift(input);
u8 narrow = lift(tiny);
if (sample != 1027 || narrow != 29) { core.system_panic(); };
%%end
