%%start
identity = overload {
    generic A;
    A(A) => fn(value) { value };
};
generic T;
T(T) relay = fn(value) { identity(value) };
u32 sample = relay<u32>(1027);
u8 narrow = relay<u8>(29);
if (sample != 1027 || narrow != 29) { core.system_panic(); };
%%end
