%%start
generic T;
T(T, T) add_wrapped = fn(left, right) {
    core.add_wrapping<T>(left, right)
};
u16 state = 65_535;
u16 result = add_wrapped<u16>(state, 1);
if (result != 0) { core.system_panic(); };
%%end
