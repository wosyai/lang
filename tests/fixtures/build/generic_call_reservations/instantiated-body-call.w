%%start
generic T;
T(T) identity = fn(value) { value };
generic U;
U(U) wrapping_call = fn(other) { identity<U>(other) };
if (wrapping_call<u32>(47) != 47 || wrapping_call<u8>(17) != 17) { core.system_panic(); };
%%end
