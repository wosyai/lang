%%start
generic T;
T(T) identity = fn(value) { value };
u32(u32) wrapping_call = fn(other) { identity<u32>(other) };
if (wrapping_call(47) != 47) { core.system_panic(); };
%%end
