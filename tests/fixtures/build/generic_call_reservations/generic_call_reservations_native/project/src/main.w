%%start
library = namespace generic_call_reservations_native "src/lib.w";
generic A;
A(A) relay = fn(incoming) { library.identity<A>(incoming) };
u32 wide = relay<u32>(696);
u8 narrow = relay<u8>(17);
if (wide != 696 || narrow != 17) { core.system_panic(); };
%%end
