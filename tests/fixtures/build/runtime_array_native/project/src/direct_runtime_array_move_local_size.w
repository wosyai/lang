%%start
bool(u64) inspect = fn(n) { u8[n] a; a[0]=4; u8[] b=a; b[0]==4 };
if (!inspect(7)) { core.system_panic(); };
%%end
