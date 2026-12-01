%%start
u64(u64) _first = fn(n) { n + 1 };
u64(u64) _second = fn(n) { n + 4 };
u64(u64) saved = _first;
u64(u64) consume = fn(n) { missing(n) };
if (consume(3) != 4) { core.system_panic(); };
saved = _second;
if (consume(3) != 7) { core.system_panic(); };
%%end
