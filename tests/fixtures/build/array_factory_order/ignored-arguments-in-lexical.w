%%start
unit() verify = fn {
    u64 seen = 0;
    u64() next = fn { seen += 1; seen };
    u64(u64, u64, u64) choose = fn(_, middle, _) { middle };
    u64(u64, u64) literal = (fn(_, _) { 7 });
    if (choose(next(), next(), next()) != 2 || seen != 3) { core.system_panic(); };
    if (literal(next(), next()) != 7 || seen != 5) { core.system_panic(); };
    u64[] values = [1, 2];
    unit(u64[]) discard = fn(_) {};
    discard(values);
};
verify();
%%end
