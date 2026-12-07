%%start
u64() count = fn { 2 };
u64(u64) identity = fn(index) { index };
u64[count()] values = [identity; count()];
%%end
