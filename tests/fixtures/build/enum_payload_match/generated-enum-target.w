%%start
enum Data { empty; pair(u64,u64); }
u64() size = fn { 2 };
Data[] values = [fn(position) {
    if (position == 0) { Data::pair(position + 2, position + 3) } else { Data::empty }
}; size()];
u64 first = match (&values[0]) { empty { 0 } pair(left,right) { *left + *right } };
u64 second = match (&values[1]) { empty { 0 } pair(left,right) { *left + *right } };
if (first != 5 || second != 0) { core.system_panic(); };
%%end
