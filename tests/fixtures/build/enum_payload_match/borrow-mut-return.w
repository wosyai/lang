%%start
enum Data { none; values(u8,u8); }
Data sample = Data::values(2,5);
match (&!sample) {
    none { core.system_panic(); }
    values(left,right) { *left = 6; *right = 8; }
};
u8 first, u8 second = match (&sample) {
    none { 0, 0 }
    values(left,right) { *left, *right }
};
if (first != 6 || second != 8) { core.system_panic(); };
%%end
