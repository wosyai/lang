%%start
unit(*!(u8[])) fill = fn(view) { (*view)[1] = 7; };
u64 count = 2;
u8[count] scratch;
scratch[0] = 11;
fill(&!scratch);
if (scratch[0] != 11 || scratch[1] != 7) { core.system_panic(); };
%%end
