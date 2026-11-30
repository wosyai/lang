%%start
*u8() owned = fn { u8 cell = 7; &cell };
*u8(*u8) borrowed = fn(input) { input };
*u8(*u8,bool) mixed = fn(input,allocate) {
    if (allocate) { u8 cell = 13; &cell } else { input }
};
u8 sentinel = 42;
owned();
borrowed(&sentinel);
mixed(&sentinel,true);
mixed(&sentinel,false);
if (sentinel != 42) { core.system_panic(); };
%%end
