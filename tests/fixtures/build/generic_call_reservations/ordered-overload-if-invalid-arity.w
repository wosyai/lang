%%start
u8 number = 19;
u8 first = 0;
u32 count = 0;
first, count = if (number == 19) { 19, 123_456 } else { 21 };
%%end
