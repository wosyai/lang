%%start
u8(*u8) checked_load = fn(pointer) { *pointer };
checked_load(null);
%%end
