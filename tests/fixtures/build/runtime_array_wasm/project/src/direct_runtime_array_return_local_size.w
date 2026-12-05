%%start
u8[]() make = fn {
	u64 length = 1;
	u8[length] bytes;
	bytes[0] = 4;
	bytes
};

bool() check = fn {
u8[] source = make();
u8 v = source[0]; v == 4
};
if (!check()) { core.system_panic(); };
%%end
