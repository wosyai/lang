%%start
u8[]() make = fn {
	u64 length = 1;
	u8[length] bytes;
	bytes[0] = 4;
    u8[] moved = bytes;
    moved
};

u8[](u8[]) relay = fn(values) {
	values
};

u8[](u8[]) replace = fn(old) {
	u64 length = 1;
	u8[length] next;
	next[0] = old[0];
	next
};

bool() inspect = fn { u8[] a = make(); u8[] b = replace(a); u8[] c = relay(b); c[0] == 4 };
if (!inspect()) { core.system_panic(); };
%%end
