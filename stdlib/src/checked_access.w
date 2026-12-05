%%start
unit(*?u8) check_non_null_address = fn(address) {
	if (address == null) { core.system_panic(); };
};
%%end
