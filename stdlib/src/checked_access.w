%%start
unit(*?u8) check_non_null_address = fn(address) {
	bool invalid = address == null;
	core.require(!invalid, {
		.stdout = "";
		.stderr = "checked reference is null";
		.code = 1;
		.files = [];
	});
	if (invalid) { core.system_panic(); };
};

unit(u64, u64) check_index_in_extent = fn(index, count) {
	bool invalid = index >= count;
	core.require(!invalid, {
		.stdout = "";
		.stderr = "index is outside the array";
		.code = 1;
		.files = [];
	});
	if (invalid) { core.system_panic(); };
};
%%end
