%%start
unit(*?u8) check_non_null_address = fn(address) {
	core.require(address != null, {
		.stdout = "";
		.stderr = "checked access through null";
		.code = 1;
		.files = [];
	});
	if (address == null) { core.system_panic(); };
};

unit(u64, u64) check_index_in_extent = fn(index, count) {
	core.require(index < count, {
		.stdout = "";
		.stderr = "checked index outside its extent";
		.code = 1;
		.files = [];
	});
	if (index >= count) { core.system_panic(); };
};
%%end
