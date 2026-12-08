%%start
dependency = namespace checked_access_release "src/module_reassigned_constructor_extent.w";
u8[] bytes = dependency.saved(1);
if (core.array_len(&bytes) != 5) { core.system_panic(); };
bytes[4] = 19;
if (bytes[4] != 19) { core.system_panic(); };
%%end
