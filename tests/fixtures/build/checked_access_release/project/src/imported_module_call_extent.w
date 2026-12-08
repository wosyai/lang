%%start
dependency = namespace checked_access_release "src/module_call_extent.w";
u8[] bytes = dependency.create(dependency.requested());
if (core.array_len(&bytes) != 4 || dependency.calls != 2) { core.system_panic(); };
if (core.array_len(&dependency.bytes) != 3) { core.system_panic(); };
%%end
