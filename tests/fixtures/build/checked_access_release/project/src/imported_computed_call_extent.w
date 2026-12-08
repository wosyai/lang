%%start
dependency = namespace checked_access_release "src/module_computed_call_extent.w";
u8[] bytes = dependency.create(4);
if (core.array_len(&bytes) != 6 || dependency.evaluations != 3) { core.system_panic(); };
if (core.array_len(&dependency.bytes) != 5) { core.system_panic(); };
%%end
