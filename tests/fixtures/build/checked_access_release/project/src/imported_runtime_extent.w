%%start
dependency = namespace checked_access_release "src/module_runtime_extent.w";
u64 count = 5;
u8[count] bytes;
if (dependency.length() != 3) { core.system_panic(); };
u64() dependency_length = fn { core.array_len(&dependency.bytes) };
if (dependency_length() != 3) { core.system_panic(); };
if (core.array_len(&dependency.bytes) != 3) { core.system_panic(); };
if (core.array_len(&bytes) != 5) { core.system_panic(); };
%%end
