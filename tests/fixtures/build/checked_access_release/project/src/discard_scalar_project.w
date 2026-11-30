%%start
results = namespace checked_access_release "src/discard_scalar_result.w";
if (results.sentinel != 42) { core.system_panic(); };
%%end
