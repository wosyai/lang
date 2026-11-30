%%start
provider = namespace checked_access_release "src/module_effect_provider_single.w";
u8[] bytes = provider.selected(5);
if (core.array_len(&bytes) != 6) { core.system_panic(); };
bytes[5] = 59;
if (bytes[5] != 59) { core.system_panic(); };
%%end
