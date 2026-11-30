%%start
provider = namespace checked_access_release "src/module_effect_provider_right.w";
u8[] bytes = provider.selected(5);
if (core.array_len(&bytes) != 7) { core.system_panic(); };
bytes[6] = 59;
if (bytes[6] != 59) { core.system_panic(); };
%%end
