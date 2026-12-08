%%start
data = namespace dynamic_element_fixture "src/data.w";
if (&data.response != null) {
    if (data.response.payload != 11) { core.system_panic(); };
    core.free(&data.response);
    if (&data.response != null || data.releases != 1) { core.system_panic(); };
} else { core.system_panic(); };
%%end
