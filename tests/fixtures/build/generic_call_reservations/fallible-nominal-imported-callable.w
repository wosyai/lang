%%start
data = namespace dynamic_element_fixture "src/data.w";
unit() verify_retirement = fn {
    if (&data.response != null) {
        if (data.response.payload != 11) { core.system_panic(); };
        core.free(&data.response);
    };
};
verify_retirement();
if (&data.response != null || data.releases != 1) { core.system_panic(); };
%%end
