%%start
data = namespace dynamic_element_fixture "src/data.w";
if (&data.bytes != null) {
    if (data.bytes[1] != 11) { core.system_panic(); };
} else { core.system_panic(); };
u8() inspect = fn {
    if (&data.bytes == null) { 0 } else { data.bytes[0] }
};
if (inspect() != 7) { core.system_panic(); };
%%end
