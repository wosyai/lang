%%start
reader = namespace runtime_array_native "src/joined_reader_peer.w";
decoy = namespace runtime_array_native "src/joined_reader_decoy.w";
u8(bool) inspect = fn(choose) {
    u8 first = 7; u8 second = 9;
    *!u8 parent = null;
    if (choose) { parent = &!first; } else { parent = &!second; };
    *u8 child = &(*parent);
    u8 seen = *child;
    first = 3;
    u8 observed = reader.read(child);
    if (observed == seen && first == 3) { observed } else { 0 }
};
u8() decoy_control = fn { u8 control = 40; decoy.read(&control) };
if (decoy_control() != 41 || inspect(true) != 7 || inspect(false) != 9) { core.system_panic(); };
%%end
