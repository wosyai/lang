%%start
struct copy Packet { u8 value; }
Packet(u8) make_packet = fn(value) {
    Packet output = { .value = value };
    output
};
Packet(u8) selected_constructor = make_packet;
u8 result = selected_constructor(42).value;
if (result != 42) { core.system_panic(); };
%%end
