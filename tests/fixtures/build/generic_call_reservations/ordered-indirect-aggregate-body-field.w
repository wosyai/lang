%%start
struct copy Packet { u8 value; }
Packet(u8) make_packet = fn(value) {
    Packet output = { .value = value };
    output
};
u8((Packet(u8)), u8) value_of = fn(produce, input) {
    produce(input).value
};
u8(u8) captured_value = fn(seed) {
    Packet() selected = fn { { .value = seed } };
    selected().value
};
u8 result = value_of(make_packet, 42);
if (result != 42 || captured_value(11) != 11) { core.system_panic(); };
%%end
