%%start
bit_field u16 Packet {
    bool on: 1;
    i8 level: 5;
    u8 port: 4;
    padding: 6;
}
i8(*!Packet, i8) change_level = fn(target, next) {
    (*target).level = next
};
Packet[2] packets = [
    { .on = false, .level = -3, .port = 15 },
    { .on = true, .level = 5, .port = 14 },
];
u64 index = 1;
i8 previous = change_level(&!packets[index], -4);
bool state_ok = !packets[0].on && packets[0].level == -3 && packets[0].port == 15
    && packets[index].on && packets[index].level == -4 && packets[index].port == 14;
if (previous != 5 || !state_ok) {
    core.system_panic();
};
%%end
