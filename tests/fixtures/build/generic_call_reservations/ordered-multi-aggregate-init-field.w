%%start
struct copy Packet { u8 value; }
u32 calls = 0;
u16() mark = fn {
    calls += 1;
    777
};
(Packet, u16)() produce = fn {
    Packet temporary = { .value = 42 };
    temporary, mark()
};
u8 selected = produce().value;
(Packet, u16)() stored_constructor = produce;
u8 indirect_value = stored_constructor().value;
if (selected != 42 || indirect_value != 42 || calls != 2) { core.system_panic(); };
%%end
