%%start
struct copy Packet { u8 value; }
u32 calls = 0;
Packet() pack = fn {
    calls += 1;
    Packet produced = { .value = 46 };
    produced
};
u8 selected = pack().value;
u8 grouped = (pack()).value;
if (selected != 46 || grouped != 46 || calls != 2) { core.system_panic(); };
%%end
