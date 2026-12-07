%%start
struct copy Packet { u8[3] bytes; }
u32 constructors = 0;
u32 selectors = 0;
u32 observed = 0;
Packet() make_packet = fn {
    constructors += 1;
    Packet produced = { .bytes = [2, 4, 5] };
    produced
};
u64() pick_column = fn {
    selectors += 1;
    observed = constructors;
    1
};
u8() direct_read = fn { make_packet().bytes[pick_column()] };
u8() grouped_read = fn { (make_packet()).bytes[pick_column()] };
u8 direct = direct_read();
if (direct != 4 || observed != 1) { core.system_panic(); };
u8 grouped = grouped_read();
if (grouped != 4 || observed != 2 || constructors != 2 || selectors != 2) { core.system_panic(); };
%%end
