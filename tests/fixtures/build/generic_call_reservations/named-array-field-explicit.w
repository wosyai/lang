%%start
struct Heap {
    *?u8(u64, u64) alloc;
    unit(*?u8) free;
}
struct Packet {
    u8[] named_bytes;
    u8[] normal_bytes;
}
u32 allocated = 0;
u32 released = 0;
Heap heap = {
    .alloc = fn(size, align) {
        allocated += 1;
        unsafe { core.alloc(size, align, core.global_region()) }
    },
    .free = fn(address) {
        released += 1;
        unsafe { core.free(address, core.global_region()); }
    },
};
unit() exercise = fn {
    Packet packet = {
        $heap .named_bytes = [7, 11],
        .normal_bytes = [17, 19],
    };
    if (packet.named_bytes[1] != 11 || packet.normal_bytes[1] != 19 || allocated != 1 || released != 0) {
        core.system_panic();
    };
    core.free(&packet.named_bytes);
    if (packet.normal_bytes[1] != 19 || released != 1) { core.system_panic(); };

};
exercise();
if (allocated != 1 || released != 1) { core.system_panic(); };
%%end
