%%start
child = namespace runtime_array_native "src/owning_record_factory.w";
bool(u64, u64) consume = fn(count, marker) {
    child.Packet result = child.make(count, marker);
    u64 observed = result.marker;
    u64[] body = result.data;
    core.array_len(&body) == count && body[1] == marker + 1 && observed == marker
};
if (!consume(3, 41) || !consume(7, 93)) { core.system_panic(); };
%%end
