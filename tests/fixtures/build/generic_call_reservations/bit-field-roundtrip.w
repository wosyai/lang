%%start
bit_field u32 Word {
    bool ready: 1;
    u8 channel: 3;
    i8 threshold: 4;
    padding: 24;
}
u64 value_size = core.size_of<Word>();
u64 pair_size = core.size_of<Word[2]>();
u64 value_alignment = core.align_of<Word>();
Word first = { .ready = true, .channel = 5, .threshold = -3, };
i8 old_threshold = (first.threshold += 2);
u8 prev_channel, bool prev_ready = (first.channel, first.ready = 2, false);
bool fields_ok = !first.ready && first.channel == 2 && first.threshold == -1;
u32 first_bits = core.bitcast<u32>(first);
u32 original_bits = 0x5678_90ab;
Word second = core.bitcast<Word>(original_bits);
i8 second_old = (second.threshold = -2);
bool second_ok = second.channel == 5 && second.ready && second.threshold == -2;
u32 second_bits = core.bitcast<u32>(second);
if (value_size != 4 || pair_size != 8 || value_alignment != 4
    || old_threshold != -3 || prev_channel != 5 || !prev_ready || !fields_ok || first_bits != 244
    || second_old != -6 || !second_ok || second_bits != 0x5678_90eb) {
    core.system_panic();
};
%%end
