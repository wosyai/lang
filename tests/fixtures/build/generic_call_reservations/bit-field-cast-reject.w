%%start
bit_field u8 Packed {
    bool flagged: 1;
    padding: 7;
}
Packed value = { .flagged = true };
i8 raw = core.bitcast<i8>(value);
%%end
