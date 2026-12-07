%%start
bit_field u8 Packed {
    bool flagged: 1;
    padding: 7;
}
Packed value = { .flagged = true };
*bool address = &value.flagged;
%%end
