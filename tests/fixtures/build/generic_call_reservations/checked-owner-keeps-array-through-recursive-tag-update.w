%%start
struct Packet { *?u8 data; u64 length; }
enum Validation { valid; invalid; }
(u8[], Validation)(u8[], u64, Validation) check_byte = fn(buffer, index, status) {
    u8 byte = buffer[index];
    if (byte == 255) { status = Validation::invalid; };
    buffer, status
};
(u8[], Validation)(u8[], u64, u64, Validation) check_range = fn(buffer, low, high, status) {
    u64 one = core.int_extend<u64>(1);
    if (low < high) {
        u64 count = high - low;
        if (count == one) {
            buffer, status = check_byte(buffer, low, status);
        } else {
            u64 two = core.int_extend<u64>(2);
            u64 middle = low + count / two;
            buffer, status = check_range(buffer, low, middle, status);
            buffer, status = check_range(buffer, middle, high, status);
        };
    };
    buffer, status
};
(*Packet, bool)(u64, bool) make_checked = fn(count, flag) {
	u8[count] bytes; bytes[0] = 17; bytes[1] = 29; u64 zero = 0; Validation result = Validation::valid; bytes, result = check_range(bytes, zero, count, result);
	if (flag) {
		*?u8 data = null;
		unsafe { data = &?bytes[0]; };
		Packet packet = { .data = data; .length = count; };
		&packet, true
	} else {
		*?u8 data = null;
		unsafe { data = &?bytes[0]; };
		Packet packet = { .data = data; .length = count; };
		&packet, false
	}
};
i32(u64, bool) inspect_checked = fn(count, flag) {
	*Packet received = null;
	bool status = false;
	received, status = make_checked(count, flag);
	if (received != null && status) { 1 } else { 0 }
};
if (inspect_checked(2, true) != 1 || inspect_checked(2, false) != 0) { core.system_panic(); };
%%end
