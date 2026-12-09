%%start
std = namespace std "bootstrap.w";

u8(u64) decimal_byte = fn(index) {
	if (index == 1) {
		46
	} else {
		if (index == 1000003) {
			101
		} else {
			if (index == 1000002 || index == 1000004 || index == 1000010) { 49 } else { 48 }
		}
	}
};

u64 size = 1000011;
u8[] data = [decimal_byte; size];
*?u8 address = null;
unsafe { address = &?data[0]; };
std.utf8 input = { .data = address; .length = size; };
*f64 exact = std.parse(input);
std.utf8 before_dot_text = "2_.5";
*f64 before_dot = std.parse(before_dot_text);
std.utf8 before_exponent_text = "2.5_e1";
*f64 before_exponent = std.parse(before_exponent_text);
std.utf8 invalid_separator_text = "1._2";
*f64 invalid_separator = std.parse(invalid_separator_text);
std.utf8 overflow_text = "1e1000000000000000000000";
*f64 overflow = std.parse(overflow_text);
if (exact != null && *exact == 1.0 &&
	before_dot != null && *before_dot == 2_.5 &&
	before_exponent != null && *before_exponent == 2.5_e1 &&
	invalid_separator == null && overflow == null) {
	std.print("decimal scale cancels\n");
} else { std.exit(1); };
%%end
