%%start
library = namespace enum_payload_local "src/library.w";
library.Outcome ready = library.Outcome::pair(3,14);
library.Outcome absent = library.Outcome::missing;
u64 actual = match (&ready) { missing { 0 } pair(code,amount) { core.int_extend<u64>(*code) + *amount } };
u64 empty = match (&absent) { missing { 0 } pair(code,amount) { core.int_extend<u64>(*code) + *amount } };
if (actual != 17 || empty != 0) { core.system_panic(); };
%%end
