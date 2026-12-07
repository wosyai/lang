%%start
unit(*?u8) wrong = fn(address) {
    core.store<u8>(address, 42);
};
%%end
