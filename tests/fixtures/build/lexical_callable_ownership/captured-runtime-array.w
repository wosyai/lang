%%start
i32()(u64) make_sample_reader = fn(length) {
    i32[length] readings;
    readings[0] = 7;
    i32() latest = fn { readings[0] };
    readings[0] = 29;
    latest
};
i32() first = make_sample_reader(2);
i32() second = make_sample_reader(4);
if (first() != 29 || second() != 29) { core.system_panic(); };
%%end
