%%start
i64(*?i32, *?u32) subtract = fn(left, right) {
    unsafe { left - right }
};
%%end
