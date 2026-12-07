%%start
generic T;
T(T, T) integer_sum = fn(left, right) {
    core.add_wrapping<T>(left, right)
};
f32 result = integer_sum<f32>(1.0, 2.0);
%%end
