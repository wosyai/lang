%%start
struct copy Counter {
    i32() read;
    unit(i32) add;
}
Counter(i32) make_counter = fn(initial) {
    i32 value = initial;
    i32() read = fn { value };
    unit(i32) add = fn(delta) {
        value = value + delta;
    };
    Counter result = { .read = read; .add = add; };
    result
};
Counter first = make_counter(11);
Counter alias = first;
Counter independent = make_counter(70);
alias.add(5);
first.add(1);
if (alias.read() != 17 || first.read() != 17 || independent.read() != 70) {
    core.system_panic();
};
%%end
