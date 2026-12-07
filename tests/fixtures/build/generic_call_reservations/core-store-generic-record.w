%%start
struct Pair {
    i32 left;
    u64 right;
}
generic T;
unit(*?T, T) write_value = fn(address, next) {
    unsafe {
        core.store<T>(address, next);
    }
};
Pair target = { .left = -4, .right = 9 };
*?Pair target_address = unsafe { &?target };
write_value<Pair>(target_address, { .left = 24, .right = 123 });
if (target.left != 24 || target.right != 123) {
    core.system_panic();
};
%%end
