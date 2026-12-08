%%start
*?i32(*?i32) forward = fn(pointer) {
    pointer
};
unit(*?i32, i32) store_through = fn(destination, next) {
    unsafe { core.store<i32>(destination, next); }
};
i32 target = 7;
*?i32 extracted = unsafe { &?target };
*?i32 forwarded = forward(extracted);
store_through(forwarded, 29);
if (target != 29) {
    core.system_panic();
};
%%end
