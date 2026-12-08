%%start
struct Inner { u32 value; u32 sibling; }
struct Outer { Inner inner; u32 marker; }
unit(*!u32) update = fn(address) { *address = 19; };
unit() exercise = fn {
    Outer root = { .inner = { .value = 7, .sibling = 11 }, .marker = 29 };
    update(&!root.inner.value);
    if (root.inner.value != 19 || root.inner.sibling != 11 || root.marker != 29) {
        core.system_panic();
    };
};
exercise();
%%end
