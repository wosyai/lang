%%start
generic T;
T(T, u32) use_saved = fn(value, left) {
    if (left == 0) { value } else { use_saved<T>(value, left - 1) }
};
if (use_saved<u32>(47, 2) != 47 || use_saved<u8>(17, 2) != 17) { core.system_panic(); };
%%end
