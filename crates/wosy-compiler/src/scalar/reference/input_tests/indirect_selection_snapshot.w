%%start
u8(u8) first = fn(input) { input + 1 };
u8(u8) second = fn(input) { input + 2 };
u8() exercise = fn {
    u8(u8) slot = first;
    u8 captured = slot(if (true) { slot = second; 10 } else { slot = second; 10 });
    u8 next = slot(20);
    if (next != 22) { core.system_panic(); };
    captured
};

if (exercise() != 11) { core.system_panic(); };
%%end
