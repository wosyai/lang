%%start
enum Choice { one; two; }
u8 calls = 0;
u8(u8) counted = fn(input) {
    calls += 1;
    input
};
(u8,u8)(Choice) second_position = fn(case_input) {
    3, match (case_input) { one { 4, counted(1) } two { 9, counted(2) } }
};
Choice selected = Choice::two;
u8 a, u8 b = second_position(selected);
if (a != 3 || b != 9 || calls != 1) { core.system_panic(); };
%%end
