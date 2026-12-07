%%start
std = namespace std "bootstrap.w";
std.utf8(i32) button_state = fn(flag) {
    if (flag != 0) { "true" } else { "false" }
};
std.utf8(i32) camera_label = fn(camera) {
    if (camera == 1) { "Switch to first-person camera" } else { "Switch to third-person camera" }
};
std.utf8 first_label = camera_label(1);
std.utf8 yes = button_state(1);
std.utf8 second_label = camera_label(0);
std.utf8 no = button_state(0);
if (first_label.length != 29 || yes.length != 4 || second_label.length != 29 || no.length != 5) {
    core.system_panic();
};
%%end
