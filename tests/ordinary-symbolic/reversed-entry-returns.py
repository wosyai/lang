"""Compare the actual arithmetic return against its original typed entry."""

from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """
[package]
name = "app"
default_target = "app"
source_root = "src"
[comments]
categories = []
[builders]
[runners]
[targets.app]
root = "src/main.w"
default_profile = "dev"
[targets.app.artifacts.main]
artifact = "RuntimeStdio"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "{layout}"
builder = "never"
run_runner = "never"
[targets.app.profiles.dev]
main_artifact = "main"
"""
domain = "a >= -1000000 && a <= 1000000 && b >= -1000000 && b <= 1000000"
tests = (
    ("a+(b-b)", f"a <= b && {domain}", "out <= core.old(b) + 5", None, (-3,8), -3),
    ("i32 entry = a; entry+(b-b)", f"a < b && {domain}", "out <= core.old(b) - 1", None, (-3,8), -3),
    ("a+(b-b)", f"a <= b && a >= 0 && b <= 0", "out < core.old(b) + 0", 0, (0,0), 0),
    ("a+(b-b)", "a >= 5 && b >= 0 && a <= 1000000 && b <= 1000000", "out >= 5 - core.old(b)", None, (8,8), 8),
    ("a+(b-b)", f"a == b && a >= 0 && {domain}", "out >= 0 - core.old(b)", None, (9,9), 9),
    ("a+(b-b)", f"a != b && {domain}", "out != core.old(b) + 0", None, (4,5), 4),
)
direct_controls = (
    ("a+(b-b)", f"a <= b && {domain}", "out <= core.old(b)", None, (-3,8), -3),
    ("a+(b-b)", f"a <= b && {domain}", "out < core.old(b)", 4, (4,4), 4),
)
def reverse_goal(goal):
    output, relation, rhs = goal.split(" ", 2)
    return f"{rhs} { {'<':'>','<=':'>=','>':'<','>=':'<=','==':'==','!=':'!='}[relation] } {output}"

# The negative direct control pins the witness with an exact singleton.
direct_controls = (direct_controls[0], ("a+(b-b)", "a==4 && b==4", "out < core.old(b)", 4, (4,4), 4))
tests = tuple((recipe, guard, reverse_goal(goal), expected, args, returned)
              for recipe, guard, goal, expected, args, returned in (*tests, *direct_controls))
count = 0
for layout in ("native", "wasm-wasip1"):
    with TemporaryDirectory(prefix="wosy-typed-relational-order-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for recipe, guard, goal, expected, args, returned in tests:
            for actual in (False, True):
                concrete = ",".join(str(v) for v in args)
                call = f"""
i32 observed = math({concrete});
core.require(observed == {returned}, {{ .stdout = ""; .stderr = "ACTUAL"; .code = 53; .files = []; }});
""" if actual else ""
                (root / "src/main.w").write_text(
                    f"""%%start
i32(i32,i32) math = fn(a,b) {{ {recipe} }};
proof ordered_inputs for math(a,b) -> (out)
    where ({guard}) ensures ({goal}) {{}}
{call}
%%end
""", encoding="utf-8",
                )
                for scope in ((), ("--declared-package",), ("--main-flow-only",)):
                    pair = []
                    for quota in ((), ("--all-errors",)):
                        p = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True,
                                           text=True, timeout=15)
                        pair.append((p.returncode, p.stdout, p.stderr))
                        assert not list(root.rglob(".wosy/artifacts")), "Check must not build"
                        count += 1
                    label = (layout, recipe, guard, goal, actual, scope, pair)
                    assert pair[0] == pair[1], label
                    code, stdout, diagnostics = pair[0]
                    if expected is not None and (actual or scope != ("--main-flow-only",)):
                        assert code == 1 and not stdout and "proof ordered_inputs" in diagnostics, label
                        witness = f"returned {expected}" if actual else f"can return {expected}"
                        assert witness in diagnostics, label
                    else:
                        assert (code, stdout, diagnostics) == (0, "", ""), label
print(f"PASS {count} original typed return-to-transformed-entry checks")
