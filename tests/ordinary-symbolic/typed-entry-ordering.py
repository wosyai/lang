"""Typed order relates actual independent values, not equal interval ranges."""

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
domain = "a >= -100 && a <= 100 && b >= -100 && b <= 100"
tests = (
    ("a-b", f"a <= b && {domain}", "out <= 0", None, (-100,100), -200),
    ("a-b", f"a < b && {domain}", "out <= -1", None, (-100,100), -200),
    ("a-b", f"a >= b && {domain}", "out >= 0", None, (100,-100), 200),
    ("a-b", f"a > b && {domain}", "out >= 1", None, (100,-100), 200),
    ("a-b", f"a <= b && {domain}", "out < 0", 0, (100,100), 0),
    ("a-b", f"a < b && b <= a && {domain}", "out == 999", None, (-100,100), -200),
    ("a-b", f"a != b && {domain}", "out != 0", None, (-100,100), -200),
    ("a*a+b", f"a < b && {domain}", "out <= 10100", None, (-100,100), 10100),
    ("a-b", f"!(a > b) && {domain}", "out <= 0", None, (-100,100), -200),
)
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
print(f"PASS {count} original typed order constraints, genuine witnesses and contradictory guards")
