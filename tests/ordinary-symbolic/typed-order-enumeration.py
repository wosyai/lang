"""Compare Check's small original input regions against independent enumeration."""
from itertools import product
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

cli = Path(sys.argv[1]).resolve(strict=True)
layouts = ("native", "wasm-wasip1")
tests = [
    ("a < b && b <= c", lambda a,b,c: a < b <= c),
    ("a <= b && b < c", lambda a,b,c: a <= b < c),
    ("a <= b && b <= c && a != c", lambda a,b,c: a <= b <= c and a != c),
    ("a == b && b != c", lambda a,b,c: a == b and b != c),
    ("a > b && b >= c", lambda a,b,c: a > b >= c),
    ("!(a < b) && !(b < c)", lambda a,b,c: a >= b >= c),
    ("a < b && b < c && c <= a", lambda a,b,c: a < b < c <= a),
    ("a == b && a > b", lambda a,b,c: a == b and a > b),
    ("a != 0 && a <= b && b <= c", lambda a,b,c: a != 0 and a <= b <= c),
    ("b != 0 && a == b && b <= c", lambda a,b,c: b != 0 and a == b <= c),
    ("a != 0 && a == b && b == 0", lambda a,b,c: a != 0 and a == b == 0),
]
operations = [
    ("(a-c)+(b-b)", lambda a,b,c: a-c),
    ("i32 lo = a; i32 hi = c; (lo-hi)*2+(b-b)", lambda a,b,c: (a-c)*2),
    ("a*a+b-c", lambda a,b,c: a*a+b-c),
]
with TemporaryDirectory(prefix="wosy-original-order-model-") as directory:
    root = Path(directory)
    src = root / "src"
    src.mkdir()
    checked = 0
    domain = " && ".join(f"{v} >= -4 && {v} <= 4" for v in "abc")
    for layout in layouts:
        (root/"wosy.toml").write_text(f"""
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
""", encoding="utf-8")
        for guard, admissible in tests:
            rows = [row for row in product(range(-4, 5), repeat=3) if admissible(*row)]
            for body, analyze in operations:
                maximum = max((analyze(*row) for row in rows), default=0)
                for goal, valid in ((maximum, True), (maximum-1, not rows)):
                    (src/"main.w").write_text(
                        f"""%%start
i32(i32,i32,i32) math = fn(a,b,c) {{ {body} }};
proof original_order for math(a,b,c) -> (out)
    where ({guard} && {domain}) ensures (out <= {goal}) {{}}
%%end
""", encoding="utf-8")
                    results = []
                    for flags in ((), ("--all-errors",)):
                        run = subprocess.run([cli, "check", "--declared-package", *flags], cwd=root,
                                             capture_output=True, text=True, timeout=15)
                        results.append((run.returncode, run.stdout, run.stderr))
                        assert not list(root.rglob(".wosy/artifacts"))
                        checked += 1
                    label = (layout, guard, body, maximum, goal, results)
                    assert results[0] == results[1], label
                    code, output, errors = results[0]
                    if valid:
                        assert (code, output, errors) == (0, "", ""), label
                    else:
                        assert code == 1 and not output and "proof original_order" in errors, label
                        assert f"can return {maximum}" in errors, label
    print(f"PASS {checked} original typed order regions against independent finite enumeration")
