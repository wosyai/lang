"""The original typed scalar conversion controls Check, including exact wrap."""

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
cases = (
    ("i16", "i8,i16", "core.int_extend<i16>(a)+b", "a >= -10 && a <= 10 && b >= -10 && b <= 10", "out <= 20", (10,10), 20, None),
    ("i16", "i8,i16", "core.int_extend<i16>(a)+b", "a >= -10 && a <= 10 && b >= -10 && b <= 10", "out < 20", (10,10), 20, 20),
    ("i8", "i16,i8", "core.int_trunc<i8>(a)+b", "a >= -20 && a <= 20 && b >= -5 && b <= 5", "out <= 25", (20,5), 25, None),
    ("i8", "i16,i8", "core.int_trunc<i8>(a)+b", "a == 128 && b == 0", "out == -128", (128,0), -128, None),
    ("i8", "i16,i8", "core.int_trunc<i8>(a)+b", "a == 128 && b == 0", "out == 127", (128,0), -128, -128),
    ("i16", "i8,i16", "i16 lifted = core.int_extend<i16>(a); lifted+b", "a >= -10 && a <= 10 && b >= -10 && b <= 10", "out < 20", (10,10), 20, 20),
    ("i8", "i16,i8", "i8 narrowed = core.int_trunc<i8>(a); narrowed+b", "a == 128 && b == 0", "out == -128", (128,0), -128, None),
    ("i8", "i16,i8", "core.int_trunc<i8>(a)+b", "a == -129 && b == 0", "out == 127", (-129,0), 127, None),
)
count = 0
for layout in ("native", "wasm-wasip1"):
    with TemporaryDirectory(prefix="wosy-typed-integer-conversion-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for out, params, body, guard, goal, args, value, mismatch in cases:
            for actual in (False, True):
                concrete = ",".join(map(str, args))
                call = f"""
{out} observed = math({concrete});
core.require(observed == {value}, {{ .stdout = ""; .stderr = "ACTUAL"; .code = 53; .files = []; }});
""" if actual else ""
                (root / "src/main.w").write_text(
                    f"""%%start
{out}({params}) math = fn(a,b) {{ {body} }};
proof converts for math(a,b) -> (out)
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
                    label = (layout, body, guard, goal, actual, scope, pair)
                    assert pair[0] == pair[1], label
                    code, stdout, diagnostics = pair[0]
                    if mismatch is not None and (actual or scope != ("--main-flow-only",)):
                        assert code == 1 and not stdout and "proof converts" in diagnostics, label
                        expected = f"returned {mismatch}" if actual else f"can return {mismatch}"
                        assert expected in diagnostics, label
                    else:
                        assert (code, stdout, diagnostics) == (0, "", ""), label
print(f"PASS {count} original typed arithmetic conversions and actual receipts")
