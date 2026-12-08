"""Exact interval refinement finds witnesses inside the original typed domain."""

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
tests = (
    ("i32", "i32,i32", "a*a+b", "a >= -100 && a <= 100 && b == 0", "out >= 1", 0),
    ("i32", "i32,i32", "a*a+b", "a >= -100 && a <= 100 && b == 0", "out != 121", 121),
    ("i32", "i32,i32", "a+b", "a >= 0 && a <= 100 && b == 0", "out != 12", 12),
    ("i32", "i32,i32", "a*a+b", "a >= -100 && a <= 100 && b == 0", "out != 37", None),
    ("i32", "i32,i32", "(a+1)*(a+1)+b", "a >= -100 && a <= 100 && b == 0", "out >= 1", 0),
    ("i8", "i16,i8", "core.int_trunc<i8>(a)+b", "a >= 127 && a <= 129 && b == 0", "out >= -127", -128),
    ("i32", "i32,i32", "a+b", "a == b && a >= 0 && a <= 100", "out != 68", 68),
    ("i32", "i32,i32", "a+b", "a == b && a >= 0 && a <= 100", "out != 67", None),
)
count = 0
for layout in ("native", "wasm-wasip1"):
    with TemporaryDirectory(prefix="wosy-symbolic-same-entry-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for result, parameters, recipe, guard, goal, witness in tests:
            (root / "src/main.w").write_text(
                f"""%%start
{result}({parameters}) math = fn(a,b) {{ {recipe} }};
proof correlated_output for math(a,b) -> (out)
    where ({guard}) ensures ({goal}) {{}}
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
                label = (layout, recipe, guard, goal, scope, pair)
                assert pair[0] == pair[1], label
                code, stdout, diagnostics = pair[0]
                if witness is not None and scope != ("--main-flow-only",):
                    assert code == 1 and not stdout and "proof correlated_output" in diagnostics, label
                    assert f"can return {witness}" in diagnostics, label
                else:
                    assert (code, stdout, diagnostics) == (0, "", ""), label
print(f"PASS {count} interior exact witnesses and verified impossible values")
