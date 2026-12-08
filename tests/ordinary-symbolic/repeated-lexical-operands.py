"""Reusing a lexical operand preserves numeric correlation, unlike equal ranges."""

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
    ("a-a+b", "a >= -100 && a <= 100 && b == 0", "out == 0"),
    ("a*a+b", "a >= -100 && a <= 100 && b == 0", "out >= 0"),
    ("a*a+b", "a >= -100 && a <= -20 && b == 0", "out >= 400"),
    ("a*a+b", "a >= 20 && a <= 100 && b == 0", "out >= 400"),
    ("a*a+b", "a >= -100 && a <= 100 && b == 0", "out < 10000"),
    ("a-a+b", "a >= -100 && a <= 100 && b == 0", "out != 0"),
    ("i32 value = a+1; value*value+b", "a >= -100 && a <= 100 && b == 0", "out >= 0"),
    ("i32 value = a+1; value-value+b", "a >= -100 && a <= 100 && b == 0", "out == 0"),
    ("a-b", "a >= -100 && a <= 100 && b >= -100 && b <= 100", "out == 0"),
)
count = 0
invalid_goals = {"out < 10000", "out != 0"}
for layout in ("native", "wasm-wasip1"):
    with TemporaryDirectory(prefix="wosy-symbolic-same-entry-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for recipe, guard, goal in tests:
            (root / "src/main.w").write_text(
                f"""%%start
i32(i32,i32) math = fn(a,b) {{ {recipe} }};
proof correlated_output for math(a,b) -> (out)
    where ({guard}) ensures ({goal}) {{}}
%%end
""", encoding="utf-8",
            )
            should_fail = goal in invalid_goals or recipe == "a-b"
            for scope in ((), ("--declared-package",), ("--main-flow-only",)):
                results = []
                for quota in ((), ("--all-errors",)):
                    proc = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True,
                                          text=True, timeout=15)
                    assert not list(root.rglob(".wosy/artifacts")), "Check must not build"
                    results.append((proc.returncode, proc.stdout, proc.stderr))
                    count += 1
                label = (layout, recipe, guard, goal, scope, results)
                assert results[0] == results[1], label
                code, stdout, diagnostics = results[0]
                if not should_fail or scope == ("--main-flow-only",):
                    assert (code, stdout, diagnostics) == (0, "", ""), label
                else:
                    assert code == 1 and not stdout and "proof correlated_output" in diagnostics, label
                    expected = "10000" if goal == "out < 10000" else "0" if goal == "out != 0" else "200"
                    assert f"can return {expected}" in diagnostics, label
print(f"PASS {count} repeated typed lexical operands and distinct-domain controls")
