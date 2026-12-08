"""Correlated arithmetic comes from typed value identity, not equal envelopes."""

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
    ("(a+1)-(a+1)+b", "a >= -100 && a <= 100 && b == 0", "out == 0"),
    ("(a+1)*(a+1)+b", "a >= -100 && a <= 100 && b == 0", "out >= 0"),
    ("(a+b)-(b+a)", "a >= -100 && a <= 100 && b >= -100 && b <= 100", "out == 0"),
    ("(a*b)-(b*a)", "a >= -100 && a <= 100 && b >= -100 && b <= 100", "out == 0"),
    ("(a+b)-(b+a)", "a >= -100 && a <= 100 && b >= -100 && b <= 100", "out != 0"),
    ("i32 x = a+1; i32 y = a+1; x-y+b", "a >= -100 && a <= 100 && b == 0", "out == 0"),
    ("i32 x = a+b; i32 y = b+a; x-y", "a >= -100 && a <= 100 && b >= -100 && b <= 100", "out == 0"),
    ("(a+1)-(b+1)", "a >= -100 && a <= 100 && b >= -100 && b <= 100", "out == 0"),
)
count = 0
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
                code, stdout, diagnostic = pair[0]
                wrong = goal == "out != 0" or recipe == "(a+1)-(b+1)"
                if wrong and scope != ("--main-flow-only",):
                    assert code == 1 and not stdout and "proof correlated_output" in diagnostic, label
                    assert f"can return {0 if goal == 'out != 0' else 200}" in diagnostic, label
                else:
                    assert (code, stdout, diagnostic) == (0, "", ""), label
print(f"PASS {count} original checked expression identity and independent controls")
