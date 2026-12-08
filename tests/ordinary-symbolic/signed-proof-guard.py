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
domain = "a>=-10 && a<=10 && b>=-10 && b<=10"
controls = (
    (f"a==1-b && {domain}", "out == 1", 0, (0,1), 1),
    (f"a==1-b && {domain}", "out != 1", 1, (2,-1), 1),
    (f"1-b>=a && {domain}", "out <= 1", 0, (2,-1), 1),
    (f"1-b>a && {domain}", "out < 1", 0, (1,-1), 0),
    (f"a==1-b && a==b && {domain}", "out == 7", 0, (0,0), 0),
    (f"a==1-b && {domain}", "out == 7", 0, (0,0), 0),
    (f"a>-1-b && {domain}", "out >= 0", 0, (1,0), 1),
)
count = 0
for layout in ("native", "wasm-wasip1"):
    with TemporaryDirectory(prefix="wosy-signed-proof-guard-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for guard, goal, status, (a,b), real in controls:
            for reached in (False, True):
                call = f"i32 actual = projected({a},{b});" if reached else ""
                (root / "src/main.w").write_text(
                    f"""%%start
i32(i32,i32) projected = fn(a,b) {{ a+b }};
proof signed_guard for projected(a,b) -> (out)
    where ({guard}) ensures ({goal}) {{}}
{call}
%%end
""", encoding="utf-8")
                for scope in ((), ("--declared-package",), ("--main-flow-only",)):
                    for quota in ((), ("--max-errors","2"), ("--all-errors",)):
                        result = subprocess.run([cli, "check", *scope, *quota], cwd=root,
                                               capture_output=True, text=True, timeout=15)
                        label = (layout, guard, goal, status, reached, scope, quota,
                                 result.returncode, result.stderr)
                        assert not result.stdout and not list(root.rglob(".wosy/artifacts")), label
                        expected = 0 if not reached and scope == ("--main-flow-only",) else status
                        if goal=="out == 7" and "a==b" not in guard and not reached and scope!=("--main-flow-only",): expected=1
                        assert result.returncode == expected, label
                        if expected == 0:
                            assert not result.stderr, label
                        else:
                            assert "proof signed_guard" in result.stderr, label
                            assert "call returned 1" in result.stderr or not reached, label
                        count += 1
print(f"PASS {count} signed declaration guards, exact witnesses, and vacuous obligations")
