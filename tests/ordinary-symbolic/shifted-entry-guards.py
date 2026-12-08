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
domain = "a>=-100 && a<=100 && b>=-100 && b<=100"
controls = (
    (f"a<=b+5 && {domain}", 5, 0, (5,0), 5),
    (f"a<b+5 && {domain}", 4, 0, (4,0), 4),
    (f"a<=b+5 && {domain}", 4, 1, (5,0), 5),
    (f"a==b-3 && {domain}", -3, 0, (0,3), -3),
    (f"a>=b-3 && {domain}", 200, 0, (0,3), -3),
    (f"a!=b+5 && a==5 && {domain}", 4, 1, (5,-2), 7),
    (f"b+5>=a && {domain}", 5, 0, (5,0), 5),
    ("a<=b+5", 5, 2, (2147483647,2147483647), 0),
)
count = 0
for layout in ("native", "wasm-wasip1"):
    with TemporaryDirectory(prefix="wosy-shifted-entry-guard-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for guard, bound, status, (a,b), real in controls:
            for reached in (False, True):
                call = f"i32 actual = projected({a},{b});" if reached else ""
                (root / "src/main.w").write_text(
                    f"""%%start
i32(i32,i32) projected = fn(a,b) {{ a-b }};
proof shifted_input for projected(a,b) -> (out)
    where ({guard}) ensures (out <= {bound}) {{}}
{call}
%%end
""", encoding="utf-8")
                for scope in ((), ("--declared-package",), ("--main-flow-only",)):
                    for quota in ((), ("--all-errors",)):
                        result = subprocess.run([cli, "check", *scope, *quota], cwd=root,
                                               capture_output=True, text=True, timeout=15)
                        label = (layout, guard, bound, status, reached, scope, quota,
                                 result.returncode, result.stderr)
                        assert not result.stdout and not list(root.rglob(".wosy/artifacts")), label
                        expected = 0 if not reached and scope == ("--main-flow-only",) and status != 2 else status
                        assert result.returncode == expected, label
                        if expected == 0:
                            assert not result.stderr, label
                        elif expected == 1:
                            assert "proof shifted_input" in result.stderr, label
                            if reached:
                                assert f"call returned {real}" in result.stderr, label
                        else:
                            assert "unsupported analysis" in result.stderr, label
                        count += 1
print(f"PASS {count} typed shifted entry guard checks")
