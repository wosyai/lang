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
controls = (
    (254, "core.old(b)+1", True),
    (255, "core.old(b)+1", False),
    (1, "core.old(b)-1", True),
    (0, "core.old(b)-1", False),
    (0, "1-core.old(b)", True),
    (2, "1-core.old(b)", False),
)
count = 0
for layout in ("native", "wasm-wasip1"):
    with TemporaryDirectory(prefix="wosy-transformed-entry-width-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for entry, expression, defined in controls:
            for reached in (False, True):
                call = f"u8 actual = projected(0,{entry});" if reached else ""
                (root / "src/main.w").write_text(
                    f"""%%start
u8(u8,u8) projected = fn(a,b) {{ a+(b-b) }};
proof checked_width for projected(a,b) -> (out)
    where (a==0 && b=={entry}) ensures (out <= {expression}) {{}}
{call}
%%end
""", encoding="utf-8")
                for scope in ((), ("--declared-package",), ("--main-flow-only",)):
                    for quota in ((), ("--all-errors",)):
                        result = subprocess.run([cli, "check", *scope, *quota], cwd=root,
                                               capture_output=True, text=True, timeout=15)
                        label = (layout, entry, expression, defined, reached, scope, quota,
                                 result.returncode, result.stderr)
                        assert not result.stdout and not list(root.rglob(".wosy/artifacts")), label
                        if defined or (not reached and scope == ("--main-flow-only",)):
                            assert result.returncode == 0 and not result.stderr, label
                        else:
                            assert result.returncode != 0 and "unsupported analysis" in result.stderr, label
                        count += 1
print(f"PASS {count} transformed entry type-width checks")
