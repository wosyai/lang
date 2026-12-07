"""A pure scalar proof with no applicable states contributes no fact."""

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
count = 0
for layout in ("native", "wasm-wasip1"):
    with TemporaryDirectory(prefix="wosy-vacuous-arithmetic-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for guard in ("false", "a >= 0 && a < 0 && b >= 0 && b <= 10", "a > 100 && a <= 100 && b == 0"):
            for actual in (False, True):
                calls = """
i32 actual = math(10,20);
core.require(actual == 999, { .stdout = ""; .stderr = "ACTUAL"; .code = 53; .files = []; });
""" if actual else ""
                (root / "src/main.w").write_text(
                    f"""%%start
i32(i32,i32) math = fn(a,b) {{ a+b }};
proof empty_domain for math(a,b) -> (out)
    where ({guard}) ensures (out == 999) {{}}
{calls}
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
                    label = (layout, guard, actual, scope, pair)
                    assert pair[0] == pair[1], label
                    code, out, diagnostic = pair[0]
                    if actual:
                        assert (code, out, diagnostic) == (53, "", "ACTUAL"), label
                    else:
                        assert (code, out, diagnostic) == (0, "", ""), label
print(f"PASS {count} vacuity and continued proof/effect checks")
