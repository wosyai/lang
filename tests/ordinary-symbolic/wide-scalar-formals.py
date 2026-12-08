"""Closed scalar arithmetic uses every original typed formal at Check."""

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
    with TemporaryDirectory(prefix="wosy-wide-ordinary-arithmetic-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for formals in ("a,b,c", "a,b,c,d", "a,b,c,d,e"):
            args = formals.split(",")
            types = ",".join("i32" for _ in args)
            limits = " && ".join(f"{arg} >= 0 && {arg} <= 100" for arg in args)
            expr = "+".join(args)
            maximum = len(args) * 100
            values = ",".join("100" for _ in args)
            for actual in (False, True):
                call = f"""
i32 value = combine({values});
core.require(value >= {maximum}, {{ .stdout = ""; .stderr = "ACTUAL"; .code = 53; .files = []; }});
""" if actual else ""
                for cap in (maximum, maximum - 1):
                    (root / "src/main.w").write_text(
                        f"""%%start
i32({types}) combine = fn({formals}) {{ {expr} }};
proof combined_range for combine({formals}) -> (out)
    where ({limits}) ensures (out <= {cap}) {{}}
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
                        label = (layout, len(args), actual, cap, scope, pair)
                        assert pair[0] == pair[1], label
                        code, stdout, diagnostics = pair[0]
                        must_fail = cap != maximum and (actual or scope != ("--main-flow-only",))
                        if must_fail:
                            assert code == 1 and not stdout and "proof combined_range" in diagnostics, label
                            witness = f"returned {maximum}" if actual else f"can return {maximum}"
                            assert witness in diagnostics, label
                        else:
                            assert (code, stdout, diagnostics) == (0, "", ""), label
print(f"PASS {count} exact ordinary wider arithmetic tuple checks")
