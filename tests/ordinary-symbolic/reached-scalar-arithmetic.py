"""The normal Check path observes both arguments on an actual scalar call."""

from pathlib import Path
import subprocess
import sys
import tempfile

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

variants = (
    ("a + b", 200, 201),
    ("a * 99 + b", 10000, 10099),
    ("a * b", 10000, 10100),
)
bodies = tuple(
    (body, limit, outside)
    for expression, limit, outside in variants
    for body in (expression, f"i32 value = {expression}; value")
)
count = 0
for layout in ("native", "wasm-wasip1"):
    with tempfile.TemporaryDirectory(prefix="dev3-reached-arithmetic-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for expression, limit, outside in bodies:
            for a, value, bound, should_fail in (
                (100, limit, limit, False),
                (100, limit, limit - 1, True),
                (101, outside, limit, False),
            ):
                (root / "src/main.w").write_text(
                    f"""%%start
i32(i32,i32) compute = fn(a,b) {{ {expression} }};
proof wanted for compute(a,b) -> (out)
    where (a >= 0 && a <= 100 && b >= 0 && b <= 100) ensures (out <= {bound}) {{}}
i32 result = compute({a},100);
core.require(result == {value}, {{ .stdout = ""; .stderr = "wrong ordinary return"; .code = 86; .files = []; }});
%%end
""", encoding="utf-8",
                )
                for scope in ((), ("--declared-package",), ("--main-flow-only",)):
                    pair = []
                    for quota in ((), ("--all-errors",)):
                        outcome = subprocess.run(
                            [cli, "check", *scope, *quota], cwd=root,
                            capture_output=True, text=True, timeout=15,
                        )
                        pair.append((outcome.returncode, outcome.stdout, outcome.stderr))
                        assert not (root / ".wosy/artifacts").exists(), "Check must not build"
                        count += 1
                    code, out, diagnostics = pair[0]
                    if should_fail:
                        ok = (code == 1 and not out and "proof wanted" in diagnostics
                              and "wrong ordinary return" not in diagnostics)
                    else:
                        ok = pair[0] == (0, "", "")
                    assert ok and pair[0] == pair[1], (
                        layout, expression, a, value, bound, scope, pair
                    )
print(f"PASS {count} reached scalar Check calls")
