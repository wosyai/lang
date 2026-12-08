"""Exercise disjoint accepted scalar intervals without rounding their gaps away."""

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

cases = (
    ("a + b", "a >= -1 && a <= 1 && a != 0 && b == 0", 0, None),
    ("a * b", "a >= -4 && a <= 4 && a != 0 && b >= 1 && b <= 2", 0, None),
    ("a * b", "a >= -4 && a <= 4 && a != 0 && b >= 1 && b <= 2", -8, -8),
    ("a * b", "a >= -4 && a <= 4 && b >= -2 && b <= 2 && a != 0 && b != 0", 0, None),
)
checks = 0
for layout in ("native", "wasm-wasip1"):
    with tempfile.TemporaryDirectory(prefix="dev3-disjoint-scalar-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(layout=layout), encoding="utf-8")
        for expression, guard, forbidden, witness in cases:
            (root / "src/main.w").write_text(
                f"""%%start
i32(i32,i32) compute = fn(a,b) {{ {expression} }};
proof disjoint for compute(a,b) -> (out)
    where ({guard}) ensures (out != {forbidden}) {{}}
%%end
""", encoding="utf-8",
            )
            for scope in ((), ("--declared-package",)):
                pair = []
                for quota in ((), ("--all-errors",)):
                    result = subprocess.run(
                        [cli, "check", *scope, *quota], cwd=root, capture_output=True,
                        text=True, timeout=15,
                    )
                    pair.append((result.returncode, result.stdout, result.stderr))
                    checks += 1
                    assert not (root / ".wosy/artifacts").exists(), "Check must not build"
                code, output, diagnostic = pair[0]
                assert pair[0] == pair[1], pair
                if witness is None:
                    assert pair[0] == (0, "", ""), pair
                else:
                    assert code == 1 and not output and "proof disjoint" in diagnostic, pair
                    assert f"symbolic call can return {witness}" in diagnostic, pair
                    assert "a = -4" in diagnostic and "b = 2" in diagnostic, pair
print(f"PASS {checks} disjoint guard cases")
