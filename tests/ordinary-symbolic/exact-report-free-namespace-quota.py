"""No authored path budget is spent for closed namespace startup theorem calls."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """[package]
name = "app"
default_target = "app"
source_root = "src"
[comments]
categories = []
[builders]
[runners]
[targets.app]
root = "src/main.w"
[targets.app.artifacts.main]
artifact = "RuntimeStdio"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "{output}"
builder = "never"
run_runner = "never"
[targets.app.profiles.dev]
main_artifact = "main"
"""

count = 0
for target, scalar, refute, shape, quota in product(
    ("native", "wasm-wasip1"), ("i8", "i16", "i32"), (False, True), ("direct", "nested"),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    leaf = f"{scalar}({scalar}) pick = fn(value) {{ if (value >= 0) {{ 7 }} else {{ 4 }} }};"
    relay = "" if shape == "direct" else (
        f"{scalar}({scalar}) wrap = fn(value) {{ {scalar} first = pick(value); first }};"
    )
    call = "pick" if shape == "direct" else "wrap"
    with tempfile.TemporaryDirectory(prefix="dev3-report-free-namespace-") as stage:
        root = Path(stage)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/calc.w").write_text(
            f"%%start {leaf} {relay} {scalar} saved = {call}(3); %%end"
        )
        (root / "src/main.w").write_text(f"""%%start
            provider = namespace app "calc.w";
            proof bound for provider.pick(entry) -> (out)
                where(entry>=0) ensures(out=={6 if refute else 7}) {{}}
        %%end""")
        result = subprocess.run([cli, "check", *quota], cwd=root, capture_output=True, timeout=20)
        assert (result.returncode, result.stdout) == (int(refute), b""), (
            target, scalar, refute, shape, quota, result
        )
        assert result.stderr.count(b"proof obligation failed") == int(refute), result
        assert (b"call returned 7" in result.stderr) == refute, result
        assert not list((root / ".wosy/outputs/check").glob("*")), result
        count += 1
print(f"{count} qualified report-free startup theorem checks preserve actual namespace calls")
