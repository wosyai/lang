"""Formal obligations on actually reached pure calls do not disappear in bounded Check."""
from itertools import product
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

cases = (
    (5, "input!=0", "input<0 || out>0", 0),
    (0, "input>=0", "input<0 || out>0", 1),
    (-3, "input!=0", "input>=0 || out<0", 0),
    (5, "input>=0", "input<=5", 0),
    (5, "input>=0", "input<5", 1),
    (5, "input>=0", "out<=5", 0),
    (5, "input>=0", "out<5", 1),
)
quotas = ((), ("--max-errors", "2"), ("--all-errors",))
with tempfile.TemporaryDirectory(prefix="dev3-reached-pure-entry-proof") as temp:
    count = 0
    for target, case, scope, quota in product(
        ("native", "wasm-wasip1"), cases, ((), ("--main-flow-only",), ("--declared-package",)), quotas,
    ):
        actual_arg, guard, show, code = case
        root = Path(temp) / str(count)
        (root / "src").mkdir(parents=True)
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/main.w").write_text(f"""%%start
i16(i16) echo=fn(value) {{value}};
i16 initialized=echo({actual_arg});
proof bounds for echo(input)->(out) where({guard}) ensures(out<=32767) {{
    core.show({show});
}}
%%end""")
        receipt = subprocess.run([cli, "check", *scope, *quota],
                                 cwd=root, capture_output=True, timeout=20)
        assert receipt.returncode == code and not receipt.stdout, (target, case, scope, quota, receipt)
        if code:
            assert b"proof obligation failed" in receipt.stderr, receipt
        else:
            assert not receipt.stderr, receipt
        assert not list((root / ".wosy/outputs/check").glob("*")), receipt
        count += 1
print(f"{count} actually reached pure entry checks agree across reporting budgets")
