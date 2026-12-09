"""A show step observes the exact established proof domain without replacing ensures."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]
functions = (
    "i16(i16) echo = fn(value) { value };",
    "i16(i16) echo = fn(value) { if (value < 0) { value } else { value } };",
)
cases = (
    ("both-proved", "input == 5", "out >= 5", "out <= 5", 0, ""),
    ("step-refuted", "input == 5", "out >= 5", "out < 5", 1, "out < 5"),
    ("goal-refuted", "input == 5", "out > 5", "out <= 5", 1, "out > 5"),
    ("no-admitted-entries", "input == 5 && input != 5", "out != 5", "out < 5", 0, ""),
    ("range-both-preimages", "input >= -3 && input <= 5", "out >= -3", "out <= 4", 1, "out <= 4"),
    ("range-proof", "input >= -3 && input <= 5", "out >= -3", "out <= 5", 0, ""),
    ("entry-only", "input == 5", "out >= 5", "input <= 5", 0, ""),
    ("entry-step-refutation", "input == 5", "out >= 5", "input < 5", 1, "input < 5"),
    ("mixed-input-output", "input != 0", "out <= 32767", "input < 0 || out > 0", 0, ""),
    ("mixed-output-input", "input != 0", "out <= 32767", "out > 0 || input < 0", 0, ""),
    ("mixed-refutation", "true", "out <= 32767", "input < 0 || out > 0", 1, "input < 0 || out > 0"),
)
count = 0
scopes = ((), ("--main-flow-only",), ("--declared-package",))
quotas = ((), ("--max-errors", "2"), ("--all-errors",))
for target, fn, (name, guard, goal, step, code, marker), scope, quota in product(
    ("native", "wasm-wasip1"), functions, cases, scopes, quotas
):
    with tempfile.TemporaryDirectory(prefix="wosy-typed-guarded-show-") as temp:
        root = Path(temp)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src" / "main.w").write_text(
            f"%%start\n{fn}\nproof bounded for echo(input) -> (out) where ({guard}) ensures ({goal}) "
            f"{{ core.show({step}); }}\n%%end"
        )
        result = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=30)
        # The callable is deliberately unused; main-flow-only excludes its
        # independent proof root, just as it excludes other unused functions.
        expected = 0 if scope == ("--main-flow-only",) else code
        assert (result.returncode, result.stdout) == (expected, b""), (target, fn, name, scope, quota, result)
        if expected:
            assert marker.encode() in result.stderr and b"unsupported" not in result.stderr, (name, result)
        else:
            assert not result.stderr, (name, result)
        assert not list(root.rglob("artifact-manifest.json")), name
        count += 1
print(f"{count} guarded pure authored steps distinguish checked domain, shown claim and ensures")
