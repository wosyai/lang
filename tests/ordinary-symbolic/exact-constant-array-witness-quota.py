"""One constant index can discharge every active quantifier branch."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]
template = """%%start
i8[3](i8) make = fn(value) { [value, CELL, -1] };
proof fixed for make(entry) -> (items) where (entry >= 0)
    forall (u64 outer where outer == 2 || outer == 4)
    ensures (exists (u64 inner where inner < 3) { items[inner] >= 0 })
    { core.witness(1); }
STARTUP
%%end"""
for target, real, bad, mode, quota in product(
    ("native", "wasm-wasip1"), (False, True), (False, True),
    ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    startup = "i8[3] result = make(3); i8 observed = result[1];" if real else ""
    source = template.replace("CELL", "-2" if bad else "value").replace("STARTUP", startup)
    failure = bad and (real or mode != ("--main-flow-only",))
    with tempfile.TemporaryDirectory(prefix="dev3-constant-array-witness-") as temp:
        root = Path(temp)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/main.w").write_text(source)
        r = subprocess.run([cli, "check", *mode, *quota], cwd=root, capture_output=True, timeout=20)
        assert r.returncode == int(failure) and not r.stdout, (target, real, bad, mode, quota, r)
        if failure:
            assert r.stderr.count(b"proof obligation failed") == 1, r
            assert b"cell [1] = -2" in r.stderr and b"quantified witness input: outer = 2" in r.stderr, r
            assert b"applicable call" in r.stderr if real else b"symbolic call" in r.stderr, r
        else:
            assert not r.stderr, r
        assert not list(root.rglob("artifact-manifest.json")), r
        assert not list(root.rglob("*.json")), r
print("72 constant-array witness checks preserve the active universal preimage")
