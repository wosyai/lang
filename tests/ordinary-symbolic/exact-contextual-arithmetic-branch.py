"""Use the exact before/after cells in the original typed contextual guard."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]
program = """%%start
unit(u8) audit = fn(initial) {
    u8 core.context.amount = initial;
    u8 before = core.context.amount;
    core.context.amount = core.context.amount + 3;
    u8 after = core.context.amount;
    if (PREDICATE) { core.system_panic(); };
    core.require(after == before, {.stdout="";.stderr="CONTEXT-VERSION";.code=76;.files=[];});
};
audit(INPUT);
%%end
"""
cases = (
    ("after != before + 3", 9, 76, b"CONTEXT-VERSION"),
    ("after != (before + 3)", 252, 76, b"CONTEXT-VERSION"),
    ("after != before + 2", 9, 0, b""),
    ("(before + 4) != after", 15, 0, b""),
)
count = 0
for target, (guard, value, code, stderr), scope, quota in product(
    ("native", "wasm-wasip1"), cases, ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    with tempfile.TemporaryDirectory(prefix="wosy-exact-contextual-guard-") as directory:
        p = Path(directory)
        (p / "src").mkdir()
        (p / "wosy.toml").write_text(manifest.format(output=target))
        (p / "src/main.w").write_text(program.replace("PREDICATE", guard).replace("INPUT", str(value)))
        check = subprocess.run([cli, "check", *scope, *quota], cwd=p, capture_output=True, timeout=30)
        assert (check.returncode, check.stdout, check.stderr) == (code, b"", stderr), (target, guard, value, scope, quota, check)
        assert not list(p.rglob("artifact-manifest.json")), guard
        count += 1
print(f"{count} exact contextual arithmetic branches retain the checked before/after values")
