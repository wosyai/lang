"""Scoped contextual writes, produced result and explicit diagnostics share the actual call."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]

program = """%%start
u8(u8) changed=fn(start) {
    u8 core.context.amount=start;
    ASSIGN
    u8 result=core.context.amount;
    INTERNAL
    result
};
u8 returned=changed(9);
core.require(returned != EXPECTED,{.stdout="";.stderr="RESULT";.code=67;.files=[];});
%%end"""
internal = 'core.require(false,{.stdout="";.stderr="INTERNAL";.code=65;.files=[];});'
cases = (
    ("core.context.amount=core.context.amount+3;", internal, 12, 65, b"INTERNAL",b"INTERNALRESULT"),
    ("core.context.amount=core.context.amount+3;", "", 12, 67, b"RESULT",b"RESULT"),
    ("", internal, 9, 65, b"INTERNAL",b"INTERNALRESULT"),
    ("core.context.amount=core.context.amount+3;", "", 9, 0, b"",b""),
)
for target, case, scope, quota in product(
    ("native", "wasm-wasip1"), cases, ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    assign, authored, expected, code, first, full = case
    with tempfile.TemporaryDirectory(prefix="dev3-context-scalar-return-") as td:
        root = Path(td)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        text = program.replace("ASSIGN", assign).replace("INTERNAL\n", authored+"\n").replace("EXPECTED",str(expected))
        (root / "src/main.w").write_text(text)
        r = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=20)
        assert (r.returncode, r.stdout, r.stderr) == (code, b"", full if quota else first), (target, case, scope, quota, r)
        assert not list(root.rglob("artifact-manifest.json")), (target,case)
print("72 exact actual scalar returns retain their scoped writes and authored outcomes")
