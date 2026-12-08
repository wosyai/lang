"""An ordinary runtime terminator ends its complete checked path, never host execution."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
source = """%%start
unit(u8) audit = fn(initial) {
    core.narrow(initial == 9 || initial == 10, {.stdout="";.stderr="ENTRY";.code=75;.files=[];});
    u8 core.context.amount = initial;
    core.context.amount = core.context.amount + 3;
    u8 current = core.context.amount;
    if (current == 12) { core.system_panic(); };
    core.require(current != 13, {.stdout="";.stderr="CHECK-ONLY";.code=76;.files=[];});
};
STARTUP
%%end
"""
modes = ((), ("--main-flow-only",), ("--declared-package",))
quotas = ((), ("--max-errors", "2"), ("--all-errors",))
entries = (("audit(9);", False), ("audit(10);", True),
           ("audit(9); audit(10);", False), ("audit(10); audit(9);", True))
count = 0
for target, (entry, fail), mode, quota in product(("native", "wasm-wasip1"), entries, modes, quotas):
    expected = (76, b"", b"CHECK-ONLY") if fail else (0, b"", b"")
    with tempfile.TemporaryDirectory(prefix="wosy-contextual-terminal-check-") as tmp:
        tree = Path(tmp)
        (tree / "src").mkdir()
        (tree / "wosy.toml").write_text(manifest.format(output=target))
        (tree / "src/main.w").write_text(source.replace("STARTUP", entry))
        result = subprocess.run([cli, "check", *mode, *quota], cwd=tree, capture_output=True, timeout=30)
        assert (result.returncode, result.stdout, result.stderr) == expected, (target, entry, mode, quota, result)
        assert not list(tree.rglob("artifact-manifest.json")), target
        count += 1
print(f"{count} scoped contextual Check cases honor an ordinary terminal runtime operation")
