"""A native typed match keeps its authored position and exact symbolic result."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """',1)[1].split('"""',1)[0]
source = """%%start
enum copy Region { left(u8); right(u8,u16); }
unit(bool,u8) inspect = fn(flag,input) {
    u8 selected = match (if(flag) { Region::left(input) } else { Region::right(9,256) }) {
        right(value, ignored) { value }
        left(bound) { bound }
    };
    core.require(selected < 20, {.stdout="";.stderr="MATCH";.code=77;.files=[];});
};
STARTUP
%%end
"""
modes = ((), ("--main-flow-only",), ("--declared-package",))
quotas = ((), ("--max-errors", "2"), ("--all-errors",))
entries = ("", "inspect(false,21);", "inspect(true,21);", "inspect(true,19);")
count = 0
for target, entry, mode, quota in product(("native", "wasm-wasip1"), entries, modes, quotas):
    expected_rejection = entry == "inspect(true,21);" or (not entry and mode != ("--main-flow-only",))
    expected = (77, b"", b"MATCH") if expected_rejection else (0, b"", b"")
    with tempfile.TemporaryDirectory(prefix="dev3-native-match-receipt-") as tmp:
        workspace = Path(tmp)
        (workspace/"src").mkdir()
        (workspace/"wosy.toml").write_text(manifest.format(output=target))
        (workspace/"src/main.w").write_text(source.replace("STARTUP", entry))
        got = subprocess.run([cli, "check", *mode, *quota], cwd=workspace, capture_output=True, timeout=20)
        assert (got.returncode, got.stdout, got.stderr) == expected, (target, entry, mode, quota, got)
        assert not list(workspace.rglob("artifact-manifest.json"))
        count += 1
print(f"{count} native typed match Check cases agree across target, scope, and quota")
