"""A repeated complete, immutable typed call entry need not return to its caller."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]
excluded = '{.stdout="";.stderr="UNREACHABLE";.code=74;.files=[];}'
reached = '{.stdout="";.stderr="REACHED";.code=75;.files=[];}'
cases = {
    "cycle-before-assertion":
        (f"unit() repeat = fn {{ repeat(); core.require(false, {excluded}); }}; repeat();", (0, b"")),
    "proved-assertion-before-cycle":
        (f"unit() repeat = fn {{ core.require(true, {reached}); repeat(); }}; "
         f"repeat(); core.require(false, {excluded});", (0, b"")),
    "repeating-integer-formal":
        (f"unit(u8) repeat = fn(x) {{ if (x == 17) {{ repeat(x); }}; "
         f"core.require(x != 17, {excluded}); }}; repeat(17);", (0, b"")),
    "ordinary-finite-descent":
        (f"unit(u8) repeat = fn(x) {{ if (x == 0) {{ core.require(false, {reached}); }} "
         f"else {{ repeat(x - 1); }}; }}; repeat(2);", (75, b"REACHED")),
    "returning-branch-keeps-followup":
        (f"unit(u8) repeat = fn(x) {{ if (x == 17) {{ repeat(x); }}; "
         f"core.require(x != 17, {excluded}); }}; repeat(16); core.require(false, {reached});", (75, b"REACHED")),
}
scopes = ((), ("--main-flow-only",), ("--declared-package",))
limits = ((), ("--max-errors", "2"), ("--all-errors",))
count = 0
for output, (name, (text, (code, error))), scope, limit in product(("native", "wasm-wasip1"), cases.items(), scopes, limits):
    with tempfile.TemporaryDirectory(prefix="wosy-immutable-recurrence-") as tmp:
        root = Path(tmp)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=output))
        (root / "src" / "main.w").write_text(f"%%start\n{text}\n%%end")
        observed = subprocess.run([cli, "check", *scope, *limit], cwd=root, capture_output=True, timeout=30)
        assert (observed.returncode, observed.stdout, observed.stderr) == (code, b"", error), (output, name, scope, limit, observed)
        assert not list(root.rglob("artifact-manifest.json")), name
        count += 1
print(f"{count} actual branches distinguish stable non-return, finite descent and later assertions")
