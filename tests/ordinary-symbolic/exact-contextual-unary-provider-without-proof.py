"""An ordinary call preserves its actual context even when nobody declares a theorem."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]

base = """%%start
unit() consume = fn { core.context.credit = core.context.credit - 1; };
unit() relay = fn { consume(); };
unit() entry = fn {
    u8 core.context.credit = 3;
    relay();
    core.require(core.context.credit == EXPECTED,{.stdout="";.stderr="ACTUAL-CONTEXT";.code=76;.files=[];});
};
entry();
%%end"""
candidates = []
for argument, remaining in ((0, 3), (1, 2), (3, 0)):
    actual = base.replace(
        "unit() consume = fn { core.context.credit = core.context.credit - 1;",
        "unit(u8) consume = fn(amount) { core.context.credit = core.context.credit - amount;"
    ).replace("consume();", f"consume({argument});")
    candidates.extend(((actual, remaining, 0), (actual, (remaining+1)%4, 76)))
cases = candidates
for target, case, scope, quota in product(
    ("native", "wasm-wasip1"), cases, ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    text, value, code = case
    with tempfile.TemporaryDirectory(prefix="dev3-context-no-theorem-") as td:
        root = Path(td)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/main.w").write_text(text.replace("EXPECTED", str(value)))
        r = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=20)
        expected = code, b"", b"ACTUAL-CONTEXT" if code else b""
        assert (r.returncode, r.stdout, r.stderr) == expected, (target, value, scope, quota, r)
        assert not list(root.rglob("artifact-manifest.json")), (target,case)
print("108 exact typed unary provider updates use the actual operands without proof declarations")
