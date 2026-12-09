"""An independent activation receives ordinary arbitrary context, not its main-flow value."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]

program = """%%start
unit() candidate = fn {
    UPDATE
    core.require(core.context.credit == 0,{.stdout="";.stderr="INDEPENDENT-CONTEXT";.code=79;.files=[];});
};
unit() entry = fn {
    u8 core.context.credit = 3;
    core.require(core.context.credit == 3,{.stdout="";.stderr="MAIN-FLOW-CONTEXT";.code=76;.files=[];});
};
entry();
%%end"""
cases = [("", 79), ("core.context.credit = 4;", 79), ("core.context.credit = 0;", 0)]
for target, case, scope, quota in product(
    ("native", "wasm-wasip1"), cases, ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    update, package_code = case
    code = 0 if scope == ("--main-flow-only",) else package_code
    with tempfile.TemporaryDirectory(prefix="dev3-context-independent-root-") as td:
        root = Path(td)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/main.w").write_text(program.replace("UPDATE", update))
        r = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=20)
        assert (r.returncode, r.stdout, r.stderr) == (code, b"", b"INDEPENDENT-CONTEXT" if code else b""), (target, case, scope, quota, r)
        assert not list(root.rglob("artifact-manifest.json")), (target, case)
print("54 independent typed contextual roots distinguish actual-only from full package scope")
