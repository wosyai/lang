"""A qualified ordinary call preserves the project-typed context without a theorem."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]

main = """%%start
lib = namespace app "calc.w";
unit() entry = fn {
    u8 core.context.credit = 3;
    lib.relay();
    core.require(core.context.credit == EXPECTED,{.stdout="";.stderr="QUALIFIED-CONTEXT";.code=76;.files=[];});
};
entry();
%%end"""
provider = """%%start
unit() consume = fn { core.context.credit = core.context.credit - 1; };
unit() relay = fn { consume(); };
%%end"""
for target, case, scope, quota in product(
    ("native", "wasm-wasip1"), ((2, 0), (3, 76)), ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    value, code = case
    with tempfile.TemporaryDirectory(prefix="dev3-context-qualified-") as td:
        root = Path(td)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/main.w").write_text(main.replace("EXPECTED", str(value)))
        (root / "src/calc.w").write_text(provider)
        r = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=20)
        assert (r.returncode, r.stdout, r.stderr) == (code, b"", b"QUALIFIED-CONTEXT" if code else b""), (target, case, scope, quota, r)
        assert not list(root.rglob("artifact-manifest.json")), (target, case)
print("36 exact qualified call outcomes carry typed context without a proof declaration")
