"""Authenticate arithmetic only on reached value arms; keep ordinary failure ordering."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]

direct = ""
projected = """i8(i8) transfer = fn(entry) {
    i8 changed = 2;
    changed = if (entry < 0) { entry + 1 } else { entry };
    changed
};"""
formal = """i8(i8) transfer = fn(entry) {
    i8 changed = if (entry < 0) { entry + 1 } else { entry };
    entry = changed;
    entry
};"""
receiver = (
    ("binding", direct, "if (input < 0) { input + 1 } else { input }"),
    ("returning-write", projected, "transfer(input)"),
    ("returning-formal", formal, "transfer(input)"),
)
template = """%%start
PROVIDER
unit(i8) observe = fn(input) {
    core.require(input >= 0,{.stdout="";.stderr="ENTRY";.code=63;.files=[];});
    i8 selected = VALUE;
    if (input == -1) {
        core.require(selected == 0,{.stdout="";.stderr="WRONG-ARM";.code=64;.files=[];});
        core.require(selected != 0,{.stdout="";.stderr="SELECTED-ARM";.code=65;.files=[{.path="value.json";.state=selected;}];});
    };
    if (input > 0) {
        core.require(selected == input,{.stdout="";.stderr="WRONG-ALIAS";.code=66;.files=[];});
    };
};
%%end"""
for target, case, scope, quota in product(
    ("native", "wasm-wasip1"), receiver, ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    tag, provider, value = case
    source = template.replace("PROVIDER", provider).replace("VALUE", value)
    excluded = scope == ("--main-flow-only",)
    selected = bool(quota) and not excluded
    expected = (0, b"", b"") if excluded else (63, b"", b"ENTRYSELECTED-ARM" if selected else b"ENTRY")
    with tempfile.TemporaryDirectory(prefix="dev3-selected-arm-arithmetic-") as td:
        root = Path(td)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/main.w").write_text(source)
        r = subprocess.run([cli, "check", *scope, *quota], cwd=root, capture_output=True, timeout=20)
        assert (r.returncode, r.stdout, r.stderr) == expected, (target, tag, scope, quota, r)
        report = root / ".wosy/outputs/check/value.json"
        if selected:
            assert json.loads(report.read_text()) == {"type":{"kind":"i8"},"value":0}, (target, tag, scope, quota)
        else:
            assert not report.exists(), (target, tag, scope, quota)
        assert not list(root.rglob("artifact-manifest.json")), (target, tag)
print("54 checked ordinary arithmetical value arms preserve the source-selected witness and quota")
