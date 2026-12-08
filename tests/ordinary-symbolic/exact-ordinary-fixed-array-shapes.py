"""Preserve authored fixed-array cells across startup shapes and report prefixes."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]
prefix = '{.stdout="";.stderr="FIRST-CELL";.code=75;.files=[];}'
target_report = '{.stdout="";.stderr="SELECTED-CELL";.code=76;.files=[{.path="cell.json";.state=second;}];}'
sources = {
    "literal": ("", "i8[2] result=[7,9];", 9),
    "empty-entry": ("i8[2]() value=fn{[7,9]};", "i8[2] result=value();", 9),
    "wide-entry": ("i8[3](i8,i8,i8) value=fn(a,b,c){[a,b,c]};", "i8[3] result=value(7,9,11);", 9),
    "lexical-constructor": ("i8[2](i8) value=fn(a){i8[2] c=[a,9]; c};", "i8[2] result=value(7);", 9),
    "then-constructor": ("i8[2](i8) value=fn(a){if(a==7){[a,9]}else{[7,10]}};", "i8[2] result=value(7);", 9),
    "else-constructor": ("i8[2](i8) value=fn(a){if(a==7){[a,9]}else{[7,10]}};", "i8[2] result=value(6);", 10),
}
count = 0
for target, (name, (declaration, binding, selected)), failed, mode, quota in product(
    ("native", "wasm-wasip1"), sources.items(), (False, True),
    ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    op = "!=" if failed else "=="
    source = f"""%%start
{declaration}
{binding}
i8 first=result[0]; i8 second=result[1];
core.require(first==7,{prefix});
core.require(second{op}{selected},{target_report});
%%end"""
    with tempfile.TemporaryDirectory(prefix="dev3-startup-array-shapes-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/main.w").write_text(source)
        result = subprocess.run([cli, "check", *mode, *quota], cwd=root, capture_output=True, timeout=20)
        expected = (76, b"", b"SELECTED-CELL") if failed else (0, b"", b"")
        assert (result.returncode, result.stdout, result.stderr) == expected, (target, name, mode, quota, result)
        file = root / ".wosy/outputs/check/cell.json"
        assert file.is_file() == failed
        if failed:
            assert json.loads(file.read_text()) == {"type":{"kind":"i8"},"value":selected}, result
        assert not list(root.rglob("artifact-manifest.json")), result
        count += 1
print(f"{count} ordinary fixed-array shapes preserve exact selected cells and authored output")
