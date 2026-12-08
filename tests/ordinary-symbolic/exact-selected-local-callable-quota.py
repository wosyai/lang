"""The original selected descriptor, not its signature, decides the call."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = Path(__file__).with_name("exact-local-array-cells-quota.py").read_text().split('manifest = """', 1)[1].split('"""', 1)[0]
template = """%%start
i8(i8) untouched = fn(v) { v };
i8(i8) replacement = fn(v) { if (v == 7) { 9 } else { v } };
unit(i8) observe = fn(input) {
    i8(i8) selected = untouched;
    ROUTING
    i8 result = selected(input);
    if (input == 7) {
        core.require(result == 9,{.stdout="";.stderr="WRONG-TARGET";.code=66;.files=[];});
        core.require(result != 9,{.stdout="";.stderr="REPLACEMENT";.code=67;.files=[{.path="selection.json";.state=result;}];});
    };
    OTHER
};
%%end"""
cases = (
    ("straight", "selected = replacement;", ""),
    ("copied-slot", """i8(i8) prior = selected;
    selected = replacement;
    i8 previous = prior(input);
    if (input == 7) { core.require(previous == 7,{.stdout="";.stderr="COPY-CHANGED";.code=65;.files=[];}); };""", ""),
    ("copied-slot-relational", """i8(i8) prior = selected;
    selected = replacement;
    i8 previous = prior(input);
    core.require(previous == input,{.stdout="";.stderr="COPY-CHANGED";.code=65;.files=[];});""", ""),
    ("joined", "if (input == 7) { selected = replacement; };",
     'if (input == 6) { core.require(result == 6,{.stdout="";.stderr="NOT-SELECTED";.code=68;.files=[];}); };'),
)
count = 0
for target, (case, route, other), mode, quota in product(
    ("native", "wasm-wasip1"), cases,
    ((), ("--main-flow-only",), ("--declared-package",)),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    source = template.replace("ROUTING", route).replace("OTHER", other)
    selected = mode != ("--main-flow-only",)
    expected = (67, b"REPLACEMENT") if selected else (0, b"")
    with tempfile.TemporaryDirectory(prefix="dev3-local-callable-") as directory:
        root = Path(directory)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/main.w").write_text(source)
        result = subprocess.run([cli, "check", *mode, *quota], cwd=root, capture_output=True, timeout=20)
        assert (result.returncode, result.stderr) == expected and not result.stdout, (target, case, mode, quota, result)
        file = root / ".wosy/outputs/check/selection.json"
        if selected:
            assert json.loads(file.read_text()) == {"type":{"kind":"i8"},"value":9}, result
        else:
            assert not file.exists(), result
        assert not list(root.rglob("artifact-manifest.json")), result
        count += 1
print(f"{count} ordinary callable locations use their exact selected provider")
