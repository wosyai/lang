"""Check parallel typed assignments against original RHS values and report budget."""
import json
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """[package]
name = "app"
default_target = "app"
source_root = "src"
[comments]
categories = []
[builders]
[runners]
[targets.app]
root = "src/main.w"
[targets.app.artifacts.main]
artifact = "RuntimeStdio"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "{output}"
builder = "never"
run_runner = "never"
[targets.app.profiles.dev]
main_artifact = "main"
"""


for target, scalar, source, quota in product(
    ("native","wasm-wasip1"), ("i8","u16","i64"), ("swap","literal"),
    ((),("--max-errors","2"),("--all-errors",)),
):
    if source == "swap":
        write = "first, second, enabled, disabled = second, first, disabled, enabled;"
        expected = 8
    else:
        write = "first, second, enabled, disabled = 7, 2, false, true;"
        expected = 7
    with tempfile.TemporaryDirectory(prefix="wosy-check-parallel-quota-") as temporary:
        root=Path(temporary)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
            unit() check = fn {{
                {scalar} first=2;
                {scalar} second=8;
                bool enabled=true;
                bool disabled=false;
                {write}
                core.require(first=={expected} && second==2 && disabled,
                             {{.stdout="";.stderr="BAD-WRITE";.code=51;.files=[];}});
                core.require(enabled,{{.stdout="";.stderr="FIRST";.code=52;.files=[
                    {{.path="enabled.json";.state=enabled;}},
                    {{.path="value.json";.state=first;}}];}});
                core.require(!disabled,{{.stdout="";.stderr="SECOND";.code=53;.files=[];}});
            }};
        %%end""")
        result = subprocess.run([cli, "check", *quota], cwd=root, capture_output=True, timeout=20)
        assert (result.returncode,result.stdout,result.stderr)==(52,b"",b"FIRSTSECOND" if quota else b"FIRST"), (target,scalar,source,quota,result)
        output=root/".wosy/outputs/check"
        assert json.loads((output/"enabled.json").read_text())=={"type":{"kind":"bool"},"value":False}
        assert json.loads((output/"value.json").read_text())=={"type":{"kind":scalar},"value":expected}

print("36 simultaneous typed local writes preserve ordinary Check reports")
