"""An accepted typed Narrow feeds all of its alternatives into one later failure path."""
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


import json

count = 0
for target, scalar, aggregate, quota in product(
    ("native", "wasm-wasip1"), ("i8", "i16", "i32"), ("array", "nominal"),
    ((), ("--max-errors", "2"), ("--all-errors",)),
):
    if aggregate == "array":
        declaration, capture, shape = "", f"{scalar}[2] saved=[value,7];", {
            "kind":"array", "length":2, "element":{"kind":scalar},
        }
        values = [
            {"type":{"kind":scalar},"value":{"kind":"alternatives","values":[1,3]}},
            {"type":{"kind":scalar},"value":7},
        ]
    else:
        declaration, capture, shape = f"struct Shape {{{scalar} remembered; bool open;}}", (
            "Shape saved={.remembered=value;.open=true;};"
        ), {"kind":"struct","name":"Shape"}
        values = {
            "remembered":{"type":{"kind":scalar},"value":{"kind":"alternatives","values":[1,3]}},
            "open":{"type":{"kind":"bool"},"value":True},
        }
    with tempfile.TemporaryDirectory(prefix="dev3-symbolic-aggregate-quota-") as stage:
        root = Path(stage)
        (root / "src").mkdir()
        (root / "wosy.toml").write_text(manifest.format(output=target))
        (root / "src/main.w").write_text(f"""%%start
            {declaration}
            unit({scalar}) inspect = fn(value) {{
                core.narrow(value==1 || value==3,
                           {{.stdout="";.stderr="EMPTY";.code=46;.files=[];}});
                {capture}
                value=9;
                core.require(value!=9,{{.stdout="";.stderr="FIRST";.code=47;
                    .files=[{{.path="state.json";.state=saved;}}];}});
                core.require(value!=9,{{.stdout="";.stderr="SECOND";.code=48;
                    .files=[{{.path="current.json";.state=value;}}];}});
            }};
        %%end""")
        result = subprocess.run([cli, "check", *quota], cwd=root, capture_output=True, timeout=20)
        assert (result.returncode, result.stdout, result.stderr) == (
            47, b"", b"FIRSTSECOND" if quota else b"FIRST"), (target,scalar,aggregate,quota,result)
        output = root / ".wosy/outputs/check"
        assert sorted(p.name for p in output.iterdir()) == (["current.json","state.json"] if quota else ["state.json"])
        assert json.loads((output / "state.json").read_text()) == {"type":shape,"value":values}
        if quota:
            assert json.loads((output / "current.json").read_text()) == {"type":{"kind":scalar},"value":9}
        count += 1
print(f"{count} symbolic aggregate witnesses retain alternatives without duplicated paths or filenames")
