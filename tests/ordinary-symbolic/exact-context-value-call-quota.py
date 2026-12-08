"""A by-value contextual operand carries its exact relation across an independent Check call."""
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


for target, scalar, verdict, quota in product(
    ("native","wasm-wasip1"),("i8","i16","i64"),("proved","witness"),
    ((),("--max-errors","2"),("--all-errors",)),
):
    expected=3 if verdict=="proved" else 2
    with tempfile.TemporaryDirectory(prefix="wosy-check-context-scalar-call-") as d:
        root=Path(d)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
            {scalar}({scalar}) reflected=fn(entry) {{
                if(entry>=0) {{if(entry<=4) {{4-entry}} else {{-9}}}} else {{-9}}
            }};
            unit({scalar}) verify=fn(entry) {{
                {scalar} core.context.count=entry;
                {scalar} other=reflected(core.context.count);
                if(other==1) {{
                    core.require(core.context.count=={expected},{{.stdout="";.stderr="ORIGINAL";.code=48;
                        .files=[{{.path="previous.json";.state=core.context.count;}}];}});
                }};
            }};
        %%end""")
        r=subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=20)
        if verdict=="proved":
            assert (r.returncode,r.stdout,r.stderr)==(0,b"",b""),(target,scalar,verdict,quota,r)
        else:
            assert (r.returncode,r.stdout,r.stderr)==(48,b"",b"ORIGINAL"),(target,scalar,verdict,quota,r)
            value=json.loads((root/".wosy/outputs/check/previous.json").read_text())
            assert value=={"type":{"kind":scalar},"value":3},(target,scalar,quota,value)

print("36 by-value contextual operands retain exact effect-free return relations")
