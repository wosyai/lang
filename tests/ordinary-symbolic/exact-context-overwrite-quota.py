"""A scoped scalar place and a lexical copy retain distinct symbolic versions."""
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


for target, scalar, write, quota in product(
    ("native","wasm-wasip1"), ("i8","u16","i64"), (7,9),
    ((),("--max-errors","2"),("--all-errors",)),
):
    with tempfile.TemporaryDirectory(prefix="wosy-check-context-overwrite-") as temporary:
        root=Path(temporary)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(f"""%%start
            unit({scalar}) verify = fn(value) {{
                core.narrow(value>=0,{{.stdout="";.stderr="LOW";.code=79;.files=[];}});
                core.narrow(value<=4,{{.stdout="";.stderr="CUT";.code=80;.files=[];}});
                {scalar} previous=4-value;
                {scalar} core.context.active=previous;
                {scalar} remembered=core.context.active;
                core.context.active={write};
                core.require(core.context.active=={write},
                    {{.stdout="";.stderr="CURRENT";.code=81;.files=[];}});
                if(value==3) {{
                    core.require(remembered==1,{{.stdout="";.stderr="DETACHED";.code=82;.files=[];}});
                    core.require(remembered==2,{{.stdout="";.stderr="BEFORE";.code=83;.files=[
                        {{.path="saved.json";.state=remembered;}},
                        {{.path="new.json";.state=core.context.active;}}];}});
                    core.require(false,{{.stdout="";.stderr="LATER";.code=84;.files=[];}});
                }};
            }};
        %%end""")
        result=subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=20)
        assert (result.returncode,result.stdout,result.stderr)==(83,b"",b"BEFORELATER" if quota else b"BEFORE"), (target,scalar,write,quota,result)
        output=root/".wosy/outputs/check"
        assert json.loads((output/"saved.json").read_text())=={"type":{"kind":scalar},"value":1}
        assert json.loads((output/"new.json").read_text())=={"type":{"kind":scalar},"value":write}

print("36 scoped integer versions keep exact old and new values")
