"""Checked overwrites preserve the exact pre-write identity across scalar call boundaries."""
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


def emit(code,label="",files=""):
    return f'{{.stdout="";.stderr="{label}";.code={code};.files=[{files}];}}'

file='{.path="prior.json";.state=saved;}'

for target, scalar, category, quota in product(
    ("native","wasm-wasip1"), ("i8","i16","i64"), ("local","formal"),
    ((),("--max-errors","2"),("--all-errors",)),
):
    if category=="local":
        source=f"""%%start
            {scalar}({scalar}) shape = fn(entry) {{
                if(entry>=0) {{ if(entry<=4) {{4-entry}} else {{-9}} }} else {{-9}}
            }};
            unit({scalar}) verify=fn(entry) {{
                {scalar} value=shape(entry);
                {scalar} saved=value;
                value=7;
                core.require(value==7,{emit(63,"NEW")});
                if(entry==1) {{ core.require(saved==7,{emit(64,"OLD",file)}); }};
            }};
        %%end"""
        expected=3
    else:
        source=f"""%%start
            unit({scalar}) gate=fn(entry) {{
                if(entry>=0 && entry<5) {{
                    {scalar} saved=entry;
                    {scalar} reflected=4-entry;
                    entry=7;
                    core.require(entry==7,{emit(63,"NEW")});
                    core.narrow(reflected==1 || reflected==3,{emit(62,"NARROW")});
                    if(reflected==1) {{ core.require(saved==7,{emit(64,"OLD",file)}); }};
                }};
            }};
            unit({scalar}) original=fn(input) {{
                core.narrow(input>=0,{emit(60,"LOW")});
                core.narrow(input<=4,{emit(61,"HIGH")});
                gate(input);
                core.require(input==1 || input==3,{emit(65,"CALLER")});
            }};
            gate(5);
        %%end"""
        expected=3
    with tempfile.TemporaryDirectory(prefix="wosy-check-write-call-version-") as d:
        root=Path(d)
        (root/"src").mkdir()
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(source)
        result=subprocess.run([cli,"check",*quota],cwd=root,capture_output=True,timeout=20)
        assert (result.returncode,result.stdout,result.stderr)==(64,b"",b"OLD"), (target,scalar,category,quota,result)
        state=json.loads((root/".wosy/outputs/check/prior.json").read_text())
        assert state=={"type":{"kind":scalar},"value":expected},(target,scalar,category,quota,state)

print("36 lexical snapshots survive checked local and formal writes at call boundaries")
