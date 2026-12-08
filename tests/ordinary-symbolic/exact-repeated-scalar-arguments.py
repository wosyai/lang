"""Two formal bindings of one actual value retain the original symbolic coordinate."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """
[package]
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


def output(code, label):
    return f'{{.stdout="";.stderr="{label}";.code={code};.files=[{{.path="input.json";.state=input;}},{{.path="alias.json";.state=alias;}}];}}'


with tempfile.TemporaryDirectory(prefix="dev3-repeated-scalar-argument") as stage:
    n=0
    for target,ty,swap,refute in product(("native","wasm-wasip1"),("i8","i16","i64"),(False,True),(False,True)):
        root=Path(stage)/str(n)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        then,otherwise=("left","right") if swap else ("right","left")
        wanted=2 if refute else 3
        (root/"src/main.w").write_text(f"""%%start
{ty}({ty}) affine = fn(n) {{ if(n>=0) {{ if(n<=4) {{ 4-n }} else {{ -9 }} }} else {{ -9 }} }};
{ty}({ty},{ty}) echo = fn(left,right) {{ if(left<0) {{ {then} }} else {{ {otherwise} }} }};
unit({ty}) consumer = fn(input) {{
    {ty} value = affine(input);
    {ty} alias = echo(value,value);
    if(alias==1) {{ core.require(input=={wanted},{output(231,"EXACT")}); }};
}};
%%end""")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            out=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=15)
            fail=refute and scope!=("--main-flow-only",)
            assert (out.returncode,out.stdout,out.stderr)==((231,b"",b"EXACT") if fail else (0,b"",b"")),(target,ty,swap,refute,scope,quota,out)
            dest=root/".wosy/outputs/check"
            actual={f.stem:json.loads(f.read_text()) for f in dest.glob("*.json")}
            expected={k:{"type":{"kind":ty},"value":v} for k,v in (("input",3),("alias",1))} if fail else {}
            assert actual==expected,(actual,expected)
            for f in dest.glob("*.json"): f.unlink()
            n+=1
print(f"{n} scalar checks keep two repeated formals tied to the original argument")
