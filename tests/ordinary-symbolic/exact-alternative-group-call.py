"""Keep alternative correlated inputs joined across a typed Unit call."""
from itertools import product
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


import json
cut='{.stdout="";.stderr="PRUNE";.code=223;.files=[];}'
inconsistent='{.stdout="";.stderr="MIXED";.code=224;.files=[];}'
failed='{.stdout="";.stderr="ACTUAL";.code=225;.files=[{.path="a.json";.state=a;},{.path="b.json";.state=b;}];}'
with tempfile.TemporaryDirectory(prefix="dev3-alternative-group-call") as scratch:
    n=0
    for target,ty,reflect,allow_failure in product(("native","wasm-wasip1"),("i64","i128"),(False,True),(False,True)):
        root=Path(scratch)/str(n)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        narrows="".join(f"core.narrow({axis}>=0,{cut});core.narrow({axis}<=3,{cut});" for axis in "xyh")
        narrows+=f"core.narrow(h!=1,{cut});core.narrow(h!=2,{cut});"
        left=f"{ty} total=x+h;core.narrow(total==3,{cut});"
        right=(f"{ty} paired=y-h;core.narrow(paired==0,{cut});" if reflect else
               f"{ty} paired=y+h;core.narrow(paired==3,{cut});")
        relation=(f"{ty} seen=a+b;core.require(seen==3,{inconsistent});" if reflect else
                  f"core.require(a==b,{inconsistent});")
        if allow_failure: relation+=f"core.require(a!=3,{failed});"
        support=f"unit({ty},{ty}) observe=fn(a,b) {{{relation}}};" + ("observe(0,3);" if reflect else "observe(0,0);")
        wrapper=f"unit({ty},{ty},{ty}) call=fn(x,y,h) {{{narrows}{left}{right}observe(x,y);}};"
        (root/"src/main.w").write_text("%%start\n"+support+wrapper+"\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            out=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=15)
            wanted=allow_failure and scope!=("--main-flow-only",)
            assert (out.returncode,out.stdout,out.stderr)==((225,b"",b"ACTUAL") if wanted else (0,b"",b"")),(target,ty,reflect,scope,quota,out)
            sink=root/".wosy/outputs/check"
            states={f.stem:json.loads(f.read_text()) for f in sink.glob("*.json")}
            if wanted:
                assert states=={"a":{"type":{"kind":ty},"value":3},"b":{"type":{"kind":ty},"value":0 if reflect else 3}},states
            else: assert not states,states
            for f in sink.glob("*.json"):f.unlink()
            n+=1
print(f"{n} exact call checks keep input alternatives paired without merging their marginals")
