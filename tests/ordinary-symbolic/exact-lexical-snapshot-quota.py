"""Typed lexical snapshots preserve array and nominal values across scalar writes."""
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


def output(code, label, fields=()):
    state=",".join(f'{{.path="{field}.json";.state={field};}}' for field in fields)
    return f'{{.stdout="";.stderr="{label}";.code={code};.files=[{state}];}}'


with tempfile.TemporaryDirectory(prefix="dev3-ordinary-lexical-snapshot") as stage:
    n=0
    for target,ty,shape,refute in product(("native","wasm-wasip1"),("i8","i16","i64"),("flat","sparse","nested","nominal"),(False,True)):
        root=Path(stage)/str(n)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        types=f"u64,{ty}" if shape!="nominal" else ty
        args="index,value" if shape!="nominal" else "value"
        decl=f"struct copy Snapshot {{ {ty} saved; bool enabled; }}" if shape=="nominal" else ""
        snap,initial,pick,take,guard,branch={
            "flat":(f"{ty}[2]","[value,9]","copied[index]","copied[1]","index<=1","observed==3"),
            "sparse":(f"{ty}[3]","[value,13,9]","copied[index]","copied[2]","index==0 || index==2","observed==3"),
            "nested":(f"{ty}[2][2]","[[value,29],[49,7]]","copied[index][index]","copied[0][1]","index<=1","observed==3"),
            "nominal":("Snapshot","{.saved=value;.enabled=true;}","copied.saved","copied.saved","true","enabled && observed==3"),
        }[shape]
        value={"nested":29,"flat":9,"sparse":9}.get(shape)
        extra=(f"bool enabled=copied.enabled; core.require(fixed==observed,{output(246,'WRONG-CELL')});" if shape=="nominal" else f"core.require(fixed=={value},{output(246,'WRONG-CELL')});")
        index_check="" if shape=="nominal" else f"core.require(index==0,{output(247,'WRONG-INDEX')});"
        fields=("observed","value") if shape=="nominal" else ("index","observed","value")
        (root/"src/main.w").write_text(f"""%%start
{decl}
unit({types}) inspect=fn({args}) {{
    core.narrow(value==1 || value==3,{output(244,"PRUNE")});
    {snap} original={initial};
    {snap} copied=original;
    value=7;
    if({guard}) {{
        {ty} observed={pick};
        {ty} fixed={take};
        {extra}
        if({branch}) {{
            {index_check}
            core.require(value{"!=" if refute else "=="}7,{output(245,"WITNESS",fields)});
        }};
    }};
}};
%%end""")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=15)
            fail=refute and scope!=("--main-flow-only",)
            assert (result.returncode,result.stdout,result.stderr)==((245,b"",b"WITNESS") if fail else (0,b"",b"")),(target,ty,shape,refute,scope,quota,result)
            dest=root/".wosy/outputs/check"
            states={f.stem:json.loads(f.read_text()) for f in dest.glob("*.json")}
            typed={"index":("u64",0),"observed":(ty,3),"value":(ty,7)}
            expected={field:{"type":{"kind":typed[field][0]},"value":typed[field][1]} for field in fields} if fail else {}
            assert states==expected,(states,expected)
            for f in dest.glob("*.json"): f.unlink()
            n+=1
print(f"{n} in-bounds lexical snapshot checks retain original aggregate values")
