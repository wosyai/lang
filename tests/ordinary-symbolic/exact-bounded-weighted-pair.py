"""Unequal integer coefficients keep exact bounded equation witnesses."""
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

def outcome(code, name, files="[]"):
    return f'{{.stdout="";.stderr="{name}";.code={code};.files={files};}}'

outside=outcome(215,"OFF")
written='[{.path="a.json";.state=a;},{.path="b.json";.state=b;}]'
failure=outcome(216,"EQUATION",written)
big=1<<30
variations=[
    ("u64",2,3,0,3,0,3,1,False,False),
    ("u64",2,3,0,3,0,3,9,True,False),
    ("u64",2,3,0,3,0,3,9,False,True),
    ("i64",-2,3,-2,2,0,4,16,True,False),
    ("i64",2,-3,0,3,0,3,-8,False,False),
    ("i64",4,6,0,3,0,4,13,False,False),
    ("i64",4,6,0,3,0,4,24,True,False),
    ("i64",-2,-3,-3,3,-3,3,1,True,False),
    ("i128",2,3,big,big+3,big,big+3,5*big+1,False,False),
    ("i128",2,3,big,big+3,big,big+3,5*big+9,True,False),
]
with tempfile.TemporaryDirectory(prefix="dev3-bounded-weighted-pair") as directory:
    count=0
    for target,case in product(("native","wasm-wasip1"),variations):
        ty,m,n,al,ah,bl,bh,expected,feasible,hole=case
        if hole:
            allowed=lambda v:v!=1 and v!=3
        else:
            allowed=lambda v:True
        assert any(m*a+n*b==expected and allowed(b) for a in range(al,ah+1) for b in range(bl,bh+1)) == feasible,case
        root=Path(directory)/str(count)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        guards=f"core.narrow(a>={al},{outside});core.narrow(a<={ah},{outside});core.narrow(b>={bl},{outside});core.narrow(b<={bh},{outside});"
        if hole:
            guards+=f"core.narrow(b!=1,{outside});core.narrow(b!=3,{outside});"
        first=f"a*{m}" if m>0 else f"0-(a*{-m})"
        second=f"b*{n}" if n>0 else f"0-(b*{-n})"
        src=f"unit({ty},{ty}) audit=fn(a,b) {{{guards}{ty} p={first};{ty} q={second};{ty} observed=p+q;core.require(observed!={expected},{failure});}};"
        (root/"src/main.w").write_text("%%start\n"+src+"\n%%end")
        for scope,quota in product(((),("--main-flow-only",),("--declared-package",)),((),("--max-errors","2"),("--all-errors",))):
            result=subprocess.run([cli,"check",*scope,*quota],cwd=root,timeout=20,capture_output=True)
            announced=feasible and scope!=("--main-flow-only",)
            assert (result.returncode,result.stdout,result.stderr)==((216,b"",b"EQUATION") if announced else (0,b"",b"")), (target,case,scope,quota,result)
            output=root/".wosy/outputs/check"
            items={item.stem:json.loads(item.read_text()) for item in output.glob("*.json")}
            if announced:
                assert set(items)=={"a","b"} and all(item["type"]=={"kind":ty} for item in items.values()),items
                a,b=(items[key]["value"] for key in ("a","b"))
                assert al<=a<=ah and bl<=b<=bh and allowed(b) and m*a+n*b==expected,items
            else:
                assert not items,items
            for item in output.glob("*.json"): item.unlink()
            count+=1
print(f"{count} unequal-weight pair checks agree with exact typed original arguments")
